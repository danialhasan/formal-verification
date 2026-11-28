#!/usr/bin/env node
/**
 * Deterministic TLA+ Model Checker Benchmark + TLC Oracle Gate Runner
 *
 * Strictly verifies 100% exact parity (status, violation name, generated, distinct, depth)
 * against frozen TLC oracle receipts in bench/oracle.json. Fails immediately on any mismatch.
 * Also emits OpenResearch `::orx::` telemetry lines when `--orx` is passed (or `ORX_RUN=1`).
 *
 * Usage:
 *   node bench/bench.mjs --generate-oracle
 *   node bench/bench.mjs --stock [--runs 3] [--workers 1,auto] [--json-out bench/baseline-stock-041.json]
 *   node bench/bench.mjs --tlc [--runs 1] [--workers 1,auto] [--json-out bench/baseline-tlc.json]
 *   node bench/bench.mjs --bin engine/target/release/everystate [--label name] [--runs 3]
 *                        [--workers 1,auto] [--baseline bench/baseline-stock-041.json] [--json-out out.json]
 */

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { performance } from 'node:perf_hooks';

const ROOT = path.resolve(import.meta.dirname, '..');
const MODELS_DIR = path.join(ROOT, 'models');
const ORACLE_PATH = path.join(ROOT, 'bench', 'oracle.json');

const CORPUS = [
  { name: 'Pipeline36', dir: 'Pipeline36', tla: 'Pipeline36.tla', cfg: 'Pipeline36.cfg', perf: true, kind: '36var-safety+liveness' },
  { name: 'Commit', dir: 'Commit', tla: 'Commit.tla', cfg: 'Commit.cfg', perf: true, kind: 'distributed-2pc' },
  { name: 'GameOfLife', dir: 'GameOfLife', tla: 'GameOfLife.tla', cfg: 'GameOfLife.cfg', perf: true, kind: 'compute-heavy' },
  { name: 'Philosophers', dir: 'Philosophers', tla: 'Philosophers.tla', cfg: 'Philosophers.cfg', perf: true, kind: 'concurrency-except' },
  { name: 'Queue', dir: 'Queue', tla: 'Queue.tla', cfg: 'Queue.cfg', perf: true, kind: 'sequences+constraint' },
  { name: 'Store', dir: 'Store', tla: 'Store.tla', cfg: 'Store.cfg', perf: false, kind: 'negative-bug-gate' },
];

function emitOrx(enabled, payload) {
  if (enabled) {
    console.log(`::orx:: ${JSON.stringify(payload)}`);
  }
}

function parseArgs(argv) {
  const opts = {
    generateOracle: false,
    tlc: false,
    stock: false,
    bin: null,
    label: null,
    runs: 3,
    workers: ['1', 'auto'],
    baseline: null,
    jsonOut: null,
    only: null,
    timeoutMs: 300_000,
    orx: process.env.ORX_RUN === '1',
    extraEnv: {},
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--generate-oracle') opts.generateOracle = true;
    else if (a === '--tlc') opts.tlc = true;
    else if (a === '--stock') opts.stock = true;
    else if (a === '--orx') opts.orx = true;
    else if (a === '--bin') opts.bin = path.resolve(argv[++i]);
    else if (a === '--label') opts.label = argv[++i];
    else if (a === '--runs') opts.runs = Number(argv[++i]);
    else if (a === '--workers') opts.workers = argv[++i].split(',').filter(Boolean);
    else if (a === '--baseline') opts.baseline = path.resolve(argv[++i]);
    else if (a === '--json-out') opts.jsonOut = path.resolve(argv[++i]);
    else if (a === '--only') opts.only = argv[++i].split(',').filter(Boolean);
    else if (a === '--timeout-ms') opts.timeoutMs = Number(argv[++i]);
    else if (a === '--env') {
      const kv = argv[++i];
      const eq = kv.indexOf('=');
      if (eq > 0) opts.extraEnv[kv.slice(0, eq)] = kv.slice(eq + 1);
    } else {
      throw new Error(`Unknown argument: ${a}`);
    }
  }
  return opts;
}

function resolveStockEverystate() {
  const r = spawnSync('which', ['everystate'], { encoding: 'utf8' });
  if (r.status !== 0 || !r.stdout.trim()) {
    throw new Error('Could not locate stock `everystate` on PATH');
  }
  return r.stdout.trim();
}

function resolveTlc() {
  if (process.env.TLC_BIN && fs.existsSync(process.env.TLC_BIN)) {
    return process.env.TLC_BIN;
  }
  const r = spawnSync('which', ['tlc'], { encoding: 'utf8' });
  if (r.status !== 0 || !r.stdout.trim()) {
    throw new Error('Could not locate `tlc` on PATH (or set TLC_BIN)');
  }
  return r.stdout.trim();
}

function parseOutput(rawOut, exitCode) {
  const genMatches = [...rawOut.matchAll(/(\d+)\s+states generated/g)];
  const distMatches = [...rawOut.matchAll(/(\d+)\s+distinct states found/g)];
  const depthMatches = [...rawOut.matchAll(/The depth of the complete state graph search is\s+(\d+)\./g)];

  const generated = genMatches.length ? Number(genMatches.at(-1)[1]) : null;
  const distinct = distMatches.length ? Number(distMatches.at(-1)[1]) : null;
  const depth = depthMatches.length ? Number(depthMatches.at(-1)[1]) : null;

  let status = 'error';
  let violationName = null;
  if (exitCode === 0 && /Model checking completed\. No error has been found\./.test(rawOut)) {
    status = 'ok';
  } else if (exitCode === 10) {
    status = 'assumption';
  } else if (exitCode === 11) {
    status = 'deadlock';
  } else if (exitCode === 12) {
    status = 'invariant';
    const m = rawOut.match(/Error:\s+Invariant\s+(\S+)\s+is violated/);
    if (m) violationName = m[1];
  } else if (exitCode === 13) {
    status = 'liveness';
  }

  const rssMatch = rawOut.match(/(\d+)\s+maximum resident set size/);
  const footprintMatch = rawOut.match(/(\d+)\s+peak memory footprint/);
  const userMatch = rawOut.match(/(\d+\.\d+)\s+user/);
  const sysMatch = rawOut.match(/(\d+\.\d+)\s+sys/);

  const rssBytes = rssMatch ? Number(rssMatch[1]) : 0;
  const footprintBytes = footprintMatch ? Number(footprintMatch[1]) : 0;

  return {
    status,
    violation_name: violationName,
    exit_code: exitCode,
    generated,
    distinct,
    depth,
    rss_mb: Number((rssBytes / (1024 * 1024)).toFixed(2)),
    footprint_mb: Number((footprintBytes / (1024 * 1024)).toFixed(2)),
    user_ms: userMatch ? Math.round(Number(userMatch[1]) * 1000) : null,
    sys_ms: sysMatch ? Math.round(Number(sysMatch[1]) * 1000) : null,
  };
}

function runOnce({ engineKind, binPath, model, workers, timeoutMs, extraEnv }) {
  const cwd = path.join(MODELS_DIR, model.dir);
  let cmdArgs;
  let tmpMeta = null;

  if (engineKind === 'tlc') {
    tmpMeta = fs.mkdtempSync(path.join(os.tmpdir(), 'tlc-bench-'));
    cmdArgs = [
      '-l',
      binPath,
      '-workers',
      String(workers),
      '-cleanup',
      '-noGenerateSpecTE',
      '-metadir',
      tmpMeta,
      '-config',
      model.cfg,
      model.tla,
    ];
  } else {
    cmdArgs = [
      '-l',
      binPath,
      '-workers',
      String(workers),
      '-config',
      model.cfg,
      model.tla,
    ];
  }

  const t0 = performance.now();
  const proc = spawnSync('/usr/bin/time', cmdArgs, {
    cwd,
    encoding: 'utf8',
    timeout: timeoutMs,
    maxBuffer: 64 * 1024 * 1024,
    env: { ...process.env, ...extraEnv },
  });
  const wallMs = Number((performance.now() - t0).toFixed(2));

  if (tmpMeta) {
    fs.rmSync(tmpMeta, { recursive: true, force: true });
  }

  if (proc.error) {
    throw new Error(`Execution failed for ${model.name} (w=${workers}): ${proc.error.message}`);
  }

  const combined = (proc.stdout ?? '') + '\n' + (proc.stderr ?? '');
  const parsed = parseOutput(combined, proc.status);
  return {
    wall_ms: wallMs,
    ...parsed,
    raw_tail: combined.slice(-1000),
  };
}

function median(vals) {
  const sorted = [...vals].sort((a, b) => a - b);
  return sorted[Math.floor(sorted.length / 2)];
}

function geomean(vals) {
  if (!vals.length) return null;
  const sumLog = vals.reduce((acc, v) => acc + Math.log(v), 0);
  return Math.exp(sumLog / vals.length);
}

function verifyAgainstOracle(oracle, modelName, workers, rec, engineKind) {
  const exp = oracle.models[modelName];
  if (!exp) {
    throw new Error(`Missing oracle entry for model ${modelName}`);
  }
  const mismatches = [];
  if (rec.status !== exp.status) mismatches.push(`status: got ${rec.status}, expected ${exp.status}`);
  if ((rec.violation_name ?? null) !== (exp.violation_name ?? null)) {
    mismatches.push(`violation_name: got ${rec.violation_name}, expected ${exp.violation_name}`);
  }
  const allowTlcParViolationDrift = engineKind === 'tlc' && String(workers) !== '1' && exp.status !== 'ok';
  if (!allowTlcParViolationDrift) {
    if (rec.generated !== exp.generated) mismatches.push(`generated: got ${rec.generated}, expected ${exp.generated}`);
    if (rec.distinct !== exp.distinct) mismatches.push(`distinct: got ${rec.distinct}, expected ${exp.distinct}`);
  }
  if (rec.depth !== exp.depth) mismatches.push(`depth: got ${rec.depth}, expected ${exp.depth}`);

  if (mismatches.length > 0) {
    throw new Error(
      `ORACLE PARITY FAILURE on ${modelName} (workers=${workers}):\n  ${mismatches.join('\n  ')}\n--- output tail ---\n${rec.raw_tail}`,
    );
  }
}

function generateOracle(opts) {
  const tlcBin = resolveTlc();
  const oracle = {
    generated_at: new Date().toISOString(),
    oracle_engine: 'tlc',
    tlc_bin: tlcBin,
    host: {
      arch: os.arch(),
      platform: os.platform(),
      cpus: os.cpus().length,
      cpu_model: os.cpus()[0]?.model ?? 'unknown',
    },
    models: {},
  };

  for (const model of CORPUS) {
    process.stderr.write(`[oracle] running tlc -workers 1 on ${model.name}...\n`);
    const rec = runOnce({
      engineKind: 'tlc',
      binPath: tlcBin,
      model,
      workers: '1',
      timeoutMs: opts.timeoutMs,
      extraEnv: {},
    });
    if (rec.generated === null || rec.distinct === null || rec.depth === null) {
      throw new Error(`Failed to parse TLC counts for ${model.name}:\n${rec.raw_tail}`);
    }
    oracle.models[model.name] = {
      tla: model.tla,
      cfg: model.cfg,
      kind: model.kind,
      perf: model.perf,
      status: rec.status,
      violation_name: rec.violation_name,
      exit_code: rec.exit_code,
      generated: rec.generated,
      distinct: rec.distinct,
      depth: rec.depth,
      tlc_w1_wall_ms: rec.wall_ms,
      tlc_w1_rss_mb: rec.rss_mb,
    };
    process.stderr.write(
      `  -> status=${rec.status} gen=${rec.generated} dist=${rec.distinct} depth=${rec.depth} wall=${rec.wall_ms}ms rss=${rec.rss_mb}MB\n`,
    );
  }

  fs.mkdirSync(path.dirname(ORACLE_PATH), { recursive: true });
  fs.writeFileSync(ORACLE_PATH, JSON.stringify(oracle, null, 2) + '\n');
  console.log(`Wrote frozen TLC oracle to ${ORACLE_PATH}`);
}

function runBenchmark(opts) {
  if (!fs.existsSync(ORACLE_PATH)) {
    throw new Error(`Frozen oracle missing at ${ORACLE_PATH}. Run with --generate-oracle first.`);
  }
  const oracle = JSON.parse(fs.readFileSync(ORACLE_PATH, 'utf8'));

  let engineKind = 'everystate';
  let binPath;
  let label = opts.label;

  if (opts.tlc) {
    engineKind = 'tlc';
    binPath = resolveTlc();
    label ??= 'tlc';
  } else if (opts.stock) {
    binPath = resolveStockEverystate();
    label ??= 'everystate-0.4.1-stock';
  } else if (opts.bin) {
    binPath = opts.bin;
    label ??= path.basename(opts.bin);
  } else {
    binPath = path.join(ROOT, 'engine', 'target', 'release', 'everystate');
    label ??= 'everystate-turbo';
  }

  if (!fs.existsSync(binPath)) {
    throw new Error(`Target binary not found: ${binPath}`);
  }

  let baseline = null;
  if (opts.baseline && fs.existsSync(opts.baseline)) {
    baseline = JSON.parse(fs.readFileSync(opts.baseline, 'utf8'));
  }

  const selectedModels = opts.only ? CORPUS.filter((m) => opts.only.includes(m.name)) : CORPUS;
  const totalSteps = opts.workers.length * selectedModels.length;
  emitOrx(opts.orx, {
    plan: [
      { id: 'benchmark', label: 'Oracle-Gated Benchmark', unit: 'models', of: totalSteps },
    ],
  });

  const results = {};
  let step = 0;

  for (const w of opts.workers) {
    results[w] = {};
    for (const model of selectedModels) {
      step += 1;
      const runs = [];
      for (let i = 0; i < opts.runs; i++) {
        const rec = runOnce({
          engineKind,
          binPath,
          model,
          workers: w,
          timeoutMs: opts.timeoutMs,
          extraEnv: opts.extraEnv,
        });
        verifyAgainstOracle(oracle, model.name, w, rec, engineKind);
        runs.push(rec);
      }
      const medWall = median(runs.map((r) => r.wall_ms));
      const maxRss = Math.max(...runs.map((r) => r.rss_mb));
      const medUser = runs[0].user_ms !== null ? median(runs.map((r) => r.user_ms)) : null;
      const baseMs = baseline?.results?.[w]?.[model.name]?.median_wall_ms ?? null;
      const speedup = baseMs ? Number((baseMs / medWall).toFixed(4)) : null;

      results[w][model.name] = {
        perf: model.perf,
        status: runs[0].status,
        violation_name: runs[0].violation_name,
        generated: runs[0].generated,
        distinct: runs[0].distinct,
        depth: runs[0].depth,
        median_wall_ms: medWall,
        all_wall_ms: runs.map((r) => r.wall_ms),
        median_user_ms: medUser,
        peak_rss_mb: maxRss,
        speedup_vs_baseline: speedup,
      };
      emitOrx(opts.orx, {
        phase: 'benchmark',
        step,
        of: totalSteps,
        unit: 'models',
        row: {
          id: `${model.name}:w${w}`,
          model: model.name,
          workers: w,
          status: 'pass',
          wall_ms: medWall,
          rss_mb: maxRss,
          speedup_x: speedup ?? 1,
        },
      });
      process.stderr.write(
        `[${label}] w=${w} ${model.name.padEnd(13)} wall=${String(medWall.toFixed(1)).padStart(7)}ms  rss=${String(maxRss.toFixed(1)).padStart(6)}MB  parity=EXACT${speedup ? `  speedup=${speedup.toFixed(2)}x` : ''}\n`,
      );
    }
  }

  const summary = {
    label,
    bin: binPath,
    timestamp: new Date().toISOString(),
    runs_per_model: opts.runs,
    workers: opts.workers,
    oracle_parity: '100%_EXACT',
    extra_env: opts.extraEnv,
    metrics: {},
  };

  const allSpeedups = [];
  let maxPeakRssMb = 0;

  for (const w of opts.workers) {
    const perfRows = Object.entries(results[w]).filter(([, v]) => v.perf);
    const totalMs = Number(perfRows.reduce((acc, [, v]) => acc + v.median_wall_ms, 0).toFixed(2));
    const speedups = perfRows.map(([, v]) => v.speedup_vs_baseline).filter((x) => x !== null);
    for (const s of speedups) allSpeedups.push(s);
    const wPeakRss = Math.max(...Object.values(results[w]).map((v) => v.peak_rss_mb));
    if (wPeakRss > maxPeakRssMb) maxPeakRssMb = wPeakRss;

    summary.metrics[`w_${w}`] = {
      total_perf_ms: totalMs,
      pipeline36_ms: results[w].Pipeline36?.median_wall_ms ?? null,
      geomean_speedup_vs_everystate_041: speedups.length ? Number(geomean(speedups).toFixed(4)) : null,
      peak_rss_mb: wPeakRss,
    };
  }

  summary.pipeline36_w1_ms = results['1']?.Pipeline36?.median_wall_ms ?? null;
  summary.pipeline36_auto_ms = results['auto']?.Pipeline36?.median_wall_ms ?? null;
  summary.geomean_speedup_vs_everystate_041 = allSpeedups.length ? Number(geomean(allSpeedups).toFixed(4)) : null;
  summary.geomean_speedup_w1 = summary.metrics.w_1?.geomean_speedup_vs_everystate_041 ?? null;
  summary.geomean_speedup_auto = summary.metrics.w_auto?.geomean_speedup_vs_everystate_041 ?? null;
  summary.peak_rss_mb = maxPeakRssMb;
  summary.results = results;

  emitOrx(opts.orx, {
    m: {
      geomean_speedup_all: summary.geomean_speedup_vs_everystate_041 ?? 1,
      geomean_speedup_w1: summary.geomean_speedup_w1 ?? 1,
      geomean_speedup_auto: summary.geomean_speedup_auto ?? 1,
      total_auto_ms: summary.metrics.w_auto?.total_perf_ms ?? 0,
      peak_rss_mb: summary.peak_rss_mb,
    },
  });

  if (opts.jsonOut) {
    fs.mkdirSync(path.dirname(opts.jsonOut), { recursive: true });
    fs.writeFileSync(opts.jsonOut, JSON.stringify(summary, null, 2) + '\n');
  }

  console.log(`\n### Benchmark Report: \`${label}\` (median of ${opts.runs}, oracle parity: 100% EXACT)\n`);
  for (const w of opts.workers) {
    console.log(`#### \`-workers ${w}\`\n`);
    console.log('| Model | Status | Generated | Distinct | Depth | Median Wall (ms) | Peak RSS (MB) | Speedup vs 0.4.1 |');
    console.log('|---|---|---:|---:|---:|---:|---:|---:|');
    for (const model of selectedModels) {
      const r = results[w][model.name];
      const sp = r.speedup_vs_baseline ? `${r.speedup_vs_baseline.toFixed(2)}x` : '—';
      const st = r.violation_name ? `${r.status}:${r.violation_name}` : r.status;
      console.log(`| ${model.name} | ${st} | ${r.generated} | ${r.distinct} | ${r.depth} | ${r.median_wall_ms.toFixed(1)} | ${r.peak_rss_mb.toFixed(1)} | ${sp} |`);
    }
    const m = summary.metrics[`w_${w}`];
    console.log(
      `\n- **Total (5 perf models, w=${w})**: ${m.total_perf_ms.toFixed(1)} ms | **Pipeline36**: ${m.pipeline36_ms?.toFixed(1) ?? 'n/a'} ms | **Geomean Speedup**: ${m.geomean_speedup_vs_everystate_041 ? m.geomean_speedup_vs_everystate_041.toFixed(3) + 'x' : 'n/a'} | **Peak RSS**: ${m.peak_rss_mb.toFixed(1)} MB\n`,
    );
  }
  console.log('```json');
  console.log(
    JSON.stringify(
      {
        label: summary.label,
        oracle_parity: summary.oracle_parity,
        geomean_speedup_vs_everystate_041: summary.geomean_speedup_vs_everystate_041,
        geomean_speedup_w1: summary.geomean_speedup_w1,
        geomean_speedup_auto: summary.geomean_speedup_auto,
        pipeline36_w1_ms: summary.pipeline36_w1_ms,
        pipeline36_auto_ms: summary.pipeline36_auto_ms,
        peak_rss_mb: summary.peak_rss_mb,
      },
      null,
      2,
    ),
  );
  console.log('```');
}

const opts = parseArgs(process.argv.slice(2));
if (opts.generateOracle) {
  generateOracle(opts);
} else {
  runBenchmark(opts);
}
