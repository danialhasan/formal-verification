#!/usr/bin/env node
/**
 * Cross-checks every adversarial TLA+ spec in bench/adversarial/ between
 * Java TLC (`tlc -workers 1`) and a candidate binary (`-workers 1` and `-workers auto`).
 * Fails immediately on ANY discrepancy in exit code, status, generated/distinct counts, or depth.
 */
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';

const ROOT = path.resolve(import.meta.dirname, '..');
const ADV_DIR = path.join(ROOT, 'bench', 'adversarial');

const args = process.argv.slice(2);
const binIdx = args.indexOf('--bin');
const BIN = binIdx >= 0 ? path.resolve(args[binIdx + 1]) : path.join(ROOT, 'engine', 'target', 'release', 'everystate');
const TLC = process.env.TLC_BIN || spawnSync('which', ['tlc'], { encoding: 'utf8' }).stdout.trim();

function parse(out, rc) {
  const num = (re) => {
    const m = [...out.matchAll(re)];
    return m.length ? Number(m.at(-1)[1]) : null;
  };
  const depth = num(/The depth of the complete state graph search is\s+(\d+)\./g) ?? num(/Progress\((\d+)\)/g);
  return {
    rc,
    generated: num(/(\d+)\s+states generated/g),
    distinct: num(/(\d+)\s+distinct states found/g),
    depth,
    violated_inv: out.match(/Error:\s+Invariant\s+(\S+)\s+is violated/)?.[1] ?? null,
    liveness_violated: /Temporal propert(?:ies were|y \S+ was) violated/.test(out),
  };
}

function runTlc(name) {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'adv-tlc-'));
  const r = spawnSync(TLC, ['-workers', '1', '-cleanup', '-noGenerateSpecTE', '-metadir', tmp, '-config', `${name}.cfg`, `${name}.tla`], {
    cwd: ADV_DIR,
    encoding: 'utf8',
    timeout: 60_000,
  });
  fs.rmSync(tmp, { recursive: true, force: true });
  return parse((r.stdout ?? '') + '\n' + (r.stderr ?? ''), r.status);
}

function runCand(name, workers) {
  const r = spawnSync(BIN, ['-workers', String(workers), '-config', `${name}.cfg`, `${name}.tla`], {
    cwd: ADV_DIR,
    encoding: 'utf8',
    timeout: 60_000,
  });
  return parse((r.stdout ?? '') + '\n' + (r.stderr ?? ''), r.status);
}

const specs = fs
  .readdirSync(ADV_DIR)
  .filter((f) => f.endsWith('.tla'))
  .map((f) => f.slice(0, -4))
  .sort();

let failures = 0;
for (const name of specs) {
  const exp = runTlc(name);
  for (const w of ['1', 'auto']) {
    const got = runCand(name, w);
    const diffs = [];
    for (const k of ['rc', 'generated', 'distinct', 'depth', 'violated_inv', 'liveness_violated']) {
      if (got[k] !== exp[k]) diffs.push(`${k}: got=${got[k]} expected=${exp[k]}`);
    }
    if (diffs.length) {
      failures++;
      console.error(`FAIL ${name} (w=${w}): ${diffs.join(', ')}`);
    } else {
      console.log(`PASS ${name.padEnd(22)} (w=${w.padEnd(4)}) rc=${got.rc} gen=${got.generated} dist=${got.distinct} depth=${got.depth} inv=${got.violated_inv} live_viol=${got.liveness_violated}`);
    }
  }
}

if (failures > 0) {
  console.error(`\nAdversarial Soundness Audit FAILED (${failures} discrepancies).`);
  process.exit(1);
}
console.log(`\nAdversarial Soundness Audit PASSED (${specs.length} specs x 2 worker modes = 100% TLC parity).`);
