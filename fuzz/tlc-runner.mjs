import { spawnSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { performance } from "node:perf_hooks";

const rawEs = process.env.EVERYSTATE_BIN || "everystate";
export const EVERYSTATE_BIN =
  rawEs.includes("/") || rawEs.includes("\\") ? path.resolve(rawEs) : rawEs;
const rawTlc =
  process.env.TLC_BIN ||
  spawnSync("which", ["tlc"], { encoding: "utf8" }).stdout.trim() ||
  "tlc";
export const TLC_BIN =
  rawTlc.includes("/") || rawTlc.includes("\\") ? path.resolve(rawTlc) : rawTlc;

export function normalizeExitStatus(exitCode, rawStatus = "", combinedOutput = "") {
  const s = String(rawStatus || "").toLowerCase();
  if (s === "ok" || (exitCode === 0 && !s)) return "ok";
  if (s.startsWith("invariant") || s === "safety") return "invariant";
  if (s === "property" || s === "liveness" || s === "temporal") return "property";
  if (s === "action_property" || s === "actionproperty") return "action_property";
  if (s === "deadlock") return "deadlock";
  if (s === "assumption") return "assumption";
  if (s === "parse" || s === "parse_error") return "parse_error";
  if (s === "config" || s === "config_error") return "config_error";

  if (exitCode === 0) return "ok";
  if (exitCode === 10) return "assumption";
  if (exitCode === 11) return "deadlock";
  if (exitCode === 12) {
    if (/Action property\s+\S+\s+is violated/i.test(combinedOutput)) return "action_property";
    if (/Invariant\s+\S+\s+is violated/i.test(combinedOutput)) return "invariant";
    if (/Failure of assertion|Assertion/i.test(combinedOutput)) return "assertion";
    return "safety";
  }
  if (exitCode === 13) return "property";
  if (exitCode === 150) return "parse_error";
  if (exitCode === 151) return "config_error";
  return "runtime_error";
}

function parseJsonFromStdout(stdout) {
  const trimmed = stdout.trim();
  if (!trimmed) return null;
  try {
    return JSON.parse(trimmed);
  } catch {
    const lines = trimmed.split(/\r?\n/);
    for (let i = lines.length - 1; i >= 0; i--) {
      const line = lines[i].trim();
      if (line.startsWith("{") && line.endsWith("}")) {
        try {
          return JSON.parse(line);
        } catch {
          // continue
        }
      }
    }
    const firstBrace = trimmed.indexOf("{");
    const lastBrace = trimmed.lastIndexOf("}");
    if (firstBrace >= 0 && lastBrace > firstBrace) {
      try {
        return JSON.parse(trimmed.slice(firstBrace, lastBrace + 1));
      } catch {
        return null;
      }
    }
    return null;
  }
}

export function runEverystate({
  tlaPath,
  cfgPath,
  workers = null,
  extraArgs = [],
  env = {},
  timeoutMs = 60_000,
}) {
  const args = ["-json"];
  if (cfgPath) {
    args.push("-config", cfgPath);
  }
  if (workers !== null && workers !== undefined) {
    args.push("-workers", String(workers));
  }
  args.push(...extraArgs, tlaPath);

  const t0 = performance.now();
  const proc = spawnSync(EVERYSTATE_BIN, args, {
    cwd: path.dirname(tlaPath),
    encoding: "utf8",
    timeout: timeoutMs,
    maxBuffer: 32 * 1024 * 1024,
    env: { ...process.env, ...env },
  });
  const durationMs = Number((performance.now() - t0).toFixed(2));
  const stdout = proc.stdout || "";
  const stderr = proc.stderr || "";
  const combined = `${stdout}\n${stderr}`;
  const timedOut = Boolean(proc.error && proc.error.code === "ETIMEDOUT");
  const exitCode = proc.status ?? (timedOut ? 124 : -1);

  const rawJson = parseJsonFromStdout(stdout);
  const rawStatus = rawJson?.status ?? "";
  let status = timedOut ? "timeout" : normalizeExitStatus(exitCode, rawStatus, combined);

  if (
    status === "invariant" &&
    rawJson?.kind &&
    String(rawJson.kind).toLowerCase().includes("action")
  ) {
    status = "action_property";
  }

  const violatedName =
    rawJson?.name ??
    rawJson?.invariant ??
    rawJson?.property ??
    rawJson?.violated ??
    null;

  const trace = Array.isArray(rawJson?.trace) ? rawJson.trace : null;
  const traceLength = trace ? trace.length : null;
  const lassoIndex =
    rawJson?.loopTo ?? rawJson?.loop ?? rawJson?.lasso ?? rawJson?.cycle ?? rawJson?.backTo ?? null;

  return {
    tool: "everystate",
    exitCode,
    durationMs,
    timedOut,
    status,
    rawStatus: rawStatus || null,
    violatedName,
    generated: typeof rawJson?.generated === "number" ? rawJson.generated : null,
    distinct: typeof rawJson?.distinct === "number" ? rawJson.distinct : null,
    queue: typeof rawJson?.queue === "number" ? rawJson.queue : null,
    depth: typeof rawJson?.depth === "number" ? rawJson.depth : null,
    traceLength,
    lassoIndex,
    errorMessage:
      rawJson?.error ??
      rawJson?.message ??
      (exitCode !== 0 && !rawJson ? (stderr || stdout).trim().slice(0, 400) : null),
    rawJson,
    stdout,
    stderr,
  };
}

export function runTlc({
  tlaPath,
  cfgPath,
  workers = "1",
  extraArgs = [],
  timeoutMs = 90_000,
}) {
  const metadir = fs.mkdtempSync(path.join(os.tmpdir(), "tlc-meta-"));
  const args = ["-metadir", metadir, "-cleanup", "-noGenerateSpecTE", "-workers", String(workers)];
  if (cfgPath) {
    args.push("-config", cfgPath);
  }
  args.push(...extraArgs, tlaPath);

  const t0 = performance.now();
  let proc;
  try {
    proc = spawnSync(TLC_BIN, args, {
      cwd: path.dirname(tlaPath),
      encoding: "utf8",
      timeout: timeoutMs,
      maxBuffer: 32 * 1024 * 1024,
    });
  } finally {
    fs.rmSync(metadir, { recursive: true, force: true });
  }

  const durationMs = Number((performance.now() - t0).toFixed(2));
  const stdout = proc.stdout || "";
  const stderr = proc.stderr || "";
  const combined = `${stdout}\n${stderr}`;
  const timedOut = Boolean(proc.error && proc.error.code === "ETIMEDOUT");
  const exitCode = proc.status ?? (timedOut ? 124 : -1);

  const status = timedOut ? "timeout" : normalizeExitStatus(exitCode, "", combined);

  let generated = null;
  let distinct = null;
  let queue = null;
  const countsRegex =
    /([\d,]+)\s+states generated,\s+([\d,]+)\s+distinct states found,\s+([\d,]+)\s+states left on queue\./g;
  let match;
  while ((match = countsRegex.exec(combined)) !== null) {
    generated = Number(match[1].replaceAll(",", ""));
    distinct = Number(match[2].replaceAll(",", ""));
    queue = Number(match[3].replaceAll(",", ""));
  }

  let depth = null;
  const depthMatch = combined.match(/The depth of the complete state graph search is\s+(\d+)\./);
  if (depthMatch) {
    depth = Number(depthMatch[1]);
  } else {
    const progMatches = [...combined.matchAll(/Progress\((\d+)\)/g)];
    if (progMatches.length > 0) {
      depth = Number(progMatches[progMatches.length - 1][1]);
    }
  }

  let violatedName = null;
  const invMatch = combined.match(/Error:\s+Invariant\s+([A-Za-z0-9_]+)\s+is violated\./);
  const actMatch = combined.match(/Error:\s+Action property\s+([A-Za-z0-9_]+)\s+is violated\./);
  const propMatch = combined.match(
    /Error:\s+(?:Temporal\s+)?[Pp]roperty\s+([A-Za-z0-9_]+)\s+(?:is|was)\s+violated\./,
  );
  if (invMatch) violatedName = invMatch[1];
  else if (actMatch) violatedName = actMatch[1];
  else if (propMatch) violatedName = propMatch[1];

  const stateLines = combined.match(/^State \d+:/gm);
  const traceLength = stateLines ? stateLines.length : null;
  const backMatch = combined.match(/^Back to state (\d+):/m);
  const lassoIndex = backMatch ? Number(backMatch[1]) : null;

  let errorMessage = null;
  if (exitCode !== 0) {
    const errLines = combined
      .split(/\r?\n/)
      .filter((l) => /^Error:|Semantic errors:|Parsing error|TLC threw/i.test(l.trim()))
      .slice(0, 4);
    errorMessage = errLines.join(" | ") || combined.trim().slice(0, 400);
  }

  return {
    tool: "tlc",
    exitCode,
    durationMs,
    timedOut,
    status,
    violatedName,
    generated,
    distinct,
    queue,
    depth,
    traceLength,
    lassoIndex,
    errorMessage,
    stdout,
    stderr,
  };
}

export function statusBucket(res) {
  if (res.status === "ok") return "ok";
  if (res.status === "deadlock") return "deadlock";
  if (res.status === "assumption") return "assumption";
  if (res.status === "property") return "property";
  if (["invariant", "action_property", "assertion", "safety"].includes(res.status)) {
    return "safety";
  }
  if (["parse_error", "config_error"].includes(res.status)) return res.status;
  return res.status;
}

export function compareResults(es, tlc) {
  const issues = [];
  const warnings = [];

  const exitMatch = es.exitCode === tlc.exitCode;
  if (!exitMatch) {
    issues.push(`exitCode mismatch: everystate=${es.exitCode} vs tlc=${tlc.exitCode}`);
  }

  const bucketMatch = statusBucket(es) === statusBucket(tlc);
  if (!bucketMatch) {
    issues.push(`status mismatch: everystate=${es.status}(${es.rawStatus}) vs tlc=${tlc.status}`);
  }

  let countsExactMatch = null;
  if (es.exitCode === 0 && tlc.exitCode === 0) {
    countsExactMatch =
      es.generated === tlc.generated &&
      es.distinct === tlc.distinct &&
      es.depth === tlc.depth;
    if (es.distinct !== tlc.distinct) {
      issues.push(`distinct states mismatch: everystate=${es.distinct} vs tlc=${tlc.distinct}`);
    }
    if (es.generated !== tlc.generated) {
      issues.push(`generated states mismatch: everystate=${es.generated} vs tlc=${tlc.generated}`);
    }
    if (es.depth !== tlc.depth) {
      issues.push(`depth mismatch: everystate=${es.depth} vs tlc=${tlc.depth}`);
    }
  } else if (es.exitCode !== 0 && tlc.exitCode !== 0 && bucketMatch) {
    if (es.violatedName && tlc.violatedName && es.violatedName !== tlc.violatedName) {
      issues.push(`violated property mismatch: everystate=${es.violatedName} vs tlc=${tlc.violatedName}`);
    } else if (!es.violatedName && tlc.violatedName) {
      warnings.push(`everystate -json omitted violated property name (tlc named '${tlc.violatedName}')`);
    }
    if (es.traceLength !== null && tlc.traceLength !== null && es.traceLength !== tlc.traceLength) {
      if (statusBucket(tlc) === "property") {
        warnings.push(
          `liveness lasso length differs (valid if distinct lasso): everystate=${es.traceLength} vs tlc=${tlc.traceLength}`,
        );
      } else {
        issues.push(
          `counterexample trace length mismatch: everystate=${es.traceLength} vs tlc=${tlc.traceLength}`,
        );
      }
    }
  }

  return {
    parity: issues.length === 0 ? "PASS" : "MISMATCH",
    exitMatch,
    bucketMatch,
    countsExactMatch,
    speedupX: es.durationMs > 0 ? Number((tlc.durationMs / es.durationMs).toFixed(2)) : null,
    issues,
    warnings,
  };
}
