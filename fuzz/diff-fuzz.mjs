#!/usr/bin/env node
/**
 * Differential Fuzzer & Parity Hunter (`everystate` vs JVM `tlc` oracle).
 *
 * Runs 14 self-contained TLA+ language, CommunityModules, multi-tenant cloud isolation,
 * and parity-regression probes comparing a candidate Rust checker against JVM TLC.
 *
 * Writes:
 *   - fuzz/results/diff-fuzz-report.json
 *   - fuzz/results/diff-fuzz-report.md
 */

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { compareResults, runEverystate, runTlc } from "./tlc-runner.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const CASES_DIR = path.join(__dirname, "results", "fuzz-cases");
const REPORT_JSON = path.join(__dirname, "results", "diff-fuzz-report.json");
const REPORT_MD = path.join(__dirname, "results", "diff-fuzz-report.md");

function buildCases() {
  return [
    {
      id: "01_lang_sf_intermittent_pass",
      group: "language",
      moduleName: "SfIntermittentPass",
      description: "Strong fairness SF_vars over intermittently enabled action -> liveness ~> passes",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE SfIntermittentPass ----
EXTENDS Naturals
VARIABLES gate, done
vars == <<gate, done>>

Init == gate = 0 /\\ done = FALSE

Toggle == ~done /\\ gate' = 1 - gate /\\ UNCHANGED done
Win    == ~done /\\ gate = 1 /\\ done' = TRUE /\\ UNCHANGED gate
Stutter == done /\\ UNCHANGED vars

Next == Toggle \\/ Win \\/ Stutter
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Toggle) /\\ SF_vars(Win)

TypeOK == gate \\in {0, 1} /\\ done \\in BOOLEAN
EventuallyDone == <>done
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
PROPERTY EventuallyDone
`,
    },
    {
      id: "02_lang_wf_intermittent_lasso",
      group: "language",
      moduleName: "WfIntermittentLasso",
      description: "Weak fairness WF_vars on intermittently enabled action -> must fail with liveness lasso",
      expectedOutcome: "property",
      workers: "1",
      tla: `---- MODULE WfIntermittentLasso ----
EXTENDS Naturals
VARIABLES gate, done
vars == <<gate, done>>

Init == gate = 0 /\\ done = FALSE

Toggle == ~done /\\ gate' = 1 - gate /\\ UNCHANGED done
Win    == ~done /\\ gate = 1 /\\ done' = TRUE /\\ UNCHANGED gate
Stutter == done /\\ UNCHANGED vars

Next == Toggle \\/ Win \\/ Stutter
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Toggle) /\\ WF_vars(Win)

TypeOK == gate \\in {0, 1} /\\ done \\in BOOLEAN
EventuallyDone == <>done
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
PROPERTY EventuallyDone
`,
    },
    {
      id: "03_lang_enabled_and_action_prop",
      group: "language",
      moduleName: "EnabledActionProp",
      description: "ENABLED(A), action property [][A]_vars, <>[] persistence, and []<> recurrence",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE EnabledActionProp ----
EXTENDS Naturals
VARIABLES x, locked, tick
vars == <<x, locked, tick>>

Init == x = 0 /\\ locked = FALSE /\\ tick = 0

Inc == ~locked /\\ x < 3 /\\ x' = x + 1 /\\ UNCHANGED <<locked, tick>>
Lock == ~locked /\\ x = 3 /\\ locked' = TRUE /\\ UNCHANGED <<x, tick>>
IdleTick == locked /\\ tick' = 1 - tick /\\ UNCHANGED <<x, locked>>

Next == Inc \\/ Lock \\/ IdleTick
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Inc) /\\ WF_vars(Lock) /\\ WF_vars(IdleTick)

TypeOK == x \\in 0..3 /\\ locked \\in BOOLEAN /\\ tick \\in {0, 1}
EnabledSound == (x < 3 /\\ ~locked) <=> ENABLED Inc
MonotonicX == [][x' >= x]_vars
LockedIrreversible == [][locked => (locked' /\\ x' = x)]_vars
EventuallyStableLocked == <>[](locked /\\ x = 3)
AlwaysEventuallyTickOne == []<>(tick = 1)
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
INVARIANT EnabledSound
PROPERTY MonotonicX
PROPERTY LockedIrreversible
PROPERTY EventuallyStableLocked
PROPERTY AlwaysEventuallyTickOne
`,
    },
    {
      id: "04_lang_symmetry_and_view",
      group: "language",
      moduleName: "SymmetryView",
      description: "SYMMETRY Permutations(Tenants) with model values + VIEW projection",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE SymmetryView ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANT Tenants
VARIABLES owner, epoch
vars == <<owner, epoch>>

Perms == Permutations(Tenants)
View == owner

Init == owner = [t \\in Tenants |-> 0] /\\ epoch = 0

Claim(t) ==
    /\\ owner[t] = 0
    /\\ owner' = [owner EXCEPT ![t] = 1]
    /\\ epoch' = IF epoch < 4 THEN epoch + 1 ELSE epoch

Release(t) ==
    /\\ owner[t] = 1
    /\\ owner' = [owner EXCEPT ![t] = 0]
    /\\ epoch' = IF epoch < 4 THEN epoch + 1 ELSE epoch

Next == (\\E t \\in Tenants : Claim(t) \\/ Release(t)) \\/ UNCHANGED vars
Spec == Init /\\ [][Next]_vars

TypeOK == owner \\in [Tenants -> {0, 1}] /\\ epoch \\in 0..4
BoundedClaims == Cardinality({t \\in Tenants : owner[t] = 1}) <= Cardinality(Tenants)
====
`,
      cfg: `SPECIFICATION Spec
CONSTANTS
    Tenants = {t1, t2, t3}
SYMMETRY Perms
VIEW View
INVARIANT TypeOK
INVARIANT BoundedClaims
`,
    },
    {
      id: "05_lang_choose_records",
      group: "language",
      moduleName: "ChooseRecords",
      description: "CHOOSE with unique min/max over sets of records + nested record literals",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE ChooseRecords ----
EXTENDS Naturals, FiniteSets
VARIABLES jobs, completed
vars == <<jobs, completed>>

JobIds == {1, 2, 3}
Init ==
    /\\ jobs = {[id |-> i, prio |-> 4 - i, meta |-> [retries |-> 0, active |-> TRUE]] : i \\in JobIds}
    /\\ completed = {}

MinPrioJob(S) ==
    CHOOSE j \\in S : \\A k \\in S : j.prio <= k.prio

RetryOrFinish ==
    /\\ jobs # {}
    /\\ LET j == MinPrioJob(jobs)
       IN \\/ (j.meta.retries < 1 /\\
              jobs' = (jobs \\ {j}) \\cup {[j EXCEPT !.meta.retries = @ + 1]} /\\
              UNCHANGED completed)
          \\/ (jobs' = jobs \\ {j} /\\
              completed' = completed \\cup {j.id})

Done == jobs = {} /\\ UNCHANGED vars
Next == RetryOrFinish \\/ Done
Spec == Init /\\ [][Next]_vars /\\ WF_vars(RetryOrFinish)

TypeOK == completed \\subseteq JobIds /\\ Cardinality(jobs) + Cardinality(completed) = 3
EventuallyAllDone == <>(completed = JobIds)
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
PROPERTY EventuallyAllDone
`,
    },
    {
      id: "06_lang_except_nested_override",
      group: "language",
      moduleName: "ExceptNestedOverride",
      description: "Deep nested EXCEPT with @, multi-index ![a, b], function override @@, and :>",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE ExceptNestedOverride ----
EXTENDS Naturals, TLC
VARIABLES tenants, matrix, overrides
vars == <<tenants, matrix, overrides>>

T == {"a", "b"}
H == {"h1", "h2"}

Init ==
    /\\ tenants = [t \\in T |-> [rev |-> 0, hosts |-> [h \\in H |-> [state |-> "init", hits |-> 0]]]]
    /\\ matrix = [p \\in {1, 2} \\X {1, 2} |-> 0]
    /\\ overrides = ("a" :> 0) @@ ("b" :> 0)

BumpHost(t, h) ==
    /\\ tenants[t].rev < 2
    /\\ tenants' = [tenants EXCEPT ![t].rev = @ + 1,
                                  ![t].hosts[h].state = "live",
                                  ![t].hosts[h].hits = @ + 1]
    /\\ matrix' = [matrix EXCEPT ![1, 2] = IF @ < 4 THEN @ + 1 ELSE @]
    /\\ overrides' = (t :> (overrides[t] + 1)) @@ overrides

Stutter == (\\A t \\in T : tenants[t].rev = 2) /\\ UNCHANGED vars
Next == (\\E t \\in T, h \\in H : BumpHost(t, h)) \\/ Stutter
Spec == Init /\\ [][Next]_vars

TypeOK ==
    /\\ DOMAIN overrides = T
    /\\ \\A t \\in T : tenants[t].rev = overrides[t]
    /\\ \\A t \\in T : tenants[t].hosts["h1"].hits + tenants[t].hosts["h2"].hits = tenants[t].rev
    /\\ matrix[1, 2] = tenants["a"].rev + tenants["b"].rev
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
`,
    },
    {
      id: "07_lang_recursive_powerset",
      group: "language",
      moduleName: "RecursivePowerset",
      description: "RECURSIVE set fold over SUBSET powerset, UNION, and set comprehensions",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE RecursivePowerset ----
EXTENDS Naturals, FiniteSets
VARIABLES picked, buckets
vars == <<picked, buckets>>

Items == {1, 2, 3, 4}

RECURSIVE SumSet(_)
SumSet(S) ==
    IF S = {} THEN 0
    ELSE LET x == CHOOSE y \\in S : \\A z \\in S : y <= z
         IN x + SumSet(S \\ {x})

ValidSubsets == {S \\in SUBSET Items : SumSet(S) <= 5}

Init == picked = {} /\\ buckets = {}

ChooseBucket ==
    /\\ Cardinality(buckets) < 2
    /\\ \\E S \\in ValidSubsets :
        /\\ S \\notin buckets
        /\\ buckets' = buckets \\cup {S}
        /\\ picked' = UNION (buckets \\cup {S})

Done == Cardinality(buckets) = 2 /\\ UNCHANGED vars
Next == ChooseBucket \\/ Done
Spec == Init /\\ [][Next]_vars

TypeOK ==
    /\\ picked \\subseteq Items
    /\\ picked = UNION buckets
    /\\ \\A S \\in buckets : SumSet(S) <= 5
    /\\ SumSet(picked) <= 10
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
`,
    },
    {
      id: "08_lang_community_json",
      group: "language",
      moduleName: "CommunityJson",
      description: "CommunityModules Json (ToJson, ToJsonObject, ToJsonArray) + Sequences",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE CommunityJson ----
EXTENDS Naturals, Sequences, Json
VARIABLES events, lastJson
vars == <<events, lastJson>>

Init ==
    /\\ events = <<>>
    /\\ lastJson = ToJsonObject([node |-> "n1", count |-> 0])

AppendEvent(kind) ==
    /\\ Len(events) < 3
    /\\ LET nextEvents == Append(events, kind)
           payload == [node |-> "n1", count |-> Len(nextEvents), log |-> nextEvents]
       IN /\\ events' = nextEvents
          /\\ lastJson' = ToJson(payload)

Done == Len(events) = 3 /\\ UNCHANGED vars
Next == (\\E k \\in {"build", "deploy"} : AppendEvent(k)) \\/ Done
Spec == Init /\\ [][Next]_vars

TypeOK ==
    /\\ Len(events) <= 3
    /\\ lastJson # ""
    /\\ ToJsonArray(<<1, 2>>) = "[1, 2]" \\/ ToJsonArray(<<1, 2>>) = "[1,2]"
    /\\ ToJsonObject([a |-> 1, b |-> "x"]) = "{\\"a\\":1,\\"b\\":\\"x\\"}"
       \\/ ToJsonObject([a |-> 1, b |-> "x"]) = "{\\"a\\": 1, \\"b\\": \\"x\\"}"
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
`,
    },
    {
      id: "09_lang_community_seqext_fsext",
      group: "language",
      moduleName: "CommunitySeqFsExt",
      description: "CommunityModules SequencesExt & FiniteSetsExt (Reverse, ToSet, FoldLeft, Max, Min, Quantify, kSubset)",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE CommunitySeqFsExt ----
EXTENDS Naturals, Sequences, FiniteSets, SequencesExt, FiniteSetsExt
VARIABLES seq
vars == <<seq>>

Add(a, b) == a + b
IsEven(x) == x % 2 = 0

Init == seq = <<1>>

Push ==
    /\\ Len(seq) < 4
    /\\ \\E n \\in {1, 2, 3, 4} :
        /\\ n \\notin ToSet(seq)
        /\\ seq' = Append(seq, n)

Done == Len(seq) = 4 /\\ UNCHANGED vars
Next == Push \\/ Done
Spec == Init /\\ [][Next]_vars

TypeOK ==
    /\\ Len(seq) \\in 1..4
    /\\ Reverse(Reverse(seq)) = seq
    /\\ FoldLeft(Add, 0, seq) = FoldRight(Add, seq, 0)
    /\\ Min(ToSet(seq)) = 1
    /\\ Max(ToSet(seq)) <= 4
    /\\ Quantify(ToSet(seq), IsEven) <= 2
    /\\ Cardinality(kSubset(1, ToSet(seq))) = Len(seq)
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
`,
    },
    {
      id: "10_lang_bags_and_case",
      group: "language",
      moduleName: "BagsAndCase",
      description: "Standard Bags module (EmptyBag, SetToBag, (+), (-), \\sqsubseteq, SubBag, BagUnion, CopiesIn, BagCardinality) + CASE/OTHER",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE BagsAndCase ----
EXTENDS Naturals, Bags
VARIABLES bag, tier
vars == <<bag, tier>>

Items == {"a", "b"}

TierOf(b) ==
    CASE BagCardinality(b) = 0 -> "empty"
      [] BagCardinality(b) <= 2 -> "small"
      [] OTHER -> "full"

Init == bag = EmptyBag /\\ tier = "empty"

AddItem(x) ==
    /\\ BagCardinality(bag) < 3
    /\\ LET nextBag == bag (+) SetToBag({x})
       IN /\\ bag' = nextBag
          /\\ tier' = TierOf(nextBag)

Done == BagCardinality(bag) = 3 /\\ UNCHANGED vars
Next == (\\E x \\in Items : AddItem(x)) \\/ Done
Spec == Init /\\ [][Next]_vars

TypeOK ==
    /\\ BagCardinality(bag) <= 3
    /\\ EmptyBag \\sqsubseteq bag
    /\\ EmptyBag \\in SubBag(bag)
    /\\ BagCardinality(bag (-) SetToBag({"a"})) <= BagCardinality(bag)
    /\\ CopiesIn("a", bag) + CopiesIn("b", bag) = BagCardinality(bag)
    /\\ BagCardinality(BagUnion({bag, SetToBag({"c"})})) = BagCardinality(bag) + 1
    /\\ tier = TierOf(bag)
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
`,
    },
    {
      id: "11_lang_constraint_action_alias",
      group: "language",
      moduleName: "ConstraintActionAlias",
      description: "CONSTRAINT, ACTION_CONSTRAINT, ALIAS, ASSUME, and CHECK_DEADLOCK FALSE state-pruning parity",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE ConstraintActionAlias ----
EXTENDS Integers
CONSTANT Limit
ASSUME Limit \\in Nat /\\ Limit = 4

VARIABLES x, y
vars == <<x, y>>

Init == x = 0 /\\ y = 0

StepX == x' = x + 1 /\\ UNCHANGED y
StepY == y' = y + 1 /\\ UNCHANGED x
Jump  == x' = x + 2 /\\ y' = y + 2

Next == StepX \\/ StepY \\/ Jump
Spec == Init /\\ [][Next]_vars

StateBound == x + y <= Limit
NoBigJump == (x' - x) <= 1 /\\ (y' - y) <= 1
DebugAlias == [x |-> x, y |-> y, sum |-> x + y]

TypeOK == x \\in 0..(Limit + 2) /\\ y \\in 0..(Limit + 2) /\\ (x + y <= Limit + 4)
====
`,
      cfg: `SPECIFICATION Spec
CONSTANT Limit = 4
CONSTRAINT StateBound
ACTION_CONSTRAINT NoBigJump
ALIAS DebugAlias
CHECK_DEADLOCK FALSE
INVARIANT TypeOK
`,
    },
    {
      id: "12_security_multitenant_isolation",
      group: "security",
      moduleName: "MultiTenantIsolation",
      description: "Multi-tenant host registry + webhook queue + fenced ownership + liveness drain",
      expectedOutcome: "ok",
      workers: "1",
      tla: `---- MODULE MultiTenantIsolation ----
EXTENDS Naturals, Sequences, FiniteSets

Tenants == {"t1", "t2"}
Hosts   == {"h1", "h2"}

VARIABLES
    hostOwner,
    hostLive,
    tenantPaid,
    nonce,
    enqueued,
    webhooks

vars == <<hostOwner, hostLive, tenantPaid, nonce, enqueued, webhooks>>

Init ==
    /\\ hostOwner  = [h \\in Hosts |-> "none"]
    /\\ hostLive   = [h \\in Hosts |-> FALSE]
    /\\ tenantPaid = [t \\in Tenants |-> FALSE]
    /\\ nonce      = [t \\in Tenants |-> 0]
    /\\ enqueued   = 0
    /\\ webhooks   = <<>>

ClaimHost(t, h) ==
    /\\ hostOwner[h] = "none"
    /\\ nonce[t] < 2
    /\\ hostOwner' = [hostOwner EXCEPT ![h] = t]
    /\\ nonce'     = [nonce EXCEPT ![t] = @ + 1]
    /\\ UNCHANGED <<hostLive, tenantPaid, enqueued, webhooks>>

EnqueueWebhook(t, h, kind) ==
    /\\ enqueued < 2
    /\\ Len(webhooks) < 2
    /\\ hostOwner[h] = t
    /\\ nonce[t] > 0
    /\\ kind \\in {"activate", "archive"}
    /\\ enqueued' = enqueued + 1
    /\\ webhooks' = Append(webhooks, [tenant |-> t, host |-> h, nonce |-> nonce[t], kind |-> kind])
    /\\ UNCHANGED <<hostOwner, hostLive, tenantPaid, nonce>>

ProcessWebhook ==
    /\\ Len(webhooks) > 0
    /\\ LET ev == Head(webhooks)
       IN /\\ webhooks' = Tail(webhooks)
          /\\ IF hostOwner[ev.host] = ev.tenant /\\ ev.nonce = nonce[ev.tenant]
             THEN IF ev.kind = "activate"
                  THEN /\\ tenantPaid' = [tenantPaid EXCEPT ![ev.tenant] = TRUE]
                       /\\ hostLive'   = [hostLive EXCEPT ![ev.host] = TRUE]
                  ELSE /\\ tenantPaid' = [tenantPaid EXCEPT ![ev.tenant] = FALSE]
                       /\\ hostLive'   = [h \\in Hosts |-> IF hostOwner[h] = ev.tenant THEN FALSE ELSE hostLive[h]]
             ELSE UNCHANGED <<tenantPaid, hostLive>>
    /\\ UNCHANGED <<hostOwner, nonce, enqueued>>

Stutter == Len(webhooks) = 0 /\\ UNCHANGED vars

Next ==
    \\/ (\\E t \\in Tenants, h \\in Hosts : ClaimHost(t, h))
    \\/ (\\E t \\in Tenants, h \\in Hosts, k \\in {"activate", "archive"} : EnqueueWebhook(t, h, k))
    \\/ ProcessWebhook
    \\/ Stutter

Spec == Init /\\ [][Next]_vars /\\ WF_vars(ProcessWebhook)

TypeOK ==
    /\\ hostOwner \\in [Hosts -> Tenants \\cup {"none"}]
    /\\ hostLive \\in [Hosts -> BOOLEAN]
    /\\ tenantPaid \\in [Tenants -> BOOLEAN]
    /\\ nonce \\in [Tenants -> 0..2]
    /\\ enqueued \\in 0..2
    /\\ Len(webhooks) <= 2

LiveHostAlwaysOwnedAndPaid ==
    \\A h \\in Hosts : hostLive[h] => (hostOwner[h] # "none" /\\ tenantPaid[hostOwner[h]])

HostOwnerNeverHijacked ==
    [][\\A h \\in Hosts : hostOwner[h] # "none" => hostOwner'[h] = hostOwner[h]]_vars

WebhooksEventuallyDrain ==
    [](Len(webhooks) > 0 ~> Len(webhooks) = 0)
====
`,
      cfg: `SPECIFICATION Spec
INVARIANT TypeOK
INVARIANT LiveHostAlwaysOwnedAndPaid
PROPERTY HostOwnerNeverHijacked
PROPERTY WebhooksEventuallyDrain
`,
    },
    {
      id: "13_parity_extends_shadowing",
      group: "parity-regression",
      moduleName: "ParityExtendsShadow",
      description: "Redefining operator imported via EXTENDS (EmptyBag from Bags): TLC SANY rejects (150), everystate 0.4.1 accepts (0)",
      expectedOutcome: "parse_error",
      workers: "1",
      tla: `---- MODULE ParityExtendsShadow ----
EXTENDS Naturals, Bags
EmptyBag == SetToBag({})
VARIABLE x
Init == x = EmptyBag
Next == UNCHANGED x
Spec == Init /\\ [][Next]_x
====
`,
      cfg: `SPECIFICATION Spec
`,
    },
    {
      id: "14_parity_unbound_fairness",
      group: "parity-regression",
      moduleName: "ParityUnboundFairness",
      description: "SYMMETRY + WF_x(x' # x) with unconstrained primed var in fairness action: TLC crashes (255), everystate 0.4.1 passes (0)",
      expectedOutcome: "runtime_error",
      workers: "1",
      tla: `---- MODULE ParityUnboundFairness ----
EXTENDS TLC
CONSTANT S
VARIABLE x
Perms == Permutations(S)
Init == x \\in S
Next == x' \\in S
Spec == Init /\\ [][Next]_x /\\ WF_x(x' # x)
Prop == <>(x \\in S)
====
`,
      cfg: `SPECIFICATION Spec
CONSTANT S = {a, b}
SYMMETRY Perms
PROPERTY Prop
`,
    },
  ];
}

function summarizeChecker(r) {
  return {
    exitCode: r.exitCode,
    status: r.status,
    rawStatus: r.rawStatus ?? null,
    violatedName: r.violatedName,
    generated: r.generated,
    distinct: r.distinct,
    depth: r.depth,
    traceLength: r.traceLength,
    lassoIndex: r.lassoIndex,
    durationMs: r.durationMs,
    errorMessage: r.errorMessage,
  };
}

function main() {
  fs.rmSync(CASES_DIR, { recursive: true, force: true });
  fs.mkdirSync(CASES_DIR, { recursive: true });

  const cases = buildCases();
  const results = [];

  console.log(`Running differential fuzz sweep (${cases.length} cases): everystate vs tlc...\n`);

  for (const tc of cases) {
    const dir = path.join(CASES_DIR, tc.id);
    fs.mkdirSync(dir, { recursive: true });
    const tlaPath = path.join(dir, `${tc.moduleName}.tla`);
    const cfgPath = path.join(dir, `${tc.moduleName}.cfg`);
    fs.writeFileSync(tlaPath, tc.tla, "utf8");
    fs.writeFileSync(cfgPath, tc.cfg, "utf8");

    const es = runEverystate({ tlaPath, cfgPath, workers: tc.workers });
    const tlc = runTlc({ tlaPath, cfgPath, workers: tc.workers });
    const cmp = compareResults(es, tlc);

    let diagnostics = null;
    if (cmp.parity === "MISMATCH") {
      const esTree = runEverystate({
        tlaPath,
        cfgPath,
        workers: "1",
        env: { EVERYSTATE_EVAL: "tree", EVERYSTATE_STEP_CACHE: "off" },
      });
      diagnostics = { treeEvalNoCache: summarizeChecker(esTree) };
    }

    const row = {
      id: tc.id,
      group: tc.group,
      moduleName: tc.moduleName,
      description: tc.description,
      expectedOutcome: tc.expectedOutcome,
      workers: tc.workers,
      parity: cmp.parity,
      speedupX: cmp.speedupX,
      issues: cmp.issues,
      warnings: cmp.warnings,
      everystate: summarizeChecker(es),
      tlc: summarizeChecker(tlc),
      diagnostics,
    };
    results.push(row);

    const statesStr =
      es.distinct !== null || tlc.distinct !== null
        ? `dist=${es.distinct ?? "-"}/${tlc.distinct ?? "-"}`
        : "dist=-/-";
    console.log(
      `[${cmp.parity.padEnd(8)}] ${tc.id.padEnd(32)} exit=${es.exitCode}/${tlc.exitCode} ${statesStr.padEnd(18)} es=${es.durationMs.toFixed(1)}ms tlc=${tlc.durationMs.toFixed(1)}ms (${cmp.speedupX ?? "-"}x)`,
    );
  }

  const passed = results.filter((r) => r.parity === "PASS").length;
  const mismatched = results.filter((r) => r.parity === "MISMATCH").length;
  const totalEsMs = Number(results.reduce((a, r) => a + r.everystate.durationMs, 0).toFixed(2));
  const totalTlcMs = Number(results.reduce((a, r) => a + r.tlc.durationMs, 0).toFixed(2));

  const report = {
    generatedAt: new Date().toISOString(),
    totalCases: results.length,
    passed,
    mismatched,
    totalEverystateMs: totalEsMs,
    totalTlcMs,
    aggregateSpeedupX: Number((totalTlcMs / Math.max(totalEsMs, 1)).toFixed(2)),
    cases: results,
  };

  fs.mkdirSync(path.dirname(REPORT_JSON), { recursive: true });
  fs.writeFileSync(REPORT_JSON, JSON.stringify(report, null, 2) + "\n", "utf8");

  const md = [
    "# Differential Fuzz Report (`everystate` vs JVM `tlc`)",
    "",
    `- **Cases:** ${results.length} (${passed} PASS, ${mismatched} MISMATCH)`,
    `- **Total time:** everystate ${totalEsMs} ms vs TLC ${totalTlcMs} ms (**${report.aggregateSpeedupX}x**)`,
    "",
    "| Case | Parity | Exit (es/tlc) | Status (es/tlc) | Distinct (es/tlc) | Generated (es/tlc) | Time ms (es/tlc) | Speedup |",
    "| --- | --- | --- | --- | --- | --- | --- | ---: |",
    ...results.map(
      (r) =>
        `| \`${r.id}\` | **${r.parity}** | ${r.everystate.exitCode}/${r.tlc.exitCode} | ${r.everystate.status}/${r.tlc.status} | ${r.everystate.distinct ?? "-"}/${r.tlc.distinct ?? "-"} | ${r.everystate.generated ?? "-"}/${r.tlc.generated ?? "-"} | ${r.everystate.durationMs}/${r.tlc.durationMs} | ${r.speedupX ?? "-"}x |`,
    ),
    "",
  ].join("\n");

  fs.writeFileSync(REPORT_MD, md, "utf8");
  console.log(`\nSummary: ${passed}/${results.length} PASS, ${mismatched} MISMATCH (${report.aggregateSpeedupX}x faster)`);
  console.log(`Wrote ${REPORT_JSON} and ${REPORT_MD}`);
}

main();
