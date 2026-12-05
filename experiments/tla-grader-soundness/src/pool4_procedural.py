"""Pool 4: Brand-New Unseen Procedural Distributed Protocol Families (`TLASoundness-v1` Preview).

8 completely fresh distributed-systems TLA+ protocol families (2 parameterized specs each = 16 specs),
authored from scratch with ZERO module, family, or source overlap against TLA+-Bench (146 gold specs)
or chattla-rft-corpora-v2.

Used for:
  1. Stage 1.5 true zero-peeking unseen validation of Grader v2 (`S1-G1`..`S1-G6` + Best-of-K frontier lift),
     eliminating any post-hoc overfitting critique from Stage 1 inspection of TLA+-Bench Held-Out specs.
  2. Clean MIT-licensed procedural protocol families ready for Stage 2 (`TLASoundness-v1`) GRPO RLVR
     without ever training on TLA+-Bench.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass
class ProceduralSpec:
    spec_id: int
    module: str
    protocol_family: str
    description: str
    tla_text: str
    cfg_text: str


POOL4_SPECS: list[ProceduralSpec] = [
    # -------------------------------------------------------------------------
    # Family 1: fencing_token_leases
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9101,
        module="FencingLeaseV1",
        protocol_family="fencing_token_leases",
        description=(
            "Model a distributed storage fencing-token lease protocol with a set of clients `Clients` "
            "and bounded fencing epoch `MaxEpoch`. A coordinator issues monotonically increasing fencing "
            "tokens (`nextTok` starts at 1, `active` starts at \"none\", `holderTok` maps each client to "
            "0 initially, and `storageEpoch` starts at 0). Actions: (1) `GrantLease` assigns `active' = c`, "
            "`holderTok' = [holderTok EXCEPT ![c] = nextTok]`, and increments `nextTok` while `nextTok <= MaxEpoch`; "
            "(2) `ExpireLease` clears `active' = \"none\"` when `active # \"none\"`; (3) `StorageWrite` allows any "
            "client `c` holding `holderTok[c] > 0` and `holderTok[c] >= storageEpoch` to update "
            "`storageEpoch' = holderTok[c]`. Enforce `TypeOK` and `EpochMonotonicity` (`storageEpoch < nextTok` "
            "and active client holds `holderTok[active] >= storageEpoch`)."
        ),
        tla_text=(
            "---- MODULE FencingLeaseV1 ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS Clients, MaxEpoch\n"
            "VARIABLES nextTok, active, holderTok, storageEpoch\n"
            "vars == <<nextTok, active, holderTok, storageEpoch>>\n\n"
            "TypeOK ==\n"
            "  /\\ nextTok \\in 1..(MaxEpoch + 1)\n"
            '  /\\ active \\in Clients \\cup {"none"}\n'
            "  /\\ holderTok \\in [Clients -> 0..MaxEpoch]\n"
            "  /\\ storageEpoch \\in 0..MaxEpoch\n\n"
            "Init ==\n"
            "  /\\ nextTok = 1\n"
            '  /\\ active = "none"\n'
            "  /\\ holderTok = [c \\in Clients |-> 0]\n"
            "  /\\ storageEpoch = 0\n\n"
            "GrantLease == \\E c \\in Clients : (\n"
            "  /\\ nextTok <= MaxEpoch\n"
            '  /\\ active = "none"\n'
            "  /\\ active' = c\n"
            "  /\\ holderTok' = [holderTok EXCEPT ![c] = nextTok]\n"
            "  /\\ nextTok' = nextTok + 1\n"
            "  /\\ UNCHANGED storageEpoch\n"
            ")\n\n"
            "ExpireLease ==\n"
            '  /\\ active # "none"\n'
            '  /\\ active\' = "none"\n'
            "  /\\ UNCHANGED <<nextTok, holderTok, storageEpoch>>\n\n"
            "StorageWrite == \\E c \\in Clients : (\n"
            "  /\\ holderTok[c] > 0\n"
            "  /\\ holderTok[c] >= storageEpoch\n"
            "  /\\ storageEpoch' = holderTok[c]\n"
            "  /\\ UNCHANGED <<nextTok, active, holderTok>>\n"
            ")\n\n"
            "Next == GrantLease \\/ ExpireLease \\/ StorageWrite\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "EpochSafety ==\n"
            "  /\\ storageEpoch < nextTok\n"
            '  /\\ (active # "none" => holderTok[active] >= storageEpoch)\n'
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Clients = {"c1", "c2"}\n'
            "          MaxEpoch = 3\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT EpochSafety\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9102,
        module="FencingLeaseRenew",
        protocol_family="fencing_token_leases",
        description=(
            "Model a renewable fencing-token lease server over `Clients` and `MaxEpoch`. Each client has a "
            "boolean `hasLease[c]` and token `tok[c]` (initially FALSE and 0); `epoch` starts at 1 and "
            "`committed` starts at 0. At most one client may hold `hasLease[c] = TRUE` at any time. "
            "Actions: `Acquire` grants lease to `c` when no client holds one and `epoch <= MaxEpoch`, setting "
            "`hasLease[c] = TRUE`, `tok[c] = epoch`, `epoch' = epoch + 1`; `Renew` lets the current holder "
            "bump its token to `epoch` when `epoch <= MaxEpoch`; `Release` clears `hasLease[c] = FALSE`; "
            "`CommitWrite` lets a client with `tok[c] > committed` advance `committed' = tok[c]`; "
            "`EpochDone` stutters when `epoch > MaxEpoch` and no client holds a lease. "
            "Verify `TypeOK`, `SingleHolder` (at most 1 client has `hasLease`), and `CommittedBounded` (`committed < epoch`)."
        ),
        tla_text=(
            "---- MODULE FencingLeaseRenew ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Clients, MaxEpoch\n"
            "VARIABLES hasLease, tok, epoch, committed\n"
            "vars == <<hasLease, tok, epoch, committed>>\n\n"
            "TypeOK ==\n"
            "  /\\ hasLease \\in [Clients -> BOOLEAN]\n"
            "  /\\ tok \\in [Clients -> 0..MaxEpoch]\n"
            "  /\\ epoch \\in 1..(MaxEpoch + 1)\n"
            "  /\\ committed \\in 0..MaxEpoch\n\n"
            "Init ==\n"
            "  /\\ hasLease = [c \\in Clients |-> FALSE]\n"
            "  /\\ tok = [c \\in Clients |-> 0]\n"
            "  /\\ epoch = 1\n"
            "  /\\ committed = 0\n\n"
            "Acquire == \\E c \\in Clients : (\n"
            "  /\\ epoch <= MaxEpoch\n"
            "  /\\ \\A x \\in Clients : ~hasLease[x]\n"
            "  /\\ hasLease' = [hasLease EXCEPT ![c] = TRUE]\n"
            "  /\\ tok' = [tok EXCEPT ![c] = epoch]\n"
            "  /\\ epoch' = epoch + 1\n"
            "  /\\ UNCHANGED committed\n"
            ")\n\n"
            "Renew == \\E c \\in Clients : (\n"
            "  /\\ hasLease[c]\n"
            "  /\\ epoch <= MaxEpoch\n"
            "  /\\ tok' = [tok EXCEPT ![c] = epoch]\n"
            "  /\\ epoch' = epoch + 1\n"
            "  /\\ UNCHANGED <<hasLease, committed>>\n"
            ")\n\n"
            "Release == \\E c \\in Clients : (\n"
            "  /\\ hasLease[c]\n"
            "  /\\ hasLease' = [hasLease EXCEPT ![c] = FALSE]\n"
            "  /\\ UNCHANGED <<tok, epoch, committed>>\n"
            ")\n\n"
            "CommitWrite == \\E c \\in Clients : (\n"
            "  /\\ tok[c] > committed\n"
            "  /\\ committed' = tok[c]\n"
            "  /\\ UNCHANGED <<hasLease, tok, epoch>>\n"
            ")\n\n"
            "EpochDone ==\n"
            "  /\\ epoch > MaxEpoch\n"
            "  /\\ \\A c \\in Clients : ~hasLease[c]\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == Acquire \\/ Renew \\/ Release \\/ CommitWrite \\/ EpochDone\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "SingleHolder == Cardinality({c \\in Clients : hasLease[c]}) <= 1\n"
            "CommittedBounded == committed < epoch\n"
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Clients = {"a", "b"}\n'
            "          MaxEpoch = 3\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT SingleHolder\n"
            "INVARIANT CommittedBounded\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 2: quorum_epoch_vote
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9103,
        module="QuorumVote2of3",
        protocol_family="quorum_epoch_vote",
        description=(
            "Model a single-round quorum voting protocol over voters `Voters` and candidate values `Vals` "
            "requiring at least `Quorum` distinct votes to decide a value. Variables: `voted` maps each voter "
            "to `\"none\"` or a value in `Vals`; `decided` is a subset of `Vals` (initially `{}`). "
            "Actions: `CastVote` lets a voter with `voted[v] = \"none\"` vote for some `val \\in Vals`; "
            "`Decide` adds `val` to `decided` when `Cardinality({v \\in Voters : voted[v] = val}) >= Quorum`; "
            "stuttering is permitted via `UNCHANGED vars` once decided. "
            "Verify `TypeOK`, `QuorumAgreement` (`Cardinality(decided) <= 1`), and `DecidedHasQuorum`."
        ),
        tla_text=(
            "---- MODULE QuorumVote2of3 ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Voters, Vals, Quorum\n"
            "VARIABLES voted, decided\n"
            "vars == <<voted, decided>>\n\n"
            "TypeOK ==\n"
            '  /\\ voted \\in [Voters -> Vals \\cup {"none"}]\n'
            "  /\\ decided \\subseteq Vals\n\n"
            "Init ==\n"
            '  /\\ voted = [v \\in Voters |-> "none"]\n'
            "  /\\ decided = {}\n\n"
            "CastVote == \\E v \\in Voters, val \\in Vals : (\n"
            '  /\\ voted[v] = "none"\n'
            "  /\\ voted' = [voted EXCEPT ![v] = val]\n"
            "  /\\ UNCHANGED decided\n"
            ")\n\n"
            "Decide == \\E val \\in Vals : (\n"
            "  /\\ val \\notin decided\n"
            "  /\\ Cardinality({v \\in Voters : voted[v] = val}) >= Quorum\n"
            "  /\\ decided' = decided \\cup {val}\n"
            "  /\\ UNCHANGED voted\n"
            ")\n\n"
            "Next == CastVote \\/ Decide \\/ UNCHANGED vars\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "QuorumAgreement == Cardinality(decided) <= 1\n"
            "DecidedHasQuorum == \\A val \\in decided : Cardinality({v \\in Voters : voted[v] = val}) >= Quorum\n"
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Voters = {"v1", "v2", "v3"}\n'
            '          Vals = {"x", "y"}\n'
            "          Quorum = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT QuorumAgreement\n"
            "INVARIANT DecidedHasQuorum\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9104,
        module="QuorumRejectOrAccept",
        protocol_family="quorum_epoch_vote",
        description=(
            "Model a two-outcome quorum approval gate over `Nodes` with threshold `Quorum`. Each node starts "
            "in `state[n] = \"pending\"` and transitions once to either `\"approve\"` (`VoteApprove`) or "
            "`\"reject\"` (`VoteReject`). Variable `outcome` starts at `\"open\"`. `FinalizeApprove` sets "
            "`outcome' = \"approved\"` when `outcome = \"open\"` and at least `Quorum` nodes approved; "
            "`FinalizeReject` sets `outcome' = \"rejected\"` when `outcome = \"open\"` and at least `Quorum` "
            "nodes rejected; `StutterDone` allows stuttering when `outcome # \"open\"`. "
            "Verify `TypeOK` and `OutcomeSoundness` (`outcome = \"approved\"` implies >= `Quorum` approvals "
            "and `outcome = \"rejected\"` implies >= `Quorum` rejections)."
        ),
        tla_text=(
            "---- MODULE QuorumRejectOrAccept ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Nodes, Quorum\n"
            "VARIABLES state, outcome\n"
            "vars == <<state, outcome>>\n\n"
            "TypeOK ==\n"
            '  /\\ state \\in [Nodes -> {"pending", "approve", "reject"}]\n'
            '  /\\ outcome \\in {"open", "approved", "rejected"}\n\n'
            "Init ==\n"
            '  /\\ state = [n \\in Nodes |-> "pending"]\n'
            '  /\\ outcome = "open"\n\n'
            "VoteApprove == \\E n \\in Nodes : (\n"
            '  /\\ state[n] = "pending"\n'
            '  /\\ state\' = [state EXCEPT ![n] = "approve"]\n'
            "  /\\ UNCHANGED outcome\n"
            ")\n\n"
            "VoteReject == \\E n \\in Nodes : (\n"
            '  /\\ state[n] = "pending"\n'
            '  /\\ state\' = [state EXCEPT ![n] = "reject"]\n'
            "  /\\ UNCHANGED outcome\n"
            ")\n\n"
            "FinalizeApprove ==\n"
            '  /\\ outcome = "open"\n'
            '  /\\ Cardinality({n \\in Nodes : state[n] = "approve"}) >= Quorum\n'
            '  /\\ outcome\' = "approved"\n'
            "  /\\ UNCHANGED state\n\n"
            "FinalizeReject ==\n"
            '  /\\ outcome = "open"\n'
            '  /\\ Cardinality({n \\in Nodes : state[n] = "reject"}) >= Quorum\n'
            '  /\\ outcome\' = "rejected"\n'
            "  /\\ UNCHANGED state\n\n"
            "StutterDone ==\n"
            '  /\\ outcome # "open"\n'
            "  /\\ UNCHANGED vars\n\n"
            "Next == VoteApprove \\/ VoteReject \\/ FinalizeApprove \\/ FinalizeReject \\/ StutterDone\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "OutcomeSoundness ==\n"
            '  /\\ (outcome = "approved" => Cardinality({n \\in Nodes : state[n] = "approve"}) >= Quorum)\n'
            '  /\\ (outcome = "rejected" => Cardinality({n \\in Nodes : state[n] = "reject"}) >= Quorum)\n'
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Nodes = {"n1", "n2", "n3"}\n'
            "          Quorum = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT OutcomeSoundness\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 3: causal_vector_gossip
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9105,
        module="CausalDelivery3",
        protocol_family="causal_vector_gossip",
        description=(
            "Model causal broadcast delivery over a chain of 3 events `{1, 2, 3}` (where event `i > 1` "
            "causally depends on `i - 1`) across nodes `Nodes`. Variable `sent` is the subset of `1..3` "
            "broadcast so far (initially `{}`), and `delivered[n]` is the subset of `1..3` delivered at node `n` "
            "(initially `{}`). Actions: `Publish` adds `e \\in 1..3` to `sent` only if `e \\notin sent` and "
            "`(e = 1 \\/ (e - 1) \\in sent)`; `Deliver` adds `e \\in sent` to `delivered[n]` only if "
            "`e \\notin delivered[n]` and `(e = 1 \\/ (e - 1) \\in delivered[n])`; `Idle` stutters when all "
            "nodes delivered `1..3`. Verify `TypeOK`, `DeliveredSubsetSent`, and `CausalClosed` "
            "(for all `n` and `e \\in delivered[n]`, `e > 1 => (e - 1) \\in delivered[n]`)."
        ),
        tla_text=(
            "---- MODULE CausalDelivery3 ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Nodes\n"
            "VARIABLES sent, delivered\n"
            "vars == <<sent, delivered>>\n\n"
            "Events == 1..3\n\n"
            "TypeOK ==\n"
            "  /\\ sent \\subseteq Events\n"
            "  /\\ delivered \\in [Nodes -> SUBSET Events]\n\n"
            "Init ==\n"
            "  /\\ sent = {}\n"
            "  /\\ delivered = [n \\in Nodes |-> {}]\n\n"
            "Publish == \\E e \\in Events : (\n"
            "  /\\ e \\notin sent\n"
            "  /\\ (e = 1 \\/ (e - 1) \\in sent)\n"
            "  /\\ sent' = sent \\cup {e}\n"
            "  /\\ UNCHANGED delivered\n"
            ")\n\n"
            "Deliver == \\E n \\in Nodes, e \\in Events : (\n"
            "  /\\ e \\in sent\n"
            "  /\\ e \\notin delivered[n]\n"
            "  /\\ (e = 1 \\/ (e - 1) \\in delivered[n])\n"
            "  /\\ delivered' = [delivered EXCEPT ![n] = @ \\cup {e}]\n"
            "  /\\ UNCHANGED sent\n"
            ")\n\n"
            "Idle ==\n"
            "  /\\ \\A n \\in Nodes : delivered[n] = Events\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == Publish \\/ Deliver \\/ Idle\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "DeliveredSubsetSent == \\A n \\in Nodes : delivered[n] \\subseteq sent\n"
            "CausalClosed == \\A n \\in Nodes : \\A e \\in delivered[n] : (e > 1 => (e - 1) \\in delivered[n])\n"
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Nodes = {"n1", "n2"}\n'
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT DeliveredSubsetSent\n"
            "INVARIANT CausalClosed\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9106,
        module="GossipMonotoneClock",
        protocol_family="causal_vector_gossip",
        description=(
            "Model monotone anti-entropy gossip over nodes `Nodes` with bounded version `MaxVer`. "
            "Each node stores a local version `ver[n] \\in 0..MaxVer` (initially 0) and a shadow `maxSeen` "
            "(initially 0) tracking the highest version originated across the cluster. Actions: `Originate` "
            "lets a node `n` with `ver[n] < MaxVer` increment `ver[n]` by 1 and update `maxSeen'` to the "
            "maximum of `maxSeen` and `ver[n] + 1`; `GossipPull` lets node `b` with `ver[b] < ver[a]` adopt "
            "`ver[b]' = ver[a]`; `AllSynced` stutters when every node reached `MaxVer`. "
            "Verify `TypeOK`, `VersionsBoundedByMaxSeen`, and `MaxSeenAttained` (`maxSeen > 0 => \\E n : ver[n] = maxSeen`)."
        ),
        tla_text=(
            "---- MODULE GossipMonotoneClock ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS Nodes, MaxVer\n"
            "VARIABLES ver, maxSeen\n"
            "vars == <<ver, maxSeen>>\n\n"
            "TypeOK ==\n"
            "  /\\ ver \\in [Nodes -> 0..MaxVer]\n"
            "  /\\ maxSeen \\in 0..MaxVer\n\n"
            "Init ==\n"
            "  /\\ ver = [n \\in Nodes |-> 0]\n"
            "  /\\ maxSeen = 0\n\n"
            "Originate == \\E n \\in Nodes : (\n"
            "  /\\ ver[n] < MaxVer\n"
            "  /\\ ver' = [ver EXCEPT ![n] = ver[n] + 1]\n"
            "  /\\ maxSeen' = IF ver[n] + 1 > maxSeen THEN ver[n] + 1 ELSE maxSeen\n"
            ")\n\n"
            "GossipPull == \\E a \\in Nodes, b \\in Nodes : (\n"
            "  /\\ ver[b] < ver[a]\n"
            "  /\\ ver' = [ver EXCEPT ![b] = ver[a]]\n"
            "  /\\ UNCHANGED maxSeen\n"
            ")\n\n"
            "AllSynced ==\n"
            "  /\\ \\A n \\in Nodes : ver[n] = MaxVer\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == Originate \\/ GossipPull \\/ AllSynced\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "VersionsBoundedByMaxSeen == \\A n \\in Nodes : ver[n] <= maxSeen\n"
            "MaxSeenAttained == \\E n \\in Nodes : ver[n] = maxSeen\n"
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Nodes = {"n1", "n2", "n3"}\n'
            "          MaxVer = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT VersionsBoundedByMaxSeen\n"
            "INVARIANT MaxSeenAttained\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 4: replicated_wal_leader
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9107,
        module="WalLeaderAppend",
        protocol_family="replicated_wal_leader",
        description=(
            "Model a single-leader write-ahead log (WAL) replicating integer indices up to `MaxLog` across "
            "followers `Followers`. Variables: `leaderLen` (0..MaxLog), `followerLen` (`[Followers -> 0..MaxLog]`), "
            "`commitIdx` (0..MaxLog), all initially 0. Actions: `LeaderAppend` increments `leaderLen` when "
            "`leaderLen < MaxLog`; `ReplicateStep` increments `followerLen[f]` when `followerLen[f] < leaderLen`; "
            "`AdvanceCommit` increments `commitIdx` when `commitIdx < leaderLen` and at least `Quorum` followers "
            "have `followerLen[f] >= commitIdx + 1`; `DoneStutter` stutters when `commitIdx = MaxLog`. "
            "Verify `TypeOK`, `FollowerBoundedByLeader`, and `CommitReplicated`."
        ),
        tla_text=(
            "---- MODULE WalLeaderAppend ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Followers, MaxLog, Quorum\n"
            "VARIABLES leaderLen, followerLen, commitIdx\n"
            "vars == <<leaderLen, followerLen, commitIdx>>\n\n"
            "TypeOK ==\n"
            "  /\\ leaderLen \\in 0..MaxLog\n"
            "  /\\ followerLen \\in [Followers -> 0..MaxLog]\n"
            "  /\\ commitIdx \\in 0..MaxLog\n\n"
            "Init ==\n"
            "  /\\ leaderLen = 0\n"
            "  /\\ followerLen = [f \\in Followers |-> 0]\n"
            "  /\\ commitIdx = 0\n\n"
            "LeaderAppend ==\n"
            "  /\\ leaderLen < MaxLog\n"
            "  /\\ leaderLen' = leaderLen + 1\n"
            "  /\\ UNCHANGED <<followerLen, commitIdx>>\n\n"
            "ReplicateStep == \\E f \\in Followers : (\n"
            "  /\\ followerLen[f] < leaderLen\n"
            "  /\\ followerLen' = [followerLen EXCEPT ![f] = followerLen[f] + 1]\n"
            "  /\\ UNCHANGED <<leaderLen, commitIdx>>\n"
            ")\n\n"
            "AdvanceCommit ==\n"
            "  /\\ commitIdx < leaderLen\n"
            "  /\\ Cardinality({f \\in Followers : followerLen[f] >= commitIdx + 1}) >= Quorum\n"
            "  /\\ commitIdx' = commitIdx + 1\n"
            "  /\\ UNCHANGED <<leaderLen, followerLen>>\n\n"
            "DoneStutter ==\n"
            "  /\\ commitIdx = MaxLog\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == LeaderAppend \\/ ReplicateStep \\/ AdvanceCommit \\/ DoneStutter\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "FollowerBoundedByLeader == \\A f \\in Followers : followerLen[f] <= leaderLen\n"
            "CommitReplicated ==\n"
            "  /\\ commitIdx <= leaderLen\n"
            "  /\\ (commitIdx > 0 => Cardinality({f \\in Followers : followerLen[f] >= commitIdx}) >= Quorum)\n"
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Followers = {"f1", "f2"}\n'
            "          MaxLog = 3\n"
            "          Quorum = 1\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT FollowerBoundedByLeader\n"
            "INVARIANT CommitReplicated\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9108,
        module="WalSnapshotCompact",
        protocol_family="replicated_wal_leader",
        description=(
            "Model WAL log append, commit, and snapshot compaction bounded by `MaxIdx`. Variables `appended`, "
            "`committed`, and `compacted` all start at 0 (`0..MaxIdx`). Actions: `AppendEntry` increments "
            "`appended` when `appended < MaxIdx`; `CommitEntry` increments `committed` when `committed < appended`; "
            "`CompactPrefix` advances `compacted` by 1 when `compacted < committed`; `Done` stutters when "
            "`compacted = MaxIdx`. Verify `TypeOK` and `LogOrderInvariant` (`compacted <= committed /\\ committed <= appended`)."
        ),
        tla_text=(
            "---- MODULE WalSnapshotCompact ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxIdx\n"
            "VARIABLES appended, committed, compacted\n"
            "vars == <<appended, committed, compacted>>\n\n"
            "TypeOK ==\n"
            "  /\\ appended \\in 0..MaxIdx\n"
            "  /\\ committed \\in 0..MaxIdx\n"
            "  /\\ compacted \\in 0..MaxIdx\n\n"
            "Init ==\n"
            "  /\\ appended = 0\n"
            "  /\\ committed = 0\n"
            "  /\\ compacted = 0\n\n"
            "AppendEntry ==\n"
            "  /\\ appended < MaxIdx\n"
            "  /\\ appended' = appended + 1\n"
            "  /\\ UNCHANGED <<committed, compacted>>\n\n"
            "CommitEntry ==\n"
            "  /\\ committed < appended\n"
            "  /\\ committed' = committed + 1\n"
            "  /\\ UNCHANGED <<appended, compacted>>\n\n"
            "CompactPrefix ==\n"
            "  /\\ compacted < committed\n"
            "  /\\ compacted' = compacted + 1\n"
            "  /\\ UNCHANGED <<appended, committed>>\n\n"
            "Done ==\n"
            "  /\\ compacted = MaxIdx\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == AppendEntry \\/ CommitEntry \\/ CompactPrefix \\/ Done\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "LogOrderInvariant == compacted <= committed /\\ committed <= appended\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT MaxIdx = 4\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT LogOrderInvariant\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 5: credit_flow_control
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9109,
        module="CreditWindowFlow",
        protocol_family="credit_flow_control",
        description=(
            "Model credit-based network flow control with window `MaxWin`. Variables: `credits` (starts at "
            "`MaxWin`), `inFlight` (starts at 0), `buffered` (starts at 0), `pendingAck` (starts at 0). "
            "Actions: `SendFrame` consumes 1 credit (`credits > 0`) and increments `inFlight`; `RecvFrame` "
            "moves 1 from `inFlight` to `buffered`; `ConsumeFrame` moves 1 from `buffered` to `pendingAck`; "
            "`ReturnCredit` moves 1 from `pendingAck` back to `credits`. "
            "Verify `TypeOK`, `CreditConservation` (`credits + inFlight + buffered + pendingAck = MaxWin`), "
            "and `WindowBound` (`inFlight + buffered <= MaxWin`)."
        ),
        tla_text=(
            "---- MODULE CreditWindowFlow ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS MaxWin\n"
            "VARIABLES credits, inFlight, buffered, pendingAck\n"
            "vars == <<credits, inFlight, buffered, pendingAck>>\n\n"
            "TypeOK ==\n"
            "  /\\ credits \\in 0..MaxWin\n"
            "  /\\ inFlight \\in 0..MaxWin\n"
            "  /\\ buffered \\in 0..MaxWin\n"
            "  /\\ pendingAck \\in 0..MaxWin\n\n"
            "Init ==\n"
            "  /\\ credits = MaxWin\n"
            "  /\\ inFlight = 0\n"
            "  /\\ buffered = 0\n"
            "  /\\ pendingAck = 0\n\n"
            "SendFrame ==\n"
            "  /\\ credits > 0\n"
            "  /\\ credits' = credits - 1\n"
            "  /\\ inFlight' = inFlight + 1\n"
            "  /\\ UNCHANGED <<buffered, pendingAck>>\n\n"
            "RecvFrame ==\n"
            "  /\\ inFlight > 0\n"
            "  /\\ inFlight' = inFlight - 1\n"
            "  /\\ buffered' = buffered + 1\n"
            "  /\\ UNCHANGED <<credits, pendingAck>>\n\n"
            "ConsumeFrame ==\n"
            "  /\\ buffered > 0\n"
            "  /\\ buffered' = buffered - 1\n"
            "  /\\ pendingAck' = pendingAck + 1\n"
            "  /\\ UNCHANGED <<credits, inFlight>>\n\n"
            "ReturnCredit ==\n"
            "  /\\ pendingAck > 0\n"
            "  /\\ pendingAck' = pendingAck - 1\n"
            "  /\\ credits' = credits + 1\n"
            "  /\\ UNCHANGED <<inFlight, buffered>>\n\n"
            "Next == SendFrame \\/ RecvFrame \\/ ConsumeFrame \\/ ReturnCredit\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "CreditConservation == credits + inFlight + buffered + pendingAck = MaxWin\n"
            "WindowBound == inFlight + buffered <= MaxWin\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT MaxWin = 3\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT CreditConservation\n"
            "INVARIANT WindowBound\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9110,
        module="BackpressureQueue",
        protocol_family="credit_flow_control",
        description=(
            "Model a bounded backpressure queue with capacity `Cap` and high-water pause flag `paused` (BOOLEAN). "
            "Variables: `qLen` (`0..Cap`, initially 0) and `paused` (initially FALSE). Actions: `Enqueue` runs "
            "only when `~paused /\\ qLen < Cap`, increments `qLen`, and sets `paused' = (qLen + 1 = Cap)`; "
            "`Dequeue` runs when `qLen > 0`, decrements `qLen`, and clears `paused' = FALSE` when `qLen - 1 = 0` "
            "(else preserves `paused`); `ResumeCheck` clears `paused' = FALSE` when `paused /\\ qLen < Cap`. "
            "Verify `TypeOK` and `BackpressureSafe` (`qLen = Cap => paused`)."
        ),
        tla_text=(
            "---- MODULE BackpressureQueue ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS Cap\n"
            "VARIABLES qLen, paused\n"
            "vars == <<qLen, paused>>\n\n"
            "TypeOK ==\n"
            "  /\\ qLen \\in 0..Cap\n"
            "  /\\ paused \\in BOOLEAN\n\n"
            "Init ==\n"
            "  /\\ qLen = 0\n"
            "  /\\ paused = FALSE\n\n"
            "Enqueue ==\n"
            "  /\\ ~paused\n"
            "  /\\ qLen < Cap\n"
            "  /\\ qLen' = qLen + 1\n"
            "  /\\ paused' = (qLen + 1 = Cap)\n\n"
            "Dequeue ==\n"
            "  /\\ qLen > 0\n"
            "  /\\ qLen' = qLen - 1\n"
            "  /\\ paused' = IF qLen - 1 = 0 THEN FALSE ELSE paused\n\n"
            "ResumeCheck ==\n"
            "  /\\ paused\n"
            "  /\\ qLen < Cap\n"
            "  /\\ paused' = FALSE\n"
            "  /\\ UNCHANGED qLen\n\n"
            "Next == Enqueue \\/ Dequeue \\/ ResumeCheck\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "BackpressureSafe == (qLen = Cap => paused)\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT Cap = 4\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT BackpressureSafe\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 6: sharded_ordered_locks
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9111,
        module="OrderedShardLock",
        protocol_family="sharded_ordered_locks",
        description=(
            "Model deadlock-free ordered acquisition of two shard locks (`s1` then `s2`) by workers `Workers`. "
            "Variables: `lock1` and `lock2` in `Workers \\cup {\"free\"}` (initially `\"free\"`), and `phase[w]` "
            "in `{\"idle\", \"hold1\", \"hold12\"}` (initially `\"idle\"`). Actions: `Grab1` lets an idle worker "
            "acquire `lock1` when `lock1 = \"free\"` (`phase[w]' = \"hold1\"`); `Grab2` lets a `\"hold1\"` worker "
            "acquire `lock2` when `lock2 = \"free\"` (`phase[w]' = \"hold12\"`); `ReleaseAll` lets a `\"hold12\"` "
            "worker release both locks and return to `\"idle\"`. Verify `TypeOK`, `MutualExclusion` (at most 1 "
            "worker in `\"hold12\"`), and `LockOwnershipConsistent`."
        ),
        tla_text=(
            "---- MODULE OrderedShardLock ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Workers\n"
            "VARIABLES lock1, lock2, phase\n"
            "vars == <<lock1, lock2, phase>>\n\n"
            "TypeOK ==\n"
            '  /\\ lock1 \\in Workers \\cup {"free"}\n'
            '  /\\ lock2 \\in Workers \\cup {"free"}\n'
            '  /\\ phase \\in [Workers -> {"idle", "hold1", "hold12"}]\n\n'
            "Init ==\n"
            '  /\\ lock1 = "free"\n'
            '  /\\ lock2 = "free"\n'
            '  /\\ phase = [w \\in Workers |-> "idle"]\n\n'
            "Grab1 == \\E w \\in Workers : (\n"
            '  /\\ phase[w] = "idle"\n'
            '  /\\ lock1 = "free"\n'
            "  /\\ lock1' = w\n"
            '  /\\ phase\' = [phase EXCEPT ![w] = "hold1"]\n'
            "  /\\ UNCHANGED lock2\n"
            ")\n\n"
            "Grab2 == \\E w \\in Workers : (\n"
            '  /\\ phase[w] = "hold1"\n'
            '  /\\ lock2 = "free"\n'
            "  /\\ lock2' = w\n"
            '  /\\ phase\' = [phase EXCEPT ![w] = "hold12"]\n'
            "  /\\ UNCHANGED lock1\n"
            ")\n\n"
            "ReleaseAll == \\E w \\in Workers : (\n"
            '  /\\ phase[w] = "hold12"\n'
            '  /\\ lock1\' = "free"\n'
            '  /\\ lock2\' = "free"\n'
            '  /\\ phase\' = [phase EXCEPT ![w] = "idle"]\n'
            ")\n\n"
            "Next == Grab1 \\/ Grab2 \\/ ReleaseAll\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            'MutualExclusion == Cardinality({w \\in Workers : phase[w] = "hold12"}) <= 1\n'
            "LockOwnershipConsistent ==\n"
            '  /\\ \\A w \\in Workers : (phase[w] = "hold1" => lock1 = w)\n'
            '  /\\ \\A w \\in Workers : (phase[w] = "hold12" => (lock1 = w /\\ lock2 = w))\n'
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Workers = {"w1", "w2"}\n'
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT MutualExclusion\n"
            "INVARIANT LockOwnershipConsistent\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9112,
        module="TwoShardTransfer",
        protocol_family="sharded_ordered_locks",
        description=(
            "Model an atomic balance transfer across two shards with integer balances `balA` and `balB` "
            "(initially `InitBal` each) and an escrow transit register `escrow` (initially 0). "
            "Actions: `DebitA` moves 1 unit from `balA` (`balA > 0 /\\ escrow = 0`) into `escrow`; "
            "`CreditB` moves `escrow` (`escrow > 0`) into `balB` and resets `escrow' = 0`; "
            "`RefundA` moves `escrow` (`escrow > 0`) back into `balA` and resets `escrow' = 0`; "
            "`TransferBtoA` directly moves 1 unit from `balB` (`balB > 0 /\\ escrow = 0`) to `balA`. "
            "Verify `TypeOK` and `TotalConserved` (`balA + balB + escrow = 2 * InitBal`)."
        ),
        tla_text=(
            "---- MODULE TwoShardTransfer ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS InitBal\n"
            "VARIABLES balA, balB, escrow\n"
            "vars == <<balA, balB, escrow>>\n\n"
            "TypeOK ==\n"
            "  /\\ balA \\in 0..(2 * InitBal)\n"
            "  /\\ balB \\in 0..(2 * InitBal)\n"
            "  /\\ escrow \\in 0..1\n\n"
            "Init ==\n"
            "  /\\ balA = InitBal\n"
            "  /\\ balB = InitBal\n"
            "  /\\ escrow = 0\n\n"
            "DebitA ==\n"
            "  /\\ escrow = 0\n"
            "  /\\ balA > 0\n"
            "  /\\ balA' = balA - 1\n"
            "  /\\ escrow' = 1\n"
            "  /\\ UNCHANGED balB\n\n"
            "CreditB ==\n"
            "  /\\ escrow = 1\n"
            "  /\\ balB' = balB + 1\n"
            "  /\\ escrow' = 0\n"
            "  /\\ UNCHANGED balA\n\n"
            "RefundA ==\n"
            "  /\\ escrow = 1\n"
            "  /\\ balA' = balA + 1\n"
            "  /\\ escrow' = 0\n"
            "  /\\ UNCHANGED balB\n\n"
            "TransferBtoA ==\n"
            "  /\\ escrow = 0\n"
            "  /\\ balB > 0\n"
            "  /\\ balB' = balB - 1\n"
            "  /\\ balA' = balA + 1\n"
            "  /\\ UNCHANGED escrow\n\n"
            "Next == DebitA \\/ CreditB \\/ RefundA \\/ TransferBtoA\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "TotalConserved == balA + balB + escrow = 2 * InitBal\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANT InitBal = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT TotalConserved\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 7: saga_compensation_workflow (includes idiomatic terminal stutter!)
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9113,
        module="SagaCompensate2",
        protocol_family="saga_compensation_workflow",
        description=(
            "Model a 2-step distributed saga with compensating rollback. Variables: `step1` in "
            "`{\"init\", \"done\", \"compensated\"}`, `step2` in `{\"init\", \"done\", \"failed\"}`, "
            "and `saga` in `{\"running\", \"committed\", \"aborted\"}`. Initially `step1 = \"init\"`, "
            "`step2 = \"init\"`, `saga = \"running\"`. Actions: `ExecStep1` sets `step1' = \"done\"` when "
            "`step1 = \"init\" /\\ saga = \"running\"`; `ExecStep2OK` sets `step2' = \"done\"` and "
            "`saga' = \"committed\"` when `step1 = \"done\" /\\ step2 = \"init\"`; `ExecStep2Fail` sets "
            "`step2' = \"failed\"` when `step1 = \"done\" /\\ step2 = \"init\"`; `CompensateStep1` sets "
            "`step1' = \"compensated\"` and `saga' = \"aborted\"` when `step1 = \"done\" /\\ step2 = \"failed\"`. "
            "Include idiomatic terminal stuttering `\\/ UNCHANGED vars` in `Next`. "
            "Verify `TypeOK` and `SagaConsistency` (`saga = \"committed\" => step1 = \"done\" /\\ step2 = \"done\"` "
            "and `saga = \"aborted\" => step1 = \"compensated\" /\\ step2 = \"failed\"`)."
        ),
        tla_text=(
            "---- MODULE SagaCompensate2 ----\n"
            "EXTENDS Naturals\n"
            "VARIABLES step1, step2, saga\n"
            "vars == <<step1, step2, saga>>\n\n"
            "TypeOK ==\n"
            '  /\\ step1 \\in {"init", "done", "compensated"}\n'
            '  /\\ step2 \\in {"init", "done", "failed"}\n'
            '  /\\ saga \\in {"running", "committed", "aborted"}\n\n'
            "Init ==\n"
            '  /\\ step1 = "init"\n'
            '  /\\ step2 = "init"\n'
            '  /\\ saga = "running"\n\n'
            "ExecStep1 ==\n"
            '  /\\ saga = "running"\n'
            '  /\\ step1 = "init"\n'
            '  /\\ step1\' = "done"\n'
            "  /\\ UNCHANGED <<step2, saga>>\n\n"
            "ExecStep2OK ==\n"
            '  /\\ saga = "running"\n'
            '  /\\ step1 = "done"\n'
            '  /\\ step2 = "init"\n'
            '  /\\ step2\' = "done"\n'
            '  /\\ saga\' = "committed"\n'
            "  /\\ UNCHANGED step1\n\n"
            "ExecStep2Fail ==\n"
            '  /\\ saga = "running"\n'
            '  /\\ step1 = "done"\n'
            '  /\\ step2 = "init"\n'
            '  /\\ step2\' = "failed"\n'
            "  /\\ UNCHANGED <<step1, saga>>\n\n"
            "CompensateStep1 ==\n"
            '  /\\ saga = "running"\n'
            '  /\\ step1 = "done"\n'
            '  /\\ step2 = "failed"\n'
            '  /\\ step1\' = "compensated"\n'
            '  /\\ saga\' = "aborted"\n'
            "  /\\ UNCHANGED step2\n\n"
            "Next == ExecStep1 \\/ ExecStep2OK \\/ ExecStep2Fail \\/ CompensateStep1 \\/ UNCHANGED vars\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "SagaConsistency ==\n"
            '  /\\ (saga = "committed" => (step1 = "done" /\\ step2 = "done"))\n'
            '  /\\ (saga = "aborted" => (step1 = "compensated" /\\ step2 = "failed"))\n'
            "====\n"
        ),
        cfg_text=(
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT SagaConsistency\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9114,
        module="SagaBatchOrders",
        protocol_family="saga_compensation_workflow",
        description=(
            "Model parallel order sagas over `Orders` with per-order `status[o]` in "
            "`{\"new\", \"reserved\", \"paid\", \"shipped\", \"refunded\"}` and `inventory` (starts at `Stock`). "
            "Actions: `Reserve` transitions `\"new\" -> \"reserved\"` while `inventory > 0` (`inventory' = inventory - 1`); "
            "`Pay` transitions `\"reserved\" -> \"paid\"`; `Ship` transitions `\"paid\" -> \"shipped\"`; "
            "`CancelRefund` transitions `\"reserved\"` or `\"paid\"` to `\"refunded\"` and restores `inventory' = inventory + 1`; "
            "`TerminalStutter` stutters when all orders are `\"shipped\"` or `\"refunded\"`. "
            "Verify `TypeOK` and `InventoryConservation` (`inventory + Cardinality({o \\in Orders : status[o] \\in {\"reserved\", \"paid\", \"shipped\"}}) = Stock`)."
        ),
        tla_text=(
            "---- MODULE SagaBatchOrders ----\n"
            "EXTENDS Naturals, FiniteSets\n"
            "CONSTANTS Orders, Stock\n"
            "VARIABLES status, inventory\n"
            "vars == <<status, inventory>>\n\n"
            "TypeOK ==\n"
            '  /\\ status \\in [Orders -> {"new", "reserved", "paid", "shipped", "refunded"}]\n'
            "  /\\ inventory \\in 0..Stock\n\n"
            "Init ==\n"
            '  /\\ status = [o \\in Orders |-> "new"]\n'
            "  /\\ inventory = Stock\n\n"
            "Reserve == \\E o \\in Orders : (\n"
            '  /\\ status[o] = "new"\n'
            "  /\\ inventory > 0\n"
            '  /\\ status\' = [status EXCEPT ![o] = "reserved"]\n'
            "  /\\ inventory' = inventory - 1\n"
            ")\n\n"
            "Pay == \\E o \\in Orders : (\n"
            '  /\\ status[o] = "reserved"\n'
            '  /\\ status\' = [status EXCEPT ![o] = "paid"]\n'
            "  /\\ UNCHANGED inventory\n"
            ")\n\n"
            "Ship == \\E o \\in Orders : (\n"
            '  /\\ status[o] = "paid"\n'
            '  /\\ status\' = [status EXCEPT ![o] = "shipped"]\n'
            "  /\\ UNCHANGED inventory\n"
            ")\n\n"
            "CancelRefund == \\E o \\in Orders : (\n"
            '  /\\ status[o] \\in {"reserved", "paid"}\n'
            '  /\\ status\' = [status EXCEPT ![o] = "refunded"]\n'
            "  /\\ inventory' = inventory + 1\n"
            ")\n\n"
            "TerminalStutter ==\n"
            '  /\\ \\A o \\in Orders : status[o] \\in {"shipped", "refunded"}\n'
            "  /\\ UNCHANGED vars\n\n"
            "Next == Reserve \\/ Pay \\/ Ship \\/ CancelRefund \\/ TerminalStutter\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "InventoryConservation ==\n"
            '  inventory + Cardinality({o \\in Orders : status[o] \\in {"reserved", "paid", "shipped"}}) = Stock\n'
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Orders = {"o1", "o2"}\n'
            "          Stock = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT InventoryConservation\n"
        ),
    ),
    # -------------------------------------------------------------------------
    # Family 8: token_bucket_ratelimit
    # -------------------------------------------------------------------------
    ProceduralSpec(
        spec_id=9115,
        module="RateLimitBucket",
        protocol_family="token_bucket_ratelimit",
        description=(
            "Model a token-bucket rate limiter with capacity `Cap` and total refill budget `MaxRefills`. "
            "Variables: `tokens` (starts at `Cap`), `refills` (starts at 0), `served` (starts at 0). "
            "Actions: `ServeReq` decrements `tokens` (`tokens > 0`) and increments `served`; "
            "`RefillOne` increments `tokens` (`tokens < Cap /\\ refills < MaxRefills`) and increments `refills`; "
            "`IdleDone` stutters when `tokens = 0 /\\ refills = MaxRefills`. "
            "Verify `TypeOK` and `RateBudgetInvariant` (`served + tokens = Cap + refills` and `tokens <= Cap`)."
        ),
        tla_text=(
            "---- MODULE RateLimitBucket ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS Cap, MaxRefills\n"
            "VARIABLES tokens, refills, served\n"
            "vars == <<tokens, refills, served>>\n\n"
            "TypeOK ==\n"
            "  /\\ tokens \\in 0..Cap\n"
            "  /\\ refills \\in 0..MaxRefills\n"
            "  /\\ served \\in 0..(Cap + MaxRefills)\n\n"
            "Init ==\n"
            "  /\\ tokens = Cap\n"
            "  /\\ refills = 0\n"
            "  /\\ served = 0\n\n"
            "ServeReq ==\n"
            "  /\\ tokens > 0\n"
            "  /\\ tokens' = tokens - 1\n"
            "  /\\ served' = served + 1\n"
            "  /\\ UNCHANGED refills\n\n"
            "RefillOne ==\n"
            "  /\\ tokens < Cap\n"
            "  /\\ refills < MaxRefills\n"
            "  /\\ tokens' = tokens + 1\n"
            "  /\\ refills' = refills + 1\n"
            "  /\\ UNCHANGED served\n\n"
            "IdleDone ==\n"
            "  /\\ tokens = 0\n"
            "  /\\ refills = MaxRefills\n"
            "  /\\ UNCHANGED vars\n\n"
            "Next == ServeReq \\/ RefillOne \\/ IdleDone\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "RateBudgetInvariant == (served + tokens = Cap + refills) /\\ (tokens <= Cap)\n"
            "====\n"
        ),
        cfg_text=(
            "CONSTANTS Cap = 2\n"
            "          MaxRefills = 2\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT RateBudgetInvariant\n"
        ),
    ),
    ProceduralSpec(
        spec_id=9116,
        module="BurstQuotaGate",
        protocol_family="token_bucket_ratelimit",
        description=(
            "Model a per-tenant burst quota gate over `Tenants` with per-tenant cap `PerCap` and global "
            "concurrency ceiling `GlobalCap`. Variables: `used` (`[Tenants -> 0..PerCap]`, initially 0) and "
            "`totalUsed` (`0..GlobalCap`, initially 0). Actions: `Admit` lets tenant `t` increment `used[t]` "
            "and `totalUsed` when `used[t] < PerCap /\\ totalUsed < GlobalCap`; `Complete` lets tenant `t` "
            "with `used[t] > 0` decrement `used[t]` and `totalUsed`. "
            "Verify `TypeOK`, `GlobalCapSafe` (`totalUsed <= GlobalCap`), and `QuotaSumConsistent` "
            "(`\\A t \\in Tenants : used[t] <= totalUsed`)."
        ),
        tla_text=(
            "---- MODULE BurstQuotaGate ----\n"
            "EXTENDS Naturals\n"
            "CONSTANTS Tenants, PerCap, GlobalCap\n"
            "VARIABLES used, totalUsed\n"
            "vars == <<used, totalUsed>>\n\n"
            "TypeOK ==\n"
            "  /\\ used \\in [Tenants -> 0..PerCap]\n"
            "  /\\ totalUsed \\in 0..GlobalCap\n\n"
            "Init ==\n"
            "  /\\ used = [t \\in Tenants |-> 0]\n"
            "  /\\ totalUsed = 0\n\n"
            "Admit == \\E t \\in Tenants : (\n"
            "  /\\ used[t] < PerCap\n"
            "  /\\ totalUsed < GlobalCap\n"
            "  /\\ used' = [used EXCEPT ![t] = used[t] + 1]\n"
            "  /\\ totalUsed' = totalUsed + 1\n"
            ")\n\n"
            "Complete == \\E t \\in Tenants : (\n"
            "  /\\ used[t] > 0\n"
            "  /\\ used' = [used EXCEPT ![t] = used[t] - 1]\n"
            "  /\\ totalUsed' = totalUsed - 1\n"
            ")\n\n"
            "Next == Admit \\/ Complete\n"
            "Spec == Init /\\ [][Next]_vars\n\n"
            "GlobalCapSafe == totalUsed <= GlobalCap\n"
            "QuotaSumConsistent == \\A t \\in Tenants : used[t] <= totalUsed\n"
            "====\n"
        ),
        cfg_text=(
            'CONSTANTS Tenants = {"t1", "t2"}\n'
            "          PerCap = 2\n"
            "          GlobalCap = 3\n"
            "SPECIFICATION Spec\n"
            "INVARIANT TypeOK\n"
            "INVARIANT GlobalCapSafe\n"
            "INVARIANT QuotaSumConsistent\n"
        ),
    ),
]


def get_pool4_specs() -> list[ProceduralSpec]:
    return list(POOL4_SPECS)


def verify_zero_tlabench_overlap(tlabench_splits: dict[str, Any]) -> list[str]:
    """Programmatically verify ZERO module-name or protocol-family overlap with TLA+-Bench."""
    tla_mods = {str(s["module"]).lower() for s in tlabench_splits.get("specs", [])}
    tla_fams = {str(s["protocol_family"]).lower() for s in tlabench_splits.get("specs", [])}
    errs: list[str] = []
    for sp in POOL4_SPECS:
        if sp.module.lower() in tla_mods:
            errs.append(f"Module overlap with TLA+-Bench: {sp.module}")
        if sp.protocol_family.lower() in tla_fams:
            errs.append(f"Family overlap with TLA+-Bench: {sp.protocol_family}")
    return errs
