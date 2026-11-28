#!/usr/bin/env bash
set -euo pipefail

# Sets up isolated git worktrees inside .lanes/ so multiple frontier models
# (Gemini 4 Neon, GPT/Codex Sol, Claude Opus) + a cross-family Adversarial Soundness Auditor
# can race and audit in parallel without stepping on each other.
#
# Usage:
#   ./scripts/spawn-model-lanes.sh                 # create/verify default lanes: neon, sol, opus, auditor
#   ./scripts/spawn-model-lanes.sh neon sol        # create/verify specific lanes
#   ./scripts/spawn-model-lanes.sh --reset         # reset all lane worktrees back to current main HEAD
#   ./scripts/spawn-model-lanes.sh --status        # show git status + HEAD of every lane

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LANES_DIR="$ROOT/.lanes"

if [ ! -d "$ROOT/.git" ]; then
  echo "ERROR: $ROOT is not a git repo." >&2
  exit 1
fi

DEFAULT_LANES=(neon sol opus auditor)
MODE="spawn"
TARGETS=()

for arg in "$@"; do
  case "$arg" in
    --reset) MODE="reset" ;;
    --status) MODE="status" ;;
    --help|-h)
      sed -n '4,14p' "$0"
      exit 0
      ;;
    *) TARGETS+=("$arg") ;;
  esac
done

if [ "${#TARGETS[@]}" -eq 0 ]; then
  TARGETS=("${DEFAULT_LANES[@]}")
fi

mkdir -p "$LANES_DIR"

if [ "$MODE" = "status" ]; then
  echo "=== Base repo: $ROOT ==="
  git -C "$ROOT" log -1 --oneline
  echo ""
  echo "=== Worktree list ==="
  git -C "$ROOT" worktree list
  echo ""
  for lane in "${TARGETS[@]}"; do
    wt="$LANES_DIR/$lane"
    if [ -d "$wt" ]; then
      echo "--- lane/$lane ($wt) ---"
      git -C "$wt" log -1 --oneline
      git -C "$wt" status -sb
    else
      echo "--- lane/$lane: NOT CREATED ---"
    fi
  done
  exit 0
fi

BASE_REF="$(git -C "$ROOT" rev-parse main)"
echo "Base main HEAD: $BASE_REF"

for lane in "${TARGETS[@]}"; do
  branch="lane/$lane"
  wt="$LANES_DIR/$lane"

  if [ "$MODE" = "reset" ]; then
    if [ -d "$wt" ]; then
      echo "[reset] resetting $wt ($branch) to $BASE_REF"
      git -C "$wt" reset --hard "$BASE_REF"
      git -C "$wt" clean -fd
    else
      echo "[reset] $wt does not exist; creating fresh"
      git -C "$ROOT" worktree add -B "$branch" "$wt" "$BASE_REF"
    fi
  else
    if [ -d "$wt/.git" ] || [ -f "$wt/.git" ]; then
      echo "[ok]    lane '$lane' already exists at $wt (branch $(git -C "$wt" rev-parse --abbrev-ref HEAD))"
    else
      if git -C "$ROOT" show-ref --verify --quiet "refs/heads/$branch"; then
        echo "[spawn] attaching existing branch $branch at $wt"
        git -C "$ROOT" worktree add "$wt" "$branch"
      else
        echo "[spawn] creating worktree $wt on new branch $branch from $BASE_REF"
        git -C "$ROOT" worktree add -b "$branch" "$wt" "$BASE_REF"
      fi
    fi
  fi
done

echo ""
echo "Active lanes:"
git -C "$ROOT" worktree list
echo ""
echo "Each model lane can now build & benchmark independently with:"
echo "  cd $LANES_DIR/<lane>/engine && cargo build --release"
echo "  node $ROOT/bench/bench.mjs --bin $LANES_DIR/<lane>/engine/target/release/everystate --label <lane>-expN --baseline $ROOT/bench/baseline-stock-041.json"
