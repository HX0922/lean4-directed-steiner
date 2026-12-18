#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "[1/3] Running lake build..."
lake build

echo "[2/3] Checking LeanLab/Verified/ for sorry, admit, or custom axiom..."
if [ -d LeanLab/Verified ]; then
  BAD=$(grep -rnE '(^|[^[:alnum:]_])(sorry|admit)([^[:alnum:]_]|$)|^[[:space:]]*axiom[[:space:]]' LeanLab/Verified --include='*.lean' || true)
  if [ -n "$BAD" ]; then
    echo "ERROR: Unverified placeholders or custom axioms found in LeanLab/Verified/:"
    echo "$BAD"
    exit 1
  fi
fi

echo "[3/3] Auditing axioms of core LeanLab/Verified theorems..."
TMP_CHECK="$(mktemp --suffix=.lean)"
trap 'rm -f "$TMP_CHECK"' EXIT
cat > "$TMP_CHECK" <<'LEAN'
import LeanLab
#print axioms LeanLab.exists_prime_ge
#print axioms LeanLab.DirectedSteiner.connects_iff_coversCuts
#print axioms LeanLab.DirectedSteiner.optimum_eq_iff_dsh
#print axioms LeanLab.DirectedSteiner.requires_iff
#print axioms LeanLab.DirectedSteiner.Checks.bound
#print axioms LeanLab.DirectedSteiner.sum_bounds
#print axioms LeanLab.DirectedSteiner.SharingExample.best_pair
#print axioms LeanLab.DirectedSteiner.rank_bound
#print axioms LeanLab.DirectedSteiner.rank_family_bound
#print axioms LeanLab.DirectedSteiner.chainLowerBound_le_cost
#print axioms LeanLab.DirectedSteiner.split_potential_le_cost
#print axioms LeanLab.DirectedSteiner.reach_iff_forall_closed
#print axioms LeanLab.DirectedSteiner.hubReduction_optimum_eq
#print axioms LeanLab.DirectedSteiner.splitTailStep_optimum_eq
#print axioms LeanLab.DirectedSteiner.card_reachableClosures_le_pow
#print axioms LeanLab.DirectedSteiner.xor_optimum_eq
#print axioms LeanLab.DirectedSteiner.xor_cutLP_feasible
#print axioms LeanLab.DirectedSteiner.xor_cutLP_lower
#print axioms LeanLab.DirectedSteiner.xor_unbounded_gap
LEAN
AXIOM_OUT="$(lake env lean "$TMP_CHECK" 2>&1)"
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -qE 'sorryAx|does not depend on any axioms'; then
  :
fi
if echo "$AXIOM_OUT" | grep -q 'sorryAx'; then
  echo "ERROR: sorryAx detected in verified theorem axioms!"
  exit 1
fi
NONSTD="$(echo "$AXIOM_OUT" | grep "depends on axioms:" | sed -E 's/.*\[(.*)\]/\1/' | tr ',' '\n' | tr -d ' ' | grep -vE '^(propext|Classical\.choice|Quot\.sound|Lean\.ofReduceBool|Lean\.trustCompiler)?$' || true)"
if [ -n "$NONSTD" ]; then
  echo "ERROR: Non-standard axioms detected:"
  echo "$NONSTD"
  exit 1
fi

echo "OK: LeanLab build and verification checks passed."
