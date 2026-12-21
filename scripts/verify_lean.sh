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
#print axioms LeanLab.DirectedSteiner.GreedySpan.buy_minimal
#print axioms LeanLab.DirectedSteiner.GreedySpan.layerBound_le
#print axioms LeanLab.DirectedSteiner.WeightedXor.solve_eq_optimum
#print axioms LeanLab.DirectedSteiner.WeightedXor.xor_optimum_eq_layers
#print axioms LeanLab.DirectedSteiner.closureDP_eq_optimum
#print axioms LeanLab.DirectedSteiner.layeredXor_positive_unbounded_gap
#print axioms LeanLab.DirectedSteiner.cutPacking_le_cost
#print axioms LeanLab.DirectedSteiner.nested_cutPacking_le_chainLowerBound
#print axioms LeanLab.DirectedSteiner.chainLowerBound_le_fracCost
#print axioms LeanLab.DirectedSteiner.polymatroid_le_cost
#print axioms LeanLab.DirectedSteiner.MandatoryPrice.bound_le_cost
#print axioms LeanLab.DirectedSteiner.MandatoryPrice.optimum_eq_floor_iff
#print axioms LeanLab.DirectedSteiner.MandatoryPrice.solve_sound
#print axioms LeanLab.DirectedSteiner.AutomaticRank.bound_le_cost
#print axioms LeanLab.DirectedSteiner.AutomaticRank.solve_sound
#print axioms LeanLab.DirectedSteiner.ValidSlice.optimum_eq
#print axioms LeanLab.DirectedSteiner.ValidSlice.lift_packing
#print axioms LeanLab.DirectedSteiner.ValidSlice.certify
#print axioms LeanLab.DirectedSteiner.ValidSlice.chainLowerBound_eq
#print axioms LeanLab.DirectedSteiner.mandatoryEdges_le_fracCost
#print axioms LeanLab.DirectedSteiner.cutFeasible_of_deletions
#print axioms LeanLab.DirectedSteiner.packing_of_support
#print axioms LeanLab.DirectedSteiner.triangle_le_cost
#print axioms LeanLab.DirectedSteiner.sunflowerCounterexample_optimum
#print axioms LeanLab.DirectedSteiner.sunflowerCounterexample_delete_petal_infeasible
#print axioms LeanLab.DirectedSteiner.factorCore_optimum_eq
#print axioms LeanLab.DirectedSteiner.factorCore_multiTail_card_le
#print axioms LeanLab.DirectedSteiner.dominance_delete_optimum_eq
#print axioms LeanLab.DirectedSteiner.factorCore_cutFeasible_iff
#print axioms LeanLab.DirectedSteiner.factorCore_lift_packing
#print axioms LeanLab.DirectedSteiner.factorCore_project_packing
#print axioms LeanLab.DirectedSteiner.factorCore_chainLowerBound_le
#print axioms LeanLab.DirectedSteiner.CoreCut.chainExample_drop
#print axioms LeanLab.DirectedSteiner.pruneTail_minimal
#print axioms LeanLab.DirectedSteiner.ValidTails.optimum_eq
#print axioms LeanLab.DirectedSteiner.ValidTails.cutFeasible_iff
#print axioms LeanLab.DirectedSteiner.ValidTails.chainLowerBound_eq
#print axioms LeanLab.DirectedSteiner.singleTailSub_hub_digraph
#print axioms LeanLab.DirectedSteiner.singleTail_singleton_target_optimum
#print axioms LeanLab.DirectedSteiner.optimum_eq_iff_schedule
#print axioms LeanLab.DirectedSteiner.optimum_eq_top_iff_schedule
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
NONSTD="$(echo "$AXIOM_OUT" | python3 -c '
import re, sys
txt = sys.stdin.read()
allowed = {"propext", "Classical.choice", "Quot.sound", "Lean.ofReduceBool", "Lean.trustCompiler"}
bad = []
for m in re.finditer(r"depends on axioms:\s*\[([^\]]*)\]", txt, re.S):
    for ax in m.group(1).split(","):
        ax = ax.strip()
        if ax and ax not in allowed:
            bad.append(ax)
if bad:
    print("\n".join(bad))
')"
if [ -n "$NONSTD" ]; then
  echo "ERROR: Non-standard axioms detected:"
  echo "$NONSTD"
  exit 1
fi

echo "OK: LeanLab build and verification checks passed."
