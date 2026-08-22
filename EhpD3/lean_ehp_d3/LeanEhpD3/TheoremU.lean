import Mathlib.Tactic.NormNum
import LeanEhpD3.TheoremLambda
import LeanEhpD3.WeightMono

/-!
# Theorem U — uniform bound `ℐ/κ < 19/5`

`proof_d3_en.md` Part VI §3.1.
-/

namespace LeanEhpD3.TheoremU

open LeanEhpD3.TheoremLambda

/-- Uniform bound constant of Theorem U. -/
noncomputable def U : ℝ := 19 / 5

theorem U_eq : U = 3.8 := by
  simp only [U]; norm_num

/-- Paper split: `UA ≤ 2.1536`, `UB ≤ 1.6434`.

**Status warning.** These are the *decimal constants of the write-up*, not
quantities derived in Lean; `UA_add_UB_lt_U` below is therefore an arithmetic
fact about them, not a proof of `ℐ/κ < 19/5`.  The Lean-certified counterpart
of `UA`, defined from the quadratures `W₁, W₂, W₃`, is `TheoremW.UA`
(see `Master.UA_certified`); `UB` has no certified counterpart yet. -/
noncomputable def UA : ℝ := 21536 / 10000
noncomputable def UB : ℝ := 16434 / 10000

theorem UA_add_UB_lt_U : UA + UB < U := by
  simp only [UA, UB, U]
  exact U_sum_lt_nineteen_fifths

theorem theorem_U_bound : UA + UB < 19 / 5 :=
  UA_add_UB_lt_U

end LeanEhpD3.TheoremU
