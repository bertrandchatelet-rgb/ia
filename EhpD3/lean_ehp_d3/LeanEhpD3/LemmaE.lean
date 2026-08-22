import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lemma E

For `s ≥ -1`,
`√(1+s) ≤ 1 + s/2 − s²/8 + s³/16`.

Proof: set `t = √(1+s) ≥ 0`, so `s = t² − 1`. The difference factors as
`(t−1)⁴ (t² + 4t + 5) / 16 ≥ 0`.
-/

namespace LeanEhpD3.LemmaE

open Real

/-- Polynomial identity after the substitution `s = t² − 1`. -/
theorem lemma_E_poly (t : ℝ) :
    1 + (t ^ 2 - 1) / 2 - (t ^ 2 - 1) ^ 2 / 8 + (t ^ 2 - 1) ^ 3 / 16 - t
      = (t - 1) ^ 4 * (t ^ 2 + 4 * t + 5) / 16 := by
  ring

theorem quad_pos (t : ℝ) : 0 < t ^ 2 + 4 * t + 5 := by
  nlinarith [sq_nonneg (t + 2)]

theorem poly_nonneg (t : ℝ) :
    0 ≤ 1 + (t ^ 2 - 1) / 2 - (t ^ 2 - 1) ^ 2 / 8 + (t ^ 2 - 1) ^ 3 / 16 - t := by
  rw [lemma_E_poly]
  have h4 : 0 ≤ (t - 1) ^ 4 := by
    have := sq_nonneg ((t - 1) ^ 2)
    nlinarith
  have hq : 0 ≤ t ^ 2 + 4 * t + 5 := le_of_lt (quad_pos t)
  positivity

/-- Lemma E. -/
theorem lemma_E {s : ℝ} (hs : -1 ≤ s) :
    √(1 + s) ≤ 1 + s / 2 - s ^ 2 / 8 + s ^ 3 / 16 := by
  set t := √(1 + s) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hs1 : 0 ≤ 1 + s := by linarith
  have ht2 : t ^ 2 = 1 + s := by
    rw [ht]
    exact sq_sqrt hs1
  have hs_eq : s = t ^ 2 - 1 := by linarith
  -- `set` already replaced `√(1+s)` by `t` in the goal
  rw [hs_eq]
  linarith [poly_nonneg t]

end LeanEhpD3.LemmaE
