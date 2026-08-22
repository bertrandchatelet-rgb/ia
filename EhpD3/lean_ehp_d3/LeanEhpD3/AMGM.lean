import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# AM–GM for three positive reals with product 1

Used in `proof_d3_en.md` (Lemma C): if `xyz = 1` and `x,y,z > 0`, then `x+y+z ≥ 3`.
-/

namespace LeanEhpD3.AMGM

/-- Three-term AM–GM with product 1. -/
theorem sum_ge_three_of_mul_one
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x * y * z = 1) :
    (3 : ℝ) ≤ x + y + z := by
  have hw : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by ring
  have h :=
    Real.geom_mean_le_arith_mean3_weighted
      (hw₁ := by positivity) (hw₂ := by positivity) (hw₃ := by positivity)
      (hp₁ := le_of_lt hx) (hp₂ := le_of_lt hy) (hp₃ := le_of_lt hz) hw
  have hgeo : x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * z ^ (1 / 3 : ℝ) = 1 := by
    calc
      x ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * z ^ (1 / 3 : ℝ)
          = (x * y) ^ (1 / 3 : ℝ) * z ^ (1 / 3 : ℝ) := by
            rw [← Real.mul_rpow (le_of_lt hx) (le_of_lt hy)]
        _ = (x * y * z) ^ (1 / 3 : ℝ) := by
            rw [← Real.mul_rpow (mul_nonneg (le_of_lt hx) (le_of_lt hy)) (le_of_lt hz)]
        _ = (1 : ℝ) ^ (1 / 3 : ℝ) := by rw [hprod]
        _ = 1 := by simp
  have h' : (1 : ℝ) ≤ (1 / 3 : ℝ) * x + (1 / 3) * y + (1 / 3) * z := by
    rwa [hgeo] at h
  have : (1 / 3 : ℝ) * x + (1 / 3) * y + (1 / 3) * z = (x + y + z) / 3 := by ring
  rw [this] at h'
  linarith

end LeanEhpD3.AMGM
