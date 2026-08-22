import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.CoareaHead

/-!
# Jacobian helpers for the `x`-chart (Lemma 2)
-/

namespace LeanEhpD3.CoareaSubst

open Real LeanEhpD3.CoareaHead

theorem rpow_neg_half_inv_sqrt {t : ℝ} (ht : 0 < t) :
    t ^ (-((1 : ℝ) / 2)) = (√t)⁻¹ := by
  rw [Real.rpow_neg (le_of_lt ht), sqrt_eq_rpow]

theorem xDens_eq_quot {ε x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    xDens ε x =
      (4 * |x - ε|) ^ (-((1 : ℝ) / 3)) * (√(x * (1 - x)))⁻¹ := by
  have hprod : 0 < x * (1 - x) := mul_pos hx (by linarith)
  simp only [xDens, rpow_neg_half_inv_sqrt hprod]

theorem xChart_in_unit {φ : ℝ} (h0 : 0 < φ) (hπ : φ < Real.pi) :
    0 < xChart φ ∧ xChart φ < 1 := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hprod := xChart_mul_one_sub φ
  have hsq : 0 < Real.sin φ ^ 2 / 4 := by positivity
  have hmul : 0 < xChart φ * (1 - xChart φ) := by
    rw [hprod]; exact hsq
  have hx0 : 0 < xChart φ := by
    have hx1le : xChart φ ≤ 1 := by
      simp only [xChart]
      nlinarith [Real.neg_one_le_cos φ, Real.cos_le_one φ]
    have h1 : 0 ≤ 1 - xChart φ := by linarith
    nlinarith [hmul, hx1le, h1]
  have hx1 : xChart φ < 1 := by
    have hc : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hne : Real.cos φ ≠ 1 := by
      intro h
      have : Real.sin φ ^ 2 = 0 := by
        have hs2 := Real.sin_sq_add_cos_sq φ
        rw [h] at hs2
        nlinarith
      exact (ne_of_gt hs) (sq_eq_zero_iff.mp this)
    simp only [xChart]
    linarith [lt_of_le_of_ne hc hne]
  exact ⟨hx0, hx1⟩

end LeanEhpD3.CoareaSubst
