import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Lemma B — moduli `x = (27 PiC)^{1/3} / u`
-/

namespace LeanEhpD3.CoareaLemmaB

open Complex Polynomial
open LeanEhpD3.Coarea LeanEhpD3.CoareaLemmaA
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ

/-- Principal cube root on `ℂ \ {0}`. -/
noncomputable def cbrt (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z / 3)

theorem cbrt_pow_three {z : ℂ} (hz : z ≠ 0) : cbrt z ^ 3 = z := by
  simp only [cbrt]
  have h : Complex.exp (Complex.log z / 3) ^ 3 =
      Complex.exp (3 * (Complex.log z / 3)) := by
    rw [← Complex.exp_nsmul]
    simp [nsmul_eq_mul]
  rw [h]
  have : (3 : ℂ) * (Complex.log z / 3) = Complex.log z := by field_simp
  rw [this, Complex.exp_log hz]

theorem cbrt_ne_zero {z : ℂ} : cbrt z ≠ 0 :=
  Complex.exp_ne_zero _

theorem abs_cbrt_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    Complex.abs (cbrt z) = Complex.abs z ^ ((1 : ℝ) / 3) := by
  simp only [cbrt, Complex.abs_exp]
  have hre : (Complex.log z / 3).re = Real.log (Complex.abs z) / 3 := by
    have : (Complex.log z / 3).re = (Complex.log z).re / 3 := by
      rw [div_eq_mul_inv, Complex.mul_re]
      simp [Complex.inv_re, Complex.inv_im]
      ring
    rw [this, Complex.log_re]
  rw [hre]
  have hpos : 0 < Complex.abs z := Complex.abs.pos_iff.mpr hz
  have hid : Real.log (Complex.abs z) / 3 =
      Real.log (Complex.abs z) * ((1 : ℝ) / 3) := by ring
  rw [hid, Real.rpow_def_of_pos hpos]

/-- Normalized Cardano root `x = (27 PiC)^{1/3} / u`. -/
noncomputable def xOf (p : RealNorm) (φ : ℝ) (z : ℂ) : ℂ :=
  cbrt (27 * PiC p φ) / uOf p z

theorem twentyseven_rpow : (27 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
  have h : (27 : ℝ) = 3 ^ 3 := by norm_num
  rw [h, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

theorem abs_xOf {p : RealNorm} {φ : ℝ} {z : ℂ}
    (hPi : PiC p φ ≠ 0) (_hu : uOf p z ≠ 0) :
    Complex.abs (xOf p φ z) =
      3 * PiAbs p φ ^ ((1 : ℝ) / 3) / Complex.abs (uOf p z) := by
  simp only [xOf, map_div₀]
  have h27 : (27 : ℂ) ≠ 0 := by norm_num
  have harg : 27 * PiC p φ ≠ 0 := mul_ne_zero h27 hPi
  rw [abs_cbrt_of_ne_zero harg, map_mul]
  have h27a : Complex.abs (27 : ℂ) = 27 := by norm_num
  rw [h27a, abs_PiC p φ, Real.mul_rpow (by norm_num) (PiAbs_nonneg p φ),
    twentyseven_rpow]

theorem uOf_ne_zero_of_PiC {p : RealNorm} {φ : ℝ} {z : ℂ}
    (hz : z ∈ (cardanoPoly p - C (lam φ)).roots) (hPi : PiC p φ ≠ 0) :
    uOf p z ≠ 0 := by
  intro hu
  have hid := u_cubic_eq_PiC hz
  rw [hu] at hid
  simp at hid
  exact hPi (by linear_combination hid)

end LeanEhpD3.CoareaLemmaB
