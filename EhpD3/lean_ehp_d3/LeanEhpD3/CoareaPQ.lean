import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaLemmaB
import LeanEhpD3.TheoremC

/-!
# Cardano `P, Q` and Vieta of `xⱼ`
-/

namespace LeanEhpD3.CoareaPQ

open Complex Real
open LeanEhpD3.TheoremC LeanEhpD3.CoareaCardano LeanEhpD3.CoareaLemmaB

/-- Principal square root, `0` at the origin. -/
noncomputable def csqrt (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log z / 2)

theorem csqrt_zero : csqrt 0 = 0 := if_pos rfl

theorem csqrt_sq (z : ℂ) : csqrt z ^ 2 = z := by
  by_cases h : z = 0
  · simp [csqrt, h]
  · simp only [csqrt, h, ↓reduceIte]
    have hexp : Complex.exp (Complex.log z / 2) ^ 2 =
        Complex.exp (2 * (Complex.log z / 2)) := by
      rw [← Complex.exp_nsmul]
      simp [nsmul_eq_mul]
    rw [hexp]
    have : (2 : ℂ) * (Complex.log z / 2) = Complex.log z := by field_simp
    rw [this, Complex.exp_log h]

/-- `Δ = √(1 − 4γ³)`. -/
noncomputable def discRoot (γ : ℂ) : ℂ :=
  csqrt (1 - 4 * γ ^ 3)

/-- Principal Cardano summand `P`. -/
noncomputable def Pof (γ : ℂ) : ℂ :=
  cbrt ((1 + discRoot γ) / 2)

/-- Matching `Q = γ / P` (so `PQ = γ` off `P = 0`). -/
noncomputable def Qof (γ : ℂ) : ℂ :=
  γ / Pof γ

theorem omega_arg :
    (2 * (Real.pi : ℂ)) * I / 3 = ↑((2 : ℝ) * Real.pi / 3) * I := by
  simp [div_eq_mul_inv]
  ring

theorem omega_eq_cis :
    omega = ↑(Real.cos ((2 : ℝ) * Real.pi / 3)) +
      ↑(Real.sin ((2 : ℝ) * Real.pi / 3)) * I := by
  simp only [omega]
  rw [omega_arg, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem cos_two_pi_div_three : Real.cos ((2 : ℝ) * Real.pi / 3) = -1 / 2 := by
  have : (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

theorem omega_re : omega.re = -1 / 2 := by
  simp only [omega]
  have hre : ((2 * (Real.pi : ℂ)) * I / 3).re = 0 := by
    simp [div_eq_mul_inv, Complex.mul_re, Complex.I_re, Complex.I_im]
  have him : ((2 * (Real.pi : ℂ)) * I / 3).im = (2 : ℝ) * Real.pi / 3 := by
    simp [div_eq_mul_inv, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.exp_re, hre, him, Real.exp_zero, one_mul, cos_two_pi_div_three]

theorem omega_ne_one : omega ≠ 1 := by
  intro h
  have : omega.re = (1 : ℂ).re := by rw [h]
  rw [omega_re, Complex.one_re] at this
  norm_num at this

theorem omega_sum : 1 + omega + omega ^ 2 = 0 := by
  have hfac : omega ^ 3 - 1 = (omega - 1) * (1 + omega + omega ^ 2) := by ring
  have h0 : omega ^ 3 - 1 = 0 := by rw [omega_pow_three]; ring
  have hne : omega - 1 ≠ 0 := sub_ne_zero.mpr omega_ne_one
  have hmul : (omega - 1) * (1 + omega + omega ^ 2) = 0 := by
    rw [← hfac, h0]
  exact (mul_eq_zero.mp hmul).resolve_left hne

theorem omega_sq_eq : omega ^ 2 = -1 - omega := by
  linear_combination omega_sum

theorem omega_pow_four : omega ^ 4 = omega := by
  rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, omega_pow_three, one_mul, pow_one]

theorem omega_pow_add_three (n : ℕ) : omega ^ (n + 3) = omega ^ n := by
  rw [pow_add, omega_pow_three, mul_one]

theorem omega_pow_five : omega ^ 5 = omega ^ 2 := by
  simpa using omega_pow_add_three 2

theorem omega_pow_six : omega ^ 6 = 1 := by
  simpa [omega_pow_three] using omega_pow_add_three 3

theorem sum_xj (P Q : ℂ) :
    xj P Q 0 + xj P Q 1 + xj P Q 2 = 0 := by
  simp only [xj, pow_zero, pow_one, one_mul]
  have h20 : omega ^ (2 * 0) = 1 := by simp
  have h21 : omega ^ (2 * 1) = omega ^ 2 := by simp
  have h22 : omega ^ (2 * 2) = omega := by
    simp only [show (2 * 2 : ℕ) = 4 by norm_num, omega_pow_four]
  rw [h20, h21, h22, one_mul]
  have : (P + Q) + (omega * P + omega ^ 2 * Q) + (omega ^ 2 * P + omega * Q) =
      (1 + omega + omega ^ 2) * P + (1 + omega + omega ^ 2) * Q := by
    ring
  rw [this, omega_sum]
  ring

theorem prod_xj (P Q : ℂ) :
    xj P Q 0 * xj P Q 1 * xj P Q 2 = P ^ 3 + Q ^ 3 := by
  simp only [xj, pow_zero, pow_one, one_mul]
  have h20 : omega ^ (2 * 0) = 1 := by simp
  have h21 : omega ^ (2 * 1) = omega ^ 2 := by simp
  have h22 : omega ^ (2 * 2) = omega := by
    simp only [show (2 * 2 : ℕ) = 4 by norm_num, omega_pow_four]
  rw [h20, h21, h22, one_mul]
  ring_nf
  simp only [omega_pow_three, omega_pow_four, omega_pow_five, omega_pow_six]
  have hform :
      P * Q ^ 2 * omega ^ 2 + P * Q ^ 2 * 1 + P * Q ^ 2 * omega +
            P ^ 2 * Q * omega ^ 2 + P ^ 2 * Q * 1 + P ^ 2 * Q * omega +
          P ^ 3 * 1 + Q ^ 3 * 1 =
        P * Q ^ 2 * (1 + omega + omega ^ 2) +
            P ^ 2 * Q * (1 + omega + omega ^ 2) + P ^ 3 + Q ^ 3 := by
    ring
  rw [hform, omega_sum]
  ring

/-- `∑ xⱼ² = 6 P Q`. Combined with `∑ xⱼ = 0` this yields `e₂ = −3 P Q`. -/
theorem sum_xj_sq (P Q : ℂ) :
    xj P Q 0 ^ 2 + xj P Q 1 ^ 2 + xj P Q 2 ^ 2 = 6 * P * Q := by
  simp only [xj, pow_zero, pow_one, one_mul]
  have h20 : omega ^ (2 * 0) = 1 := by simp
  have h21 : omega ^ (2 * 1) = omega ^ 2 := by simp
  have h22 : omega ^ (2 * 2) = omega := by
    simp only [show (2 * 2 : ℕ) = 4 by norm_num, omega_pow_four]
  rw [h20, h21, h22, one_mul]
  have hexp :
      (P + Q) ^ 2 + (omega * P + omega ^ 2 * Q) ^ 2 +
          (omega ^ 2 * P + omega * Q) ^ 2 =
        P ^ 2 * (1 + omega ^ 2 + omega ^ 4) +
          Q ^ 2 * (1 + omega ^ 4 + omega ^ 2) +
          2 * P * Q * (1 + omega ^ 3 + omega ^ 3) := by
    ring
  rw [hexp, omega_pow_four, omega_pow_three]
  have hω : 1 + omega + omega ^ 2 = 0 := omega_sum
  have hP : 1 + omega ^ 2 + omega = 0 := by linear_combination hω
  have hQ : 1 + omega + omega ^ 2 = 0 := hω
  rw [hP, hQ]
  ring

theorem e2_xj (P Q : ℂ) :
    xj P Q 0 * xj P Q 1 + xj P Q 0 * xj P Q 2 + xj P Q 1 * xj P Q 2 =
      -3 * P * Q := by
  have hsum := sum_xj P Q
  have hsq := sum_xj_sq P Q
  have hexp : (xj P Q 0 + xj P Q 1 + xj P Q 2) ^ 2 =
      xj P Q 0 ^ 2 + xj P Q 1 ^ 2 + xj P Q 2 ^ 2 +
        2 * (xj P Q 0 * xj P Q 1 + xj P Q 0 * xj P Q 2 +
          xj P Q 1 * xj P Q 2) := by ring
  rw [hsum, hsq] at hexp
  have h0 : (0 : ℂ) ^ 2 = 0 := by ring
  rw [h0] at hexp
  have : 6 * P * Q +
      2 * (xj P Q 0 * xj P Q 1 + xj P Q 0 * xj P Q 2 +
        xj P Q 1 * xj P Q 2) = 0 := hexp.symm
  linear_combination this / 2

theorem Pof_mul_Qof (γ : ℂ) (hP : Pof γ ≠ 0) : Pof γ * Qof γ = γ := by
  simp only [Qof]
  field_simp [hP]

theorem discRoot_sq (γ : ℂ) : discRoot γ ^ 2 = 1 - 4 * γ ^ 3 :=
  csqrt_sq _

theorem Pof_pow_three (γ : ℂ) (h : (1 + discRoot γ) / 2 ≠ 0) :
    Pof γ ^ 3 = (1 + discRoot γ) / 2 := by
  simp only [Pof]
  exact cbrt_pow_three h

theorem Qof_pow_three (γ : ℂ) (_hP : Pof γ ≠ 0)
    (h : (1 + discRoot γ) / 2 ≠ 0) :
    Qof γ ^ 3 = (1 - discRoot γ) / 2 := by
  have hP3 := Pof_pow_three γ h
  have hΔ := discRoot_sq γ
  have : Qof γ ^ 3 = γ ^ 3 / Pof γ ^ 3 := by
    simp only [Qof, div_pow]
  rw [this, hP3]
  have hΔ' : 1 - discRoot γ ^ 2 = 4 * γ ^ 3 := by
    rw [hΔ]; ring
  have hne : 1 + discRoot γ ≠ 0 := by
    intro hz
    exact h (by rw [hz]; norm_num)
  field_simp [hne]
  have hdiff : (1 - discRoot γ) * (1 + discRoot γ) = 1 - discRoot γ ^ 2 := by
    ring
  rw [hdiff, hΔ']
  ring

theorem Pof_add_Qof_cubes (γ : ℂ) (hP : Pof γ ≠ 0)
    (h : (1 + discRoot γ) / 2 ≠ 0) :
    Pof γ ^ 3 + Qof γ ^ 3 = 1 := by
  rw [Pof_pow_three γ h, Qof_pow_three γ hP h]
  ring

/-- The three Cardano roots are the roots of `X³ − 3γ X − 1`. -/
theorem xj_is_root (γ : ℂ) (j : ℕ) (hP : Pof γ ≠ 0)
    (h : (1 + discRoot γ) / 2 ≠ 0) :
    xj (Pof γ) (Qof γ) j ^ 3 - 3 * γ * xj (Pof γ) (Qof γ) j - 1 = 0 :=
  xj_cubic j (Pof_add_Qof_cubes γ hP h) (Pof_mul_Qof γ hP)

/-- Principal square root has nonnegative real part. -/
theorem csqrt_re_nonneg (z : ℂ) : 0 ≤ (csqrt z).re := by
  by_cases h : z = 0
  · simp [csqrt, h]
  · simp only [csqrt, h, ↓reduceIte]
    have him : (Complex.log z / 2).im = z.arg / 2 := by
      have hlog : (Complex.log z).im = z.arg := Complex.log_im z
      simp [div_eq_mul_inv, Complex.mul_im, hlog]
    have harg : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
    have hle : |z.arg / 2| ≤ Real.pi / 2 := by
      have habs2 : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
      rw [abs_div, habs2]
      linarith [harg, Real.pi_pos]
    have hcos : 0 ≤ Real.cos (z.arg / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨neg_le_of_abs_le hle, le_of_abs_le hle⟩
    rw [Complex.exp_re, him]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) hcos

theorem discRoot_re_nonneg (γ : ℂ) : 0 ≤ (discRoot γ).re :=
  csqrt_re_nonneg _

/-- `(1+Δ)/2 ≠ 0` because `Re(1+Δ) ≥ 1`. -/
theorem one_add_disc_ne_zero (γ : ℂ) : (1 + discRoot γ) / 2 ≠ 0 := by
  intro h
  have : 1 + discRoot γ = 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [h2] at h
    exact h
  have hre : (1 + discRoot γ).re = 0 := by rw [this]; simp
  have : 1 + (discRoot γ).re = 0 := by
    simpa [Complex.add_re, Complex.one_re] using hre
  linarith [discRoot_re_nonneg γ]

theorem Pof_ne_zero (γ : ℂ) : Pof γ ≠ 0 :=
  cbrt_ne_zero

theorem Pof_add_Qof_cubes_all (γ : ℂ) :
    Pof γ ^ 3 + Qof γ ^ 3 = 1 :=
  Pof_add_Qof_cubes γ (Pof_ne_zero γ) (one_add_disc_ne_zero γ)

theorem xj_is_root_all (γ : ℂ) (j : ℕ) :
    xj (Pof γ) (Qof γ) j ^ 3 - 3 * γ * xj (Pof γ) (Qof γ) j - 1 = 0 :=
  xj_is_root γ j (Pof_ne_zero γ) (one_add_disc_ne_zero γ)

end LeanEhpD3.CoareaPQ
