import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Pi.Bounds
import LeanEhpD3.BetaBound
import LeanEhpD3.BetaBoundUpper

/-!
# Gamma representation of `B(1/2,2/3)` and `B(5/6,2/3)`

Mathlib identifies the Beta integral with `Γ(a)Γ(b)/Γ(a+b)` for `Re a, Re b > 0`.
This file specialises that identity to the two kernels used by Theorem Δ′
(`proof_d3_en.md` Part VII §3) and records the ratio `B(5/6,2/3) = (2/3) B(1/2,2/3)`.
-/

namespace LeanEhpD3.GammaBeta

open Real Complex MeasureTheory Set intervalIntegral
open LeanEhpD3.BetaBound

/-! ## Casts `ℝ → ℂ` for the Beta parameters -/

theorem ofReal_half : ((1 : ℝ) / 2 : ℂ) = ↑((1 : ℝ) / 2) := by
  simp [ofReal_div]

theorem ofReal_two_thirds : ((2 : ℝ) / 3 : ℂ) = ↑((2 : ℝ) / 3) := by
  simp [ofReal_div]

theorem ofReal_five_sixths : ((5 : ℝ) / 6 : ℂ) = ↑((5 : ℝ) / 6) := by
  simp [ofReal_div]

theorem ofReal_seven_sixths : ((7 : ℝ) / 6 : ℂ) = ↑((7 : ℝ) / 6) := by
  simp [ofReal_div]

theorem ofReal_three_halves : ((3 : ℝ) / 2 : ℂ) = ↑((3 : ℝ) / 2) := by
  simp [ofReal_div]

/-! ## Real integrand of a Beta kernel -/

/-- `x^{a-1} (1-x)^{b-1}` as a real function. -/
noncomputable def betaKernel (a b x : ℝ) : ℝ :=
  x ^ (a - 1) * (1 - x) ^ (b - 1)

theorem ofReal_betaKernel {a b x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x : ℂ) ^ ((a : ℂ) - 1) * ((1 : ℂ) - x) ^ ((b : ℂ) - 1) =
      ↑(betaKernel a b x) := by
  have ha : (a : ℂ) - 1 = ↑(a - 1) := by simp
  have hb : (b : ℂ) - 1 = ↑(b - 1) := by simp
  have hx : (1 : ℂ) - x = ↑(1 - x) := by simp
  have h1 : (x : ℂ) ^ ((a : ℂ) - 1) = ↑(x ^ (a - 1)) := by
    rw [ha, ← Complex.ofReal_cpow hx0]
  have h2 : ((1 : ℂ) - x) ^ ((b : ℂ) - 1) = ↑((1 - x) ^ (b - 1)) := by
    rw [hx, hb, ← Complex.ofReal_cpow (sub_nonneg.mpr hx1)]
  simp only [betaKernel, h1, h2, ofReal_mul]

theorem betaKernel_half_two_thirds {x : ℝ} :
    betaKernel ((1 : ℝ) / 2) ((2 : ℝ) / 3) x = betaFun x := by
  simp only [betaKernel, betaFun]
  have h1 : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by ring
  have h2 : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by ring
  rw [h1, h2]

/-- `x ↦ x^{-1/6}(1-x)^{-1/3}`, same exponent spelling as `betaFun`. -/
noncomputable def betaFun56 (x : ℝ) : ℝ :=
  x ^ (-(1 : ℝ) / 6) * (1 - x) ^ (-(1 : ℝ) / 3)

theorem betaKernel_five_sixths {x : ℝ} :
    betaKernel ((5 : ℝ) / 6) ((2 : ℝ) / 3) x = betaFun56 x := by
  simp only [betaKernel, betaFun56]
  have h1 : (5 : ℝ) / 6 - 1 = -(1 : ℝ) / 6 := by ring
  have h2 : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by ring
  rw [h1, h2]

/-! ## Convergence of `B(5/6,2/3)` -/

theorem intble56_left : IntervalIntegrable betaFun56 volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 6)).mul_continuousOn
    LeanEhpD3.BetaBound.cont_one_sub_neg_third

/-- Reflection of `betaFun56`. -/
noncomputable def betaFun56Refl (y : ℝ) : ℝ :=
  y ^ (-(1 : ℝ) / 3) * (1 - y) ^ (-(1 : ℝ) / 6)

theorem reflect_betaFun56 : (fun x : ℝ => betaFun56Refl (1 - x)) = betaFun56 := by
  funext x
  simp only [betaFun56, betaFun56Refl]
  rw [show (1 : ℝ) - (1 - x) = x by ring]
  ring

theorem cont_one_sub_neg_sixth :
    ContinuousOn (fun y : ℝ => (1 - y) ^ (-(1 : ℝ) / 6)) (uIcc (0 : ℝ) (1 / 2)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (by have : x ≤ (1 : ℝ) / 2 := hx.2; intro h; linarith [sub_eq_zero.mp h])

theorem intble56_refl : IntervalIntegrable betaFun56Refl volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3)).mul_continuousOn cont_one_sub_neg_sixth

theorem intble56_right : IntervalIntegrable betaFun56 volume (1 / 2) 1 := by
  have h : IntervalIntegrable (fun x : ℝ => betaFun56Refl (1 - x))
      volume (1 - 0) (1 - 1 / 2) :=
    intble56_refl.comp_sub_left 1
  rw [reflect_betaFun56] at h
  have h' : IntervalIntegrable betaFun56 volume 1 (1 / 2) := by
    have e0 : (1 : ℝ) - 0 = 1 := by norm_num
    have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [e0, e1] at h
  exact h'.symm

theorem intble56 : IntervalIntegrable betaFun56 volume 0 1 :=
  intble56_left.trans intble56_right

/-- `B(5/6, 2/3) = ∫₀¹ x^{-1/6}(1-x)^{-1/3} dx`. -/
noncomputable def B56 : ℝ := ∫ x in (0 : ℝ)..1, betaFun56 x

/-! ## Identification with `Complex.betaIntegral` -/

theorem betaIntegral_eq_ofReal (a b : ℝ) :
    Complex.betaIntegral (a : ℂ) (b : ℂ) = ↑(∫ x in (0 : ℝ)..1, betaKernel a b x) := by
  have hcongr :
      ∀ x ∈ uIcc (0 : ℝ) 1,
        (x : ℂ) ^ ((a : ℂ) - 1) * ((1 : ℂ) - x) ^ ((b : ℂ) - 1) =
          ↑(betaKernel a b x) := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact ofReal_betaKernel hx.1 hx.2
  simp only [Complex.betaIntegral]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal]

theorem intble_kernel_half :
    IntervalIntegrable (betaKernel ((1 : ℝ) / 2) ((2 : ℝ) / 3)) volume 0 1 := by
  convert LeanEhpD3.BetaBound.intble
  funext x
  exact betaKernel_half_two_thirds

theorem intble_kernel_56 :
    IntervalIntegrable (betaKernel ((5 : ℝ) / 6) ((2 : ℝ) / 3)) volume 0 1 := by
  convert intble56
  funext x
  exact betaKernel_five_sixths

theorem betaIntegral_half :
    Complex.betaIntegral ↑((1 : ℝ) / 2) ↑((2 : ℝ) / 3) = ↑Beta := by
  have h := betaIntegral_eq_ofReal ((1 : ℝ) / 2) ((2 : ℝ) / 3)
  convert h
  simp only [Beta]
  congr 1
  funext x
  exact betaKernel_half_two_thirds.symm

theorem betaIntegral_five_sixths :
    Complex.betaIntegral ↑((5 : ℝ) / 6) ↑((2 : ℝ) / 3) = ↑B56 := by
  have h := betaIntegral_eq_ofReal ((5 : ℝ) / 6) ((2 : ℝ) / 3)
  convert h
  simp only [B56]
  congr 1
  funext x
  exact betaKernel_five_sixths.symm

/-! ## Gamma formulae -/

theorem re_pos_half : 0 < Complex.re ↑((1 : ℝ) / 2) := by
  simp

theorem re_pos_two_thirds : 0 < Complex.re ↑((2 : ℝ) / 3) := by
  simp

theorem re_pos_five_sixths : 0 < Complex.re ↑((5 : ℝ) / 6) := by
  simp

theorem Gamma_ofReal_half :
    Complex.Gamma ↑((1 : ℝ) / 2) = ↑(Real.Gamma ((1 : ℝ) / 2)) :=
  Complex.Gamma_ofReal _

theorem Gamma_ofReal_two_thirds :
    Complex.Gamma ↑((2 : ℝ) / 3) = ↑(Real.Gamma ((2 : ℝ) / 3)) :=
  Complex.Gamma_ofReal _

theorem Gamma_ofReal_five_sixths :
    Complex.Gamma ↑((5 : ℝ) / 6) = ↑(Real.Gamma ((5 : ℝ) / 6)) :=
  Complex.Gamma_ofReal _

theorem Gamma_ofReal_seven_sixths :
    Complex.Gamma ↑((7 : ℝ) / 6) = ↑(Real.Gamma ((7 : ℝ) / 6)) :=
  Complex.Gamma_ofReal _

theorem Gamma_ofReal_three_halves :
    Complex.Gamma ↑((3 : ℝ) / 2) = ↑(Real.Gamma ((3 : ℝ) / 2)) :=
  Complex.Gamma_ofReal _

theorem add_half_two_thirds :
    (↑((1 : ℝ) / 2) : ℂ) + ↑((2 : ℝ) / 3) = ↑((7 : ℝ) / 6) := by
  rw [← ofReal_add]
  congr 1
  ring

theorem add_five_sixths_two_thirds :
    (↑((5 : ℝ) / 6) : ℂ) + ↑((2 : ℝ) / 3) = ↑((3 : ℝ) / 2) := by
  rw [← ofReal_add]
  congr 1
  ring

theorem Beta_eq_Gamma :
    Beta = Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3)
      / Real.Gamma ((7 : ℝ) / 6) := by
  have hγ := Complex.Gamma_mul_Gamma_eq_betaIntegral re_pos_half re_pos_two_thirds
  rw [add_half_two_thirds, betaIntegral_half, Gamma_ofReal_half,
    Gamma_ofReal_two_thirds, Gamma_ofReal_seven_sixths] at hγ
  have hden : Real.Gamma ((7 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have : Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) =
      Real.Gamma ((7 : ℝ) / 6) * Beta := by
    apply Complex.ofReal_injective
    simpa [ofReal_mul] using hγ
  field_simp [hden]
  linarith

theorem B56_eq_Gamma :
    B56 = Real.Gamma ((5 : ℝ) / 6) * Real.Gamma ((2 : ℝ) / 3)
      / Real.Gamma ((3 : ℝ) / 2) := by
  have hγ := Complex.Gamma_mul_Gamma_eq_betaIntegral re_pos_five_sixths re_pos_two_thirds
  rw [add_five_sixths_two_thirds, betaIntegral_five_sixths, Gamma_ofReal_five_sixths,
    Gamma_ofReal_two_thirds, Gamma_ofReal_three_halves] at hγ
  have hden : Real.Gamma ((3 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have : Real.Gamma ((5 : ℝ) / 6) * Real.Gamma ((2 : ℝ) / 3) =
      Real.Gamma ((3 : ℝ) / 2) * B56 := by
    apply Complex.ofReal_injective
    simpa [ofReal_mul] using hγ
  field_simp [hden]
  linarith

theorem Gamma_seven_sixths :
    Real.Gamma ((7 : ℝ) / 6) = ((1 : ℝ) / 6) * Real.Gamma ((1 : ℝ) / 6) := by
  have h := Real.Gamma_add_one (s := (1 : ℝ) / 6) (by norm_num)
  have : (1 : ℝ) / 6 + 1 = (7 : ℝ) / 6 := by ring
  rwa [this] at h

theorem Gamma_three_halves :
    Real.Gamma ((3 : ℝ) / 2) = ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2) := by
  have h := Real.Gamma_add_one (s := (1 : ℝ) / 2) (by norm_num)
  have : (1 : ℝ) / 2 + 1 = (3 : ℝ) / 2 := by ring
  rwa [this] at h

theorem Gamma_one_sixth_mul_five_sixths :
    Real.Gamma ((1 : ℝ) / 6) * Real.Gamma ((5 : ℝ) / 6) = 2 * π := by
  have h := Real.Gamma_mul_Gamma_one_sub ((1 : ℝ) / 6)
  have h1 : (1 : ℝ) - 1 / 6 = (5 : ℝ) / 6 := by ring
  have hsin : Real.sin (π * ((1 : ℝ) / 6)) = 1 / 2 := by
    have : π * ((1 : ℝ) / 6) = π / 6 := by ring
    rw [this, Real.sin_pi_div_six]
  rw [h1, hsin] at h
  have : π / ((1 : ℝ) / 2) = 2 * π := by ring
  rwa [this] at h

/-- Paper identity: `B(5/6,2/3) / B(1/2,2/3) = 2/3`. -/
theorem B56_eq_two_thirds_Beta : B56 = ((2 : ℝ) / 3) * Beta := by
  have hB := Beta_eq_Gamma
  have h56 := B56_eq_Gamma
  have h76 := Gamma_seven_sixths
  have h32 := Gamma_three_halves
  have href := Gamma_one_sixth_mul_five_sixths
  have hG12n : Real.Gamma ((1 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG76n : Real.Gamma ((7 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG32n : Real.Gamma ((3 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG23n : Real.Gamma ((2 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hBne : Beta ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) Beta_ge)
  have hπ : Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2) = π := by
    rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt (le_of_lt pi_pos)]
  -- Expand both sides as Gamma products and cancel.
  rw [h56, hB, h76, h32]
  have hneπ : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
  field_simp [hG12n, hG23n, hBne, hneπ]
  have href' : Real.Gamma ((5 : ℝ) / 6) * Real.Gamma ((1 : ℝ) / 6) = 2 * π := by
    rw [mul_comm]; exact href
  -- `Γ(5/6) Γ(2/3) · 2 · 3 Γ(1/6) = 2 · Γ(1/2) Γ(2/3) · 6 · Γ(1/2)`
  calc
    Real.Gamma ((5 : ℝ) / 6) * Real.Gamma ((2 : ℝ) / 3) * 2 *
        (3 * Real.Gamma ((1 : ℝ) / 6))
        = Real.Gamma ((2 : ℝ) / 3) * 6 *
            (Real.Gamma ((5 : ℝ) / 6) * Real.Gamma ((1 : ℝ) / 6)) := by ring
    _ = Real.Gamma ((2 : ℝ) / 3) * 6 * (2 * π) := by rw [href']
    _ = 2 * (Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) * 6) *
          Real.Gamma ((1 : ℝ) / 2) := by
        have hL : Real.Gamma ((2 : ℝ) / 3) * 6 * (2 * π) =
            12 * Real.Gamma ((2 : ℝ) / 3) * π := by ring
        have hR :
            2 * (Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) * 6) *
              Real.Gamma ((1 : ℝ) / 2) =
            12 * Real.Gamma ((2 : ℝ) / 3) *
              (Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2)) := by ring
        rw [hL, hR, hπ]

/-! ## `B(1/2, 1/6)` and the identity `m₀ = 3π / B(1/2,2/3)` -/

theorem ofReal_one_sixth : ((1 : ℝ) / 6 : ℂ) = ↑((1 : ℝ) / 6) := by
  simp [ofReal_div]

/-- `x ↦ x^{-1/2}(1-x)^{-5/6}`. -/
noncomputable def betaFun16 (x : ℝ) : ℝ :=
  x ^ (-(1 : ℝ) / 2) * (1 - x) ^ (-(5 : ℝ) / 6)

theorem betaKernel_half_one_sixth {x : ℝ} :
    betaKernel ((1 : ℝ) / 2) ((1 : ℝ) / 6) x = betaFun16 x := by
  simp only [betaKernel, betaFun16]
  have h1 : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by ring
  have h2 : (1 : ℝ) / 6 - 1 = -(5 : ℝ) / 6 := by ring
  rw [h1, h2]

theorem cont_one_sub_neg_five_sixths :
    ContinuousOn (fun x : ℝ => (1 - x) ^ (-(5 : ℝ) / 6)) (uIcc (0 : ℝ) (1 / 2)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  exact Or.inl (by have : x ≤ (1 : ℝ) / 2 := hx.2; intro h; linarith [sub_eq_zero.mp h])

theorem intble16_left : IntervalIntegrable betaFun16 volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).mul_continuousOn cont_one_sub_neg_five_sixths

noncomputable def betaFun16Refl (y : ℝ) : ℝ :=
  y ^ (-(5 : ℝ) / 6) * (1 - y) ^ (-(1 : ℝ) / 2)

theorem reflect_betaFun16 : (fun x : ℝ => betaFun16Refl (1 - x)) = betaFun16 := by
  funext x
  simp only [betaFun16, betaFun16Refl]
  rw [show (1 : ℝ) - (1 - x) = x by ring]
  ring

theorem intble16_refl : IntervalIntegrable betaFun16Refl volume 0 (1 / 2) :=
  (intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1 : ℝ) < -(5 : ℝ) / 6)).mul_continuousOn cont_one_sub_neg_half

theorem intble16_right : IntervalIntegrable betaFun16 volume (1 / 2) 1 := by
  have h : IntervalIntegrable (fun x : ℝ => betaFun16Refl (1 - x))
      volume (1 - 0) (1 - 1 / 2) :=
    intble16_refl.comp_sub_left 1
  rw [reflect_betaFun16] at h
  have h' : IntervalIntegrable betaFun16 volume 1 (1 / 2) := by
    have e0 : (1 : ℝ) - 0 = 1 := by norm_num
    have e1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [e0, e1] at h
  exact h'.symm

theorem intble16 : IntervalIntegrable betaFun16 volume 0 1 :=
  intble16_left.trans intble16_right

/-- `B(1/2, 1/6) = ∫₀¹ x^{-1/2}(1-x)^{-5/6} dx`. -/
noncomputable def B16 : ℝ := ∫ x in (0 : ℝ)..1, betaFun16 x

theorem intble_kernel_16 :
    IntervalIntegrable (betaKernel ((1 : ℝ) / 2) ((1 : ℝ) / 6)) volume 0 1 := by
  convert intble16
  funext x
  exact betaKernel_half_one_sixth

theorem betaIntegral_half_one_sixth :
    Complex.betaIntegral ↑((1 : ℝ) / 2) ↑((1 : ℝ) / 6) = ↑B16 := by
  have h := betaIntegral_eq_ofReal ((1 : ℝ) / 2) ((1 : ℝ) / 6)
  convert h
  simp only [B16]
  congr 1
  funext x
  exact betaKernel_half_one_sixth.symm

theorem re_pos_one_sixth : 0 < Complex.re ↑((1 : ℝ) / 6) := by
  simp

theorem Gamma_ofReal_one_sixth :
    Complex.Gamma ↑((1 : ℝ) / 6) = ↑(Real.Gamma ((1 : ℝ) / 6)) :=
  Complex.Gamma_ofReal _

theorem add_half_one_sixth :
    (↑((1 : ℝ) / 2) : ℂ) + ↑((1 : ℝ) / 6) = ↑((2 : ℝ) / 3) := by
  rw [← ofReal_add]
  congr 1
  ring

theorem B16_eq_Gamma :
    B16 = Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 6)
      / Real.Gamma ((2 : ℝ) / 3) := by
  have hγ := Complex.Gamma_mul_Gamma_eq_betaIntegral re_pos_half re_pos_one_sixth
  rw [add_half_one_sixth, betaIntegral_half_one_sixth, Gamma_ofReal_half,
    Gamma_ofReal_one_sixth, Gamma_ofReal_two_thirds] at hγ
  have hden : Real.Gamma ((2 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have : Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 6) =
      Real.Gamma ((2 : ℝ) / 3) * B16 := by
    apply Complex.ofReal_injective
    simpa [ofReal_mul] using hγ
  field_simp [hden]
  linarith

/-- Paper identity: `½ B(1/2,1/6) = 3π / B(1/2,2/3)`. -/
theorem half_B16_eq_three_pi_div_Beta :
    ((1 : ℝ) / 2) * B16 = (3 : ℝ) * π / Beta := by
  have hB := Beta_eq_Gamma
  have h16 := B16_eq_Gamma
  have h76 := Gamma_seven_sixths
  have hG12n : Real.Gamma ((1 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG23n : Real.Gamma ((2 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG16n : Real.Gamma ((1 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hBne : Beta ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) Beta_ge)
  have hπ : Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2) = π := by
    rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt (le_of_lt pi_pos)]
  have hneπ : (π : ℝ) ≠ 0 := ne_of_gt pi_pos
  rw [h16, hB, h76]
  field_simp [hG12n, hG23n, hG16n, hBne, hneπ]
  have : Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 6) * 6 *
        Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) =
      3 * π * 2 * Real.Gamma ((2 : ℝ) / 3) * Real.Gamma ((1 : ℝ) / 6) := by
    calc
      Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 6) * 6 *
            Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3)
          = 6 * (Real.Gamma ((1 : ℝ) / 2) * Real.Gamma ((1 : ℝ) / 2)) *
              Real.Gamma ((1 : ℝ) / 6) * Real.Gamma ((2 : ℝ) / 3) := by ring
      _ = 6 * π * Real.Gamma ((1 : ℝ) / 6) * Real.Gamma ((2 : ℝ) / 3) := by rw [hπ]
      _ = 3 * π * 2 * Real.Gamma ((2 : ℝ) / 3) * Real.Gamma ((1 : ℝ) / 6) := by ring
  linarith

/-- Lemma β: `B(1/6,1/2) = B(1/2,1/6) = 6π / B`. -/
theorem B16_eq_six_pi_div_Beta : B16 = (6 : ℝ) * π / Beta := by
  have h := half_B16_eq_three_pi_div_Beta
  have hBne : Beta ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) Beta_ge)
  field_simp [hBne] at h ⊢
  linarith

/-- Certified lower bracket `B(1/6,1/2) ≥ 7.27`, from `π > 3.141592` and `B ≤ 2.591`. -/
theorem B16_ge : (727 : ℝ) / 100 ≤ B16 := by
  have hπ : (3141592 : ℝ) / 1000000 < π := by
    have := Real.pi_gt_d6
    norm_num at this ⊢
    exact this
  have hB := Beta_le
  have hBpos : (0 : ℝ) < Beta := lt_of_lt_of_le (by norm_num) Beta_ge
  have hπpos : (0 : ℝ) < π := pi_pos
  have hnum : (6 : ℝ) * ((3141592 : ℝ) / 1000000) < (6 : ℝ) * π :=
    mul_lt_mul_of_pos_left hπ (by norm_num)
  have hfrac :
      (6 : ℝ) * ((3141592 : ℝ) / 1000000) / ((2591 : ℝ) / 1000) <
        (6 : ℝ) * π / Beta := by
    exact (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < (2591 : ℝ) / 1000) hBpos).mpr
      (by nlinarith [hnum, hB, hBpos, hπpos])
  have hbound :
      (727 : ℝ) / 100 ≤
        (6 : ℝ) * ((3141592 : ℝ) / 1000000) / ((2591 : ℝ) / 1000) := by
    norm_num
  have : (727 : ℝ) / 100 < B16 := by
    rw [B16_eq_six_pi_div_Beta]
    exact lt_of_le_of_lt hbound hfrac
  exact this.le

/-! ## Lemma β — `B(3/2,2/3) = (3/7)B` and `B(5/2,2/3) = (27/91)B` -/

theorem Gamma_thirteen_sixths :
    Real.Gamma ((13 : ℝ) / 6) = ((7 : ℝ) / 6) * Real.Gamma ((7 : ℝ) / 6) := by
  have h := Real.Gamma_add_one (s := (7 : ℝ) / 6) (by norm_num)
  have : (7 : ℝ) / 6 + 1 = (13 : ℝ) / 6 := by ring
  rwa [this] at h

theorem Gamma_five_halves :
    Real.Gamma ((5 : ℝ) / 2) = ((3 : ℝ) / 2) * Real.Gamma ((3 : ℝ) / 2) := by
  have h := Real.Gamma_add_one (s := (3 : ℝ) / 2) (by norm_num)
  have : (3 : ℝ) / 2 + 1 = (5 : ℝ) / 2 := by ring
  rwa [this] at h

theorem Gamma_nineteen_sixths :
    Real.Gamma ((19 : ℝ) / 6) = ((13 : ℝ) / 6) * Real.Gamma ((13 : ℝ) / 6) := by
  have h := Real.Gamma_add_one (s := (13 : ℝ) / 6) (by norm_num)
  have : (13 : ℝ) / 6 + 1 = (19 : ℝ) / 6 := by ring
  rwa [this] at h

/-- Gamma form of `B(3/2,2/3)`. -/
theorem B32_Gamma :
    Real.Gamma ((3 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) / Real.Gamma ((13 : ℝ) / 6) =
      ((3 : ℝ) / 7) * Beta := by
  have hB := Beta_eq_Gamma
  have h32 := Gamma_three_halves
  have h13 := Gamma_thirteen_sixths
  have hG12n : Real.Gamma ((1 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG76n : Real.Gamma ((7 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG23n : Real.Gamma ((2 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG13n : Real.Gamma ((13 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  rw [hB, h32, h13]
  field_simp [hG12n, hG76n, hG23n, hG13n]
  ring

/-- Gamma form of `B(5/2,2/3)`. -/
theorem B52_Gamma :
    Real.Gamma ((5 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) / Real.Gamma ((19 : ℝ) / 6) =
      ((27 : ℝ) / 91) * Beta := by
  have hB := Beta_eq_Gamma
  have h32 := Gamma_three_halves
  have h52 := Gamma_five_halves
  have h13 := Gamma_thirteen_sixths
  have h19 := Gamma_nineteen_sixths
  have hG12n : Real.Gamma ((1 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG76n : Real.Gamma ((7 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG23n : Real.Gamma ((2 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG13n : Real.Gamma ((13 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  have hG19n : Real.Gamma ((19 : ℝ) / 6) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by norm_num))
  rw [hB, h52, h32, h19, h13]
  field_simp [hG12n, hG76n, hG23n, hG13n, hG19n]
  ring

end LeanEhpD3.GammaBeta
