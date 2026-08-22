import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.AMin
import LeanEhpD3.Bounds
import LeanEhpD3.Cardano
import LeanEhpD3.CardanoBounds
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaOmega
import LeanEhpD3.CoareaPQ
import LeanEhpD3.CoareaRoots
import LeanEhpD3.CoareaVieta
import LeanEhpD3.CoareaX
import LeanEhpD3.LemmaE
import LeanEhpD3.LemmaW
import LeanEhpD3.TheoremC
import LeanEhpD3.TheoremD
import LeanEhpD3.TheoremM
import LeanEhpD3.V2
import LeanEhpD3.V3
import LeanEhpD3.TheoremZ

/-!
# Pointwise majoration `Σ ≤ N_A` / `Σ ≤ 3 + N_B`

Identifies `SigmaHat` with the Cardano sum `∑|xⱼ|` and applies
Theorem M + V2 (zone A) and Theorem D + V3 (zone B).
-/

namespace LeanEhpD3.CoareaBound

open Complex Real
open LeanEhpD3.Coarea LeanEhpD3.CoareaCardano LeanEhpD3.CoareaOmega
open LeanEhpD3.CoareaPQ LeanEhpD3.CoareaRoots LeanEhpD3.CoareaVieta
open LeanEhpD3.CoareaX LeanEhpD3.TheoremC LeanEhpD3.TheoremD
open LeanEhpD3.TheoremDBounds LeanEhpD3.TheoremM
open LeanEhpD3.LemmaW hiding gOf
open LeanEhpD3.LemmaE
open LeanEhpD3.V2 LeanEhpD3.V3 LeanEhpD3.AMin LeanEhpD3.CardanoBounds
open LeanEhpD3.TheoremZ

noncomputable def Pφ (p : RealNorm) (φ : ℝ) : ℂ :=
  Pof (gamma p φ)

noncomputable def Qφ (p : RealNorm) (φ : ℝ) : ℂ :=
  Qof (gamma p φ)

theorem absP_mul_absQ (p : RealNorm) (φ : ℝ) :
    Complex.abs (Pφ p φ) * Complex.abs (Qφ p φ) = gOf p φ := by
  have hP : Pφ p φ ≠ 0 := by simp [Pφ]; exact Pof_ne_zero _
  have hPQ : Pφ p φ * Qφ p φ = gamma p φ := by
    simp only [Pφ, Qφ]; exact Pof_mul_Qof _ (Pof_ne_zero _)
  have : Complex.abs (Pφ p φ * Qφ p φ) = Complex.abs (gamma p φ) := by
    rw [hPQ]
  rw [map_mul] at this
  simpa [gOf] using this

theorem rho_eq_two_g (p : RealNorm) (φ : ℝ) :
    rhoOf (Pφ p φ) (Qφ p φ) = 2 * gOf p φ := by
  simp only [rhoOf]
  linarith [absP_mul_absQ p φ]

theorem abs_P_pow_three (γ : ℂ) :
    Complex.abs (Pof γ) ^ 3 = Complex.abs (1 + discRoot γ) / 2 := by
  have h := Pof_pow_three γ (one_add_disc_ne_zero γ)
  have : Complex.abs (Pof γ ^ 3) = Complex.abs ((1 + discRoot γ) / 2) := by
    rw [h]
  rw [map_pow, map_div₀, Complex.abs_ofNat] at this
  simpa using this

theorem abs_disc_sq (γ : ℂ) :
    Complex.abs (discRoot γ) ^ 2 = Complex.abs (1 - 4 * γ ^ 3) := by
  have h := discRoot_sq γ
  have : Complex.abs (discRoot γ ^ 2) = Complex.abs (1 - 4 * γ ^ 3) := by
    rw [h]
  rwa [map_pow] at this

theorem abs_one_sub_four (γ : ℂ) :
    Complex.abs (1 - 4 * γ ^ 3) ≤ 1 + 4 * Complex.abs γ ^ 3 := by
  have h := Complex.abs.add_le (1 : ℂ) (-(4 * γ ^ 3))
  have h1 : Complex.abs (1 : ℂ) = 1 := by simp
  have h4 : Complex.abs (4 * γ ^ 3) = 4 * Complex.abs γ ^ 3 := by
    rw [map_mul, map_pow, Complex.abs_ofNat]
  simpa [sub_eq_add_neg, h1, h4, map_neg] using h

theorem abs_one_sub_four_ge (γ : ℂ) :
    1 - 4 * Complex.abs γ ^ 3 ≤ Complex.abs (1 - 4 * γ ^ 3) := by
  have h := Complex.abs.add_le (1 - 4 * γ ^ 3) (4 * γ ^ 3)
  have h1 : Complex.abs (1 : ℂ) = 1 := by simp
  have h4 : Complex.abs (4 * γ ^ 3) = 4 * Complex.abs γ ^ 3 := by
    rw [map_mul, map_pow, Complex.abs_ofNat]
  have hsum : (1 - 4 * γ ^ 3) + 4 * γ ^ 3 = 1 := by ring
  rw [hsum, h1, h4] at h
  linarith

theorem abs_four_sub_one_le (γ : ℂ) :
    4 * Complex.abs γ ^ 3 - 1 ≤ Complex.abs (1 - 4 * γ ^ 3) := by
  have h := Complex.abs.add_le (4 * γ ^ 3 - 1) (1 : ℂ)
  have h1 : Complex.abs (1 : ℂ) = 1 := by simp
  have h4 : Complex.abs (4 * γ ^ 3) = 4 * Complex.abs γ ^ 3 := by
    rw [map_mul, map_pow, Complex.abs_ofNat]
  have hsum : (4 * γ ^ 3 - 1) + 1 = 4 * γ ^ 3 := by ring
  have hsym : Complex.abs (4 * γ ^ 3 - 1) = Complex.abs (1 - 4 * γ ^ 3) := by
    have hneg : (4 * γ ^ 3 - 1) = -(1 - 4 * γ ^ 3) := by ring
    rw [hneg, AbsoluteValue.map_neg]
  rw [hsum, h4, h1] at h
  linarith [hsym, h]

theorem abs_P_le_p3 (γ : ℂ) :
    Complex.abs (Pof γ) ^ 3 ≤ p3 (Complex.abs γ) := by
  have hP := abs_P_pow_three γ
  have hΔ : Complex.abs (discRoot γ) ≤ √(1 + 4 * Complex.abs γ ^ 3) := by
    have hsq := abs_disc_sq γ
    have hle := abs_one_sub_four γ
    have : Complex.abs (discRoot γ) ^ 2 ≤ 1 + 4 * Complex.abs γ ^ 3 := by
      rwa [hsq]
    exact (sq_le_sq₀ (Complex.abs.nonneg _) (sqrt_nonneg _)).mp
      (by rwa [sq_sqrt (by positivity)])
  have : Complex.abs (1 + discRoot γ) ≤ 1 + Complex.abs (discRoot γ) := by
    have h := Complex.abs.add_le (1 : ℂ) (discRoot γ)
    simpa using h
  have hhalf : Complex.abs (1 + discRoot γ) / 2 ≤
      (1 + √(1 + 4 * Complex.abs γ ^ 3)) / 2 := by
    linarith [this, hΔ]
  simpa [hP, p3] using hhalf

theorem abs_one_add_re (γ : ℂ) :
    1 + (discRoot γ).re ≤ Complex.abs (1 + discRoot γ) := by
  have : (1 + discRoot γ).re ≤ Complex.abs (1 + discRoot γ) :=
    le_trans (le_abs_self _) (Complex.abs_re_le_abs _)
  simpa [Complex.add_re, Complex.one_re] using this

theorem abs_P_ge_half (γ : ℂ) :
    (1 : ℝ) / 2 ≤ Complex.abs (Pof γ) ^ 3 := by
  have hP := abs_P_pow_three γ
  have hre := discRoot_re_nonneg γ
  have h1 : (1 : ℝ) ≤ 1 + (discRoot γ).re := by linarith
  have h2 := abs_one_add_re γ
  have : (1 : ℝ) / 2 ≤ Complex.abs (1 + discRoot γ) / 2 := by linarith
  rwa [hP]

/-- `|1+Δ|² = 1 + 2 Re Δ + |Δ|²`. -/
theorem abs_one_add_sq (γ : ℂ) :
    Complex.abs (1 + discRoot γ) ^ 2 =
      1 + 2 * (discRoot γ).re + Complex.abs (discRoot γ) ^ 2 := by
  have hL : Complex.abs (1 + discRoot γ) ^ 2 =
      (1 + discRoot γ).re ^ 2 + (1 + discRoot γ).im ^ 2 := by
    rw [Complex.sq_abs, Complex.normSq_apply, pow_two, pow_two]
  have hR : Complex.abs (discRoot γ) ^ 2 =
      (discRoot γ).re ^ 2 + (discRoot γ).im ^ 2 := by
    rw [Complex.sq_abs, Complex.normSq_apply, pow_two, pow_two]
  simp only [hL, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  linarith [hR]

theorem abs_one_add_ge_four_g {γ : ℂ} (_h : 1 ≤ 4 * Complex.abs γ ^ 3) :
    (2 : ℝ) * Complex.abs γ ^ ((3 : ℝ) / 2) ≤ Complex.abs (1 + discRoot γ) := by
  have hre := discRoot_re_nonneg γ
  have hsq := abs_one_add_sq γ
  have hΔ := abs_disc_sq γ
  have hge' : 4 * Complex.abs γ ^ 3 - 1 ≤ Complex.abs (1 - 4 * γ ^ 3) :=
    abs_four_sub_one_le γ
  have : Complex.abs (1 + discRoot γ) ^ 2 ≥ 4 * Complex.abs γ ^ 3 := by
    have : 1 + 2 * (discRoot γ).re + Complex.abs (discRoot γ) ^ 2 ≥
        1 + Complex.abs (1 - 4 * γ ^ 3) := by
      rw [hΔ]; linarith [hre]
    have : 1 + Complex.abs (1 - 4 * γ ^ 3) ≥ 1 + (4 * Complex.abs γ ^ 3 - 1) := by
      linarith [hge']
    linarith [hsq, this]
  have hg0 : 0 ≤ Complex.abs γ := Complex.abs.nonneg _
  have hR : (2 * Complex.abs γ ^ ((3 : ℝ) / 2)) ^ 2 = 4 * Complex.abs γ ^ 3 := by
    have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [mul_pow, h2, ← Real.rpow_natCast, ← Real.rpow_mul hg0]
    norm_num
    exact Real.rpow_natCast _ 3
  have hL : 0 ≤ 2 * Complex.abs γ ^ ((3 : ℝ) / 2) := by positivity
  exact (sq_le_sq₀ hL (Complex.abs.nonneg _)).mp (by linarith [hR])

theorem xi_le_xiPlus (γ : ℂ) :
    Complex.abs (Pof γ) ^ 2 ≤ p3 (Complex.abs γ) ^ ((2 : ℝ) / 3) := by
  have h := abs_P_le_p3 γ
  have hP0 : 0 ≤ Complex.abs (Pof γ) := Complex.abs.nonneg _
  have hp : 0 ≤ p3 (Complex.abs γ) := le_of_lt (p3_pos (Complex.abs.nonneg _))
  have := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hL : (Complex.abs (Pof γ) ^ 3) ^ ((2 : ℝ) / 3) =
      Complex.abs (Pof γ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0]
    norm_num
  rwa [hL] at this

theorem xi_ge_two_pow (γ : ℂ) :
    (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ Complex.abs (Pof γ) ^ 2 := by
  refine absP_sq_ge_two_pow (sq_nonneg _) ?_
  have hP0 : 0 ≤ Complex.abs (Pof γ) := Complex.abs.nonneg _
  have hrew : (Complex.abs (Pof γ) ^ 2) ^ ((3 : ℝ) / 2) =
      Complex.abs (Pof γ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0]
    norm_num
    exact Real.rpow_natCast _ 3
  rw [hrew]
  exact abs_P_ge_half γ

theorem xi_ge_g {γ : ℂ} (h : 1 ≤ 4 * Complex.abs γ ^ 3) :
    Complex.abs γ ≤ Complex.abs (Pof γ) ^ 2 := by
  have h1 := abs_one_add_ge_four_g h
  have hP := abs_P_pow_three γ
  have : Complex.abs γ ^ ((3 : ℝ) / 2) ≤ Complex.abs (Pof γ) ^ 3 := by
    have : (2 : ℝ) * Complex.abs γ ^ ((3 : ℝ) / 2) / 2 ≤
        Complex.abs (1 + discRoot γ) / 2 := by linarith [h1]
    simpa [hP] using this
  have hg0 : 0 ≤ Complex.abs γ := Complex.abs.nonneg _
  have hP0 : 0 ≤ Complex.abs (Pof γ) := Complex.abs.nonneg _
  have := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hL : (Complex.abs γ ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = Complex.abs γ := by
    rw [← Real.rpow_mul hg0]; norm_num
  have hR : (Complex.abs (Pof γ) ^ 3) ^ ((2 : ℝ) / 3) =
      Complex.abs (Pof γ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0]
    norm_num
  rwa [hL, hR] at this

theorem aOf_eq_xi_plus {γ : ℂ} (hP : Pof γ ≠ 0) :
    aOf (Pof γ) (Qof γ) =
      Complex.abs (Pof γ) ^ 2 + Complex.abs γ ^ 2 / Complex.abs (Pof γ) ^ 2 := by
  have hPQ : Complex.abs (Pof γ) * Complex.abs (Qof γ) = Complex.abs γ := by
    have : Pof γ * Qof γ = γ := Pof_mul_Qof γ hP
    have := congrArg Complex.abs this
    rwa [map_mul] at this
  have hQ : Complex.abs (Qof γ) ^ 2 =
      Complex.abs γ ^ 2 / Complex.abs (Pof γ) ^ 2 := by
    have hne := ne_of_gt (Complex.abs.pos hP)
    have : Complex.abs (Qof γ) = Complex.abs γ / Complex.abs (Pof γ) :=
      (eq_div_iff hne).2 (by linarith [hPQ])
    rw [this, div_pow]
  simp only [aOf, hQ]

theorem f_xi_mono {g ξ₁ ξ₂ : ℝ} (hg : 0 ≤ g) (hξ1 : 0 < ξ₁)
    (hge : g ≤ ξ₁) (h12 : ξ₁ ≤ ξ₂) :
    ξ₁ + g ^ 2 / ξ₁ ≤ ξ₂ + g ^ 2 / ξ₂ :=
  xi_map_mono hg hξ1 hge h12

theorem aOf_le_aBar (γ : ℂ)
    (hge : Complex.abs γ ≤ Complex.abs (Pof γ) ^ 2) :
    aOf (Pof γ) (Qof γ) ≤ aBar (Complex.abs γ) := by
  have hP : Pof γ ≠ 0 := Pof_ne_zero γ
  have hξ : 0 < Complex.abs (Pof γ) ^ 2 := by
    have : 0 < Complex.abs (Pof γ) := Complex.abs.pos hP
    positivity
  have hxi := xi_le_xiPlus γ
  have ha := aOf_eq_xi_plus hP
  have hmono := f_xi_mono (Complex.abs.nonneg γ) hξ hge hxi
  have : aBar (Complex.abs γ) =
      p3 (Complex.abs γ) ^ ((2 : ℝ) / 3) +
        Complex.abs γ ^ 2 / (p3 (Complex.abs γ) ^ ((2 : ℝ) / 3)) := by
    simp only [aBar]
  rwa [ha, this]

theorem aOf_ge_two_g (γ : ℂ) :
    2 * Complex.abs γ ≤ aOf (Pof γ) (Qof γ) := by
  have := rho_le_a (Pof γ) (Qof γ)
  have hrho : rhoOf (Pof γ) (Qof γ) = 2 * Complex.abs γ := by
    simp only [rhoOf]
    have hP : Pof γ ≠ 0 := Pof_ne_zero γ
    have : Complex.abs (Pof γ) * Complex.abs (Qof γ) = Complex.abs γ := by
      have hPQ : Pof γ * Qof γ = γ := Pof_mul_Qof γ hP
      have := congrArg Complex.abs hPQ
      rwa [map_mul] at this
    linarith
  rwa [hrho] at this

theorem aOf_ge_aUnder (γ : ℂ) :
    aUnder (Complex.abs γ) ≤ aOf (Pof γ) (Qof γ) := by
  simp only [aUnder]
  apply max_le
  · have hξ := xi_ge_two_pow γ
    have hP : Pof γ ≠ 0 := Pof_ne_zero γ
    have ha := aOf_eq_xi_plus hP
    have hnn : 0 ≤ Complex.abs γ ^ 2 / Complex.abs (Pof γ) ^ 2 := by positivity
    linarith [ha, hξ]
  · exact aOf_ge_two_g γ

theorem aOf_pos (γ : ℂ) : 0 < aOf (Pof γ) (Qof γ) :=
  lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((2 : ℝ) / 3)))
    (le_trans (two_pow_le_aUnder (Complex.abs γ)) (aOf_ge_aUnder γ))

theorem SigmaHat_eq_sum_xj' {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    SigmaHat p φ =
      Complex.abs (xj (Pφ p φ) (Qφ p φ) 0) +
        Complex.abs (xj (Pφ p φ) (Qφ p φ) 1) +
        Complex.abs (xj (Pφ p φ) (Qφ p φ) 2) := by
  obtain ⟨z1, z2, z3, hs⟩ := fiber_roots_triple p φ
  simpa [Pφ, Qφ] using SigmaHat_eq_sum_xj hs hPi

theorem SigmaHat_eq_ThmD {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    SigmaHat p φ =
      TheoremD.Sigma (rhoOf (Pφ p φ) (Qφ p φ))
        (aOf (Pφ p φ) (Qφ p φ)) (psiOf (Pφ p φ) (Qφ p φ)) := by
  rw [SigmaHat_eq_sum_xj' hPi]
  exact sum_abs_eq_Sigma (Pφ p φ) (Qφ p φ) (aOf_pos _)

theorem xj_ne_zero (γ : ℂ) :
    xj (Pof γ) (Qof γ) 0 ≠ 0 ∧ xj (Pof γ) (Qof γ) 1 ≠ 0 ∧
      xj (Pof γ) (Qof γ) 2 ≠ 0 := by
  have h := prod_xj_one γ
  refine ⟨?_, ?_, ?_⟩
  · intro h0; simp [h0] at h
  · intro h1; rw [h1, mul_zero, zero_mul] at h; exact zero_ne_one h
  · intro h2; rw [h2, mul_zero] at h; exact zero_ne_one h

theorem xj_abs_pos (γ : ℂ) :
    0 < Complex.abs (xj (Pof γ) (Qof γ) 0) ∧
      0 < Complex.abs (xj (Pof γ) (Qof γ) 1) ∧
        0 < Complex.abs (xj (Pof γ) (Qof γ) 2) := by
  obtain ⟨h0, h1, h2⟩ := xj_ne_zero γ
  exact ⟨Complex.abs.pos h0, Complex.abs.pos h1, Complex.abs.pos h2⟩

theorem prod_abs_xj (γ : ℂ) :
    Complex.abs (xj (Pof γ) (Qof γ) 0) *
        Complex.abs (xj (Pof γ) (Qof γ) 1) *
        Complex.abs (xj (Pof γ) (Qof γ) 2) = 1 := by
  have h := prod_xj_one γ
  have := congrArg Complex.abs h
  simpa [map_mul] using this

/-- Zone A: `g ≥ 3^{-1/3}` implies `4g³ ≥ 4/3 > 1`, hence `ξ ≥ g`. -/
theorem four_g_cube_ge_one_of_zoneA {g : ℝ}
    (hg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g) :
    1 ≤ 4 * g ^ 3 := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hg0 : 0 ≤ g := le_trans (by positivity) hg
  have : (3 : ℝ) ^ (-1 : ℝ) ≤ g ^ 3 := by
    have hpow := Real.rpow_le_rpow (by positivity) hg (by norm_num : (0 : ℝ) ≤ 3)
    have hL : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ (3 : ℝ) = (3 : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_mul (le_of_lt h3)]
      norm_num
    have hR : g ^ (3 : ℝ) = g ^ 3 := Real.rpow_natCast g 3
    rwa [hL, hR] at hpow
  have : (1 : ℝ) / 3 ≤ g ^ 3 := by
    rwa [Real.rpow_neg h3.le, Real.rpow_one, inv_eq_one_div] at this
  linarith

theorem aOf_le_aBar_zoneA {γ : ℂ}
    (hg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ Complex.abs γ) :
    aOf (Pof γ) (Qof γ) ≤ aBar (Complex.abs γ) := by
  have h4 := four_g_cube_ge_one_of_zoneA hg
  have hξ := xi_ge_g (γ := γ) h4
  exact aOf_le_aBar γ hξ

theorem sqrt_three_neg_two {a : ℝ} (_ha : 0 < a)
    (hmin : (3 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ a) :
    (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ √a := by
  have : ((3 : ℝ) ^ (-((2 : ℝ) / 3))) ^ ((1 : ℝ) / 2) ≤ √a := by
    rw [← Real.sqrt_eq_rpow]
    exact sqrt_le_sqrt hmin
  have hrew : ((3 : ℝ) ^ (-((2 : ℝ) / 3))) ^ ((1 : ℝ) / 2) =
      (3 : ℝ) ^ (-((1 : ℝ) / 3)) := by
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  rwa [hrew] at this

theorem three_rpow_add :
    (3 : ℝ) ^ (-((1 : ℝ) / 3)) * (3 : ℝ) ^ (-((1 : ℝ) / 3)) =
      (3 : ℝ) ^ (-((2 : ℝ) / 3)) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  norm_num

theorem three_rpow_prod :
    (3 : ℝ) ^ (-((2 : ℝ) / 3)) * (2 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) =
      (2 : ℝ) / 3 := by
  have h : (3 : ℝ) ^ (-((2 : ℝ) / 3)) * (3 : ℝ) ^ (-((1 : ℝ) / 3)) =
      (3 : ℝ) ^ (-1 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    norm_num
  calc
    (3 : ℝ) ^ (-((2 : ℝ) / 3)) * (2 * (3 : ℝ) ^ (-((1 : ℝ) / 3)))
        = 2 * ((3 : ℝ) ^ (-((2 : ℝ) / 3)) * (3 : ℝ) ^ (-((1 : ℝ) / 3))) := by
          ring
    _ = 2 * (3 : ℝ) ^ (-1 : ℝ) := by rw [h]
    _ = 2 / 3 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_one]
        ring

/-- Monotonicity of `θ ↦ 6θ + 4/√θ` on `[3^{-2/3}, ∞)`. -/
theorem maj_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hmin : (3 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ a) :
    6 * a + 4 / √a ≤ 6 * b + 4 / √b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hsq : √a ≤ √b := sqrt_le_sqrt hab
  have ha0 : 0 < √a := sqrt_pos.mpr ha
  have hb0 : 0 < √b := sqrt_pos.mpr hb
  have hdiff_sq : b - a = (√b - √a) * (√a + √b) := by
    have ha' : √a ^ 2 = a := sq_sqrt (le_of_lt ha)
    have hb' : √b ^ 2 = b := sq_sqrt (le_of_lt hb)
    have : √b ^ 2 - √a ^ 2 = (√b - √a) * (√a + √b) := by ring
    rwa [ha', hb'] at this
  have hid : 1 / √a - 1 / √b = (√b - √a) / (√a * √b) := by
    field_simp [ne_of_gt ha0, ne_of_gt hb0]
  have ha3 := sqrt_three_neg_two ha hmin
  have hb3 : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ √b := le_trans ha3 hsq
  have hprod : (3 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ √a * √b := by
    have := mul_le_mul ha3 hb3 (by positivity) (sqrt_nonneg _)
    rwa [three_rpow_add] at this
  have hsum : 2 * (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ √a + √b := by
    linarith [ha3, hb3]
  have hden : (2 : ℝ) / 3 ≤ √a * √b * (√a + √b) := by
    have hmul := mul_le_mul hprod hsum (by positivity) (by positivity)
    linarith [hmul, three_rpow_prod]
  have hcmp : 4 / (√a * √b) ≤ 6 * (√a + √b) := by
    have hpos' : 0 < √a * √b := mul_pos ha0 hb0
    rw [div_le_iff₀ hpos']
    nlinarith [hden]
  have hstep : 4 * (1 / √a - 1 / √b) ≤ 6 * (b - a) := by
    rw [hid, hdiff_sq]
    have hfac : 4 * ((√b - √a) / (√a * √b)) =
        (4 / (√a * √b)) * (√b - √a) := by ring
    have hfac2 : 6 * ((√b - √a) * (√a + √b)) =
        (6 * (√a + √b)) * (√b - √a) := by ring
    rw [hfac, hfac2]
    exact mul_le_mul_of_nonneg_right hcmp (sub_nonneg.mpr hsq)
  have hdiff : (6 * b + 4 / √b) - (6 * a + 4 / √a) =
      6 * (b - a) - 4 * (1 / √a - 1 / √b) := by ring
  linarith [hdiff, hstep]

end LeanEhpD3.CoareaBound


