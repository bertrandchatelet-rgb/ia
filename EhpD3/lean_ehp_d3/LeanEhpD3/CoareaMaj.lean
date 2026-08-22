import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.AMGM
import LeanEhpD3.AMin
import LeanEhpD3.Bounds
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaBound
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaFiber
import LeanEhpD3.CoareaOmega
import LeanEhpD3.CoareaPQ
import LeanEhpD3.CoareaZoneA
import LeanEhpD3.LemmaE
import LeanEhpD3.TheoremC
import LeanEhpD3.TheoremD
import LeanEhpD3.TheoremM
import LeanEhpD3.TheoremZ
import LeanEhpD3.V3

/-!
# Pointwise majoration `Σ ≤ N_A` / `Σ ≤ 3 + N_B` and `dint ≤ Φ/3 · κ^{-2/3}`
-/

namespace LeanEhpD3.CoareaMaj

open Complex Real
open LeanEhpD3.Coarea LeanEhpD3.CoareaBound LeanEhpD3.CoareaCardano
open LeanEhpD3.CoareaFiber LeanEhpD3.CoareaOmega LeanEhpD3.CoareaPQ
open LeanEhpD3.CoareaZoneA LeanEhpD3.TheoremC LeanEhpD3.TheoremD
open LeanEhpD3.TheoremDBounds LeanEhpD3.TheoremM LeanEhpD3.TheoremZ
open LeanEhpD3.V3 LeanEhpD3.LemmaE LeanEhpD3.AMin LeanEhpD3.AMGM
open LeanEhpD3.Geometric

/-! ## Zone A: `Σ ≤ N_A` -/

theorem two_neg_two_thirds_ge_three :
    (3 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hL : ((3 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3]
    norm_num
  have hR : ((2 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2]
    norm_num
  have hcmp : ((3 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 ≤
      ((2 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 := by
    rw [hL, hR]; norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) hcmp

theorem aOf_ge_three_neg {γ : ℂ} :
    (3 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ aOf (Pof γ) (Qof γ) :=
  le_trans two_neg_two_thirds_ge_three
    (le_trans (two_pow_le_aUnder (Complex.abs γ)) (aOf_ge_aUnder γ))

theorem Sigma_le_sqrt_maj {γ : ℂ} :
    Complex.abs (xj (Pof γ) (Qof γ) 0) +
        Complex.abs (xj (Pof γ) (Qof γ) 1) +
        Complex.abs (xj (Pof γ) (Qof γ) 2) ≤
      √(6 * aOf (Pof γ) (Qof γ) + 4 / √(aOf (Pof γ) (Qof γ))) := by
  obtain ⟨hx0, hx1, hx2⟩ := xj_abs_pos γ
  exact Sigma_le hx0 hx1 hx2 (prod_abs_xj γ) (sum_abs_sq _ _) (aOf_pos γ)

theorem maj_le_aBar {γ : ℂ}
    (hg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ Complex.abs γ) :
    6 * aOf (Pof γ) (Qof γ) + 4 / √(aOf (Pof γ) (Qof γ)) ≤
      6 * aBar (Complex.abs γ) + 4 / √(aBar (Complex.abs γ)) := by
  have ha : 0 < aOf (Pof γ) (Qof γ) := aOf_pos γ
  have habar := aOf_le_aBar_zoneA (γ := γ) hg
  exact maj_mono ha habar (aOf_ge_three_neg (γ := γ))

theorem Sigma_le_NA_of_g {γ : ℂ}
    (hg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ Complex.abs γ) :
    Complex.abs (xj (Pof γ) (Qof γ) 0) +
        Complex.abs (xj (Pof γ) (Qof γ) 1) +
        Complex.abs (xj (Pof γ) (Qof γ) 2) ≤
      NA (Complex.abs γ) := by
  have hg0 : 0 < Complex.abs γ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (3 : ℝ) ^ (-((1 : ℝ) / 3))) hg
  have h1 := Sigma_le_sqrt_maj (γ := γ)
  have h2 := maj_le_aBar (γ := γ) hg
  have h3 := mA_bound hg hg0
  have habar0 : 0 < aBar (Complex.abs γ) := aBar_pos (le_of_lt hg0)
  have hR : 0 ≤ 6 * aBar (Complex.abs γ) + 4 / √(aBar (Complex.abs γ)) := by
    have h6 : 0 ≤ 6 * aBar (Complex.abs γ) := by positivity
    have h4 : 0 ≤ 4 / √(aBar (Complex.abs γ)) := by positivity
    linarith
  have hNA : 0 ≤ NA (Complex.abs γ) := le_of_lt (NA_pos hg0)
  have hsqrt :
      √(6 * aOf (Pof γ) (Qof γ) + 4 / √(aOf (Pof γ) (Qof γ))) ≤
        √(6 * aBar (Complex.abs γ) + 4 / √(aBar (Complex.abs γ))) :=
    Real.sqrt_le_sqrt h2
  have hsqrt2 :
      √(6 * aBar (Complex.abs γ) + 4 / √(aBar (Complex.abs γ))) ≤
        NA (Complex.abs γ) :=
    (Real.sqrt_le_left hNA).mpr h3
  exact le_trans h1 (le_trans hsqrt hsqrt2)

theorem SigmaHat_le_NA {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0)
    (hg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ gOf p φ) :
    SigmaHat p φ ≤ NA (gOf p φ) := by
  have hsum := SigmaHat_eq_sum_xj' hPi
  have : gOf p φ = Complex.abs (gamma p φ) := rfl
  rw [hsum, this]
  simpa [Pφ, Qφ, gamma] using Sigma_le_NA_of_g (γ := gamma p φ) (by
    simpa [gOf] using hg)

/-! ## Zone B auxiliaries: `A♯ ≤ 1+u` and `(1+x)^{2/3} ≤ 1+(2/3)x` -/

theorem rpow_two_thirds_le {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ ((2 : ℝ) / 3) ≤ 1 + (2 / 3) * x := by
  have hL0 : 0 ≤ (1 + x) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hR0 : 0 ≤ 1 + (2 / 3) * x := by linarith
  have hL3 : ((1 + x) ^ ((2 : ℝ) / 3)) ^ 3 = (1 + x) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hR3 : (1 + (2 / 3) * x) ^ 3 =
      1 + 2 * x + (4 / 3) * x ^ 2 + (8 / 27) * x ^ 3 := by ring
  have hcmp : ((1 + x) ^ ((2 : ℝ) / 3)) ^ 3 ≤ (1 + (2 / 3) * x) ^ 3 := by
    rw [hL3, hR3]
    nlinarith [sq_nonneg x, pow_nonneg hx 3]
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hR0 hcmp

theorem p3_le_one_add {g : ℝ} (hg : 0 ≤ g) :
    p3 g ≤ 1 + g ^ 3 := by
  simp only [p3]
  have hnn : 0 ≤ 1 + 2 * g ^ 3 := by positivity
  have hsq : (√(1 + 4 * g ^ 3)) ^ 2 ≤ (1 + 2 * g ^ 3) ^ 2 := by
    rw [sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (g ^ 3)]
  have hsqrt : √(1 + 4 * g ^ 3) ≤ 1 + 2 * g ^ 3 :=
    (sq_le_sq₀ (sqrt_nonneg _) hnn).mp hsq
  linarith

theorem xiPlus_le_one_add {g : ℝ} (hg : 0 ≤ g) :
    p3 g ^ ((2 : ℝ) / 3) ≤ (1 + g ^ 3) ^ ((2 : ℝ) / 3) :=
  Real.rpow_le_rpow (le_of_lt (p3_pos hg)) (p3_le_one_add hg) (by norm_num)

theorem xiPlus_ge_one {g : ℝ} (hg : 0 < g) :
    (1 : ℝ) ≤ p3 g ^ ((2 : ℝ) / 3) := by
  have hp := p3_gt_one hg
  have : (1 : ℝ) ^ ((2 : ℝ) / 3) ≤ p3 g ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow (by norm_num) (le_of_lt hp) (by norm_num)
  rwa [Real.one_rpow] at this

theorem aBar_le_one_add_u {g : ℝ} (hg : 0 < g) :
    aBar g ≤ 1 + V3.u g := by
  have hg0 : 0 ≤ g := le_of_lt hg
  have hξ0 : 0 < p3 g ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (p3_pos hg0) _
  have hξ1 := xiPlus_ge_one hg
  have hquot : g ^ 2 / (p3 g ^ ((2 : ℝ) / 3)) ≤ g ^ 2 := by
    have hden : 1 ≤ p3 g ^ ((2 : ℝ) / 3) := hξ1
    have hnn : 0 ≤ g ^ 2 := sq_nonneg _
    exact div_le_self hnn hden
  have hξ := xiPlus_le_one_add hg0
  have hber := rpow_two_thirds_le (pow_nonneg hg0 3)
  have h1u : 1 + V3.u g = 1 + g ^ 2 + (2 / 3) * g ^ 3 := by
    simp only [V3.u, V3.v]; ring
  simp only [aBar]
  linarith [hξ, hber, hquot, h1u]

/-! ## `a ≥ 1` on zone B when `g ≥ 1/2` (AM–GM). -/

theorem aOf_ge_one_of_half {γ : ℂ} (hg : (1 : ℝ) / 2 ≤ Complex.abs γ) :
    (1 : ℝ) ≤ aOf (Pof γ) (Qof γ) := by
  have := aOf_ge_two_g γ
  linarith

/-! ## V3 comparison: `head(1+u)+tail(1) ≤ 3+N_B` from `Ξ ≤ 3/4` -/

theorem u_nonneg {g : ℝ} (hg : 0 ≤ g) : 0 ≤ V3.u g := by
  simp only [V3.u, V3.v]
  positivity

theorem one_add_u_pos {g : ℝ} (hg : 0 ≤ g) : 0 < 1 + V3.u g := by
  linarith [u_nonneg hg]

theorem lemma_E_on_u {g : ℝ} (hg : 0 ≤ g) :
    √(1 + V3.u g) ≤
      1 + V3.u g / 2 - (V3.u g) ^ 2 / 8 + (V3.u g) ^ 3 / 16 :=
  lemma_E (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (u_nonneg hg))

theorem three_sqrt_one_add_u {g : ℝ} (hg : 0 ≤ g) :
    3 * √(1 + V3.u g) ≤
      3 + (3 / 2) * V3.u g - (3 / 8) * (V3.u g) ^ 2 + (3 / 16) * (V3.u g) ^ 3 := by
  have h := lemma_E_on_u hg
  nlinarith [sqrt_nonneg (1 + V3.u g)]

/-- Rewrite `(1+u)^{-3/2} = 1 / ((1+u)√(1+u))`. -/
theorem one_add_u_rpow {g : ℝ} (hg : 0 ≤ g) :
    (1 + V3.u g) ^ (-((3 : ℝ) / 2)) =
      1 / ((1 + V3.u g) * √(1 + V3.u g)) := by
  have hp := one_add_u_pos hg
  have hpow : (1 + V3.u g) ^ ((3 : ℝ) / 2) = (1 + V3.u g) * √(1 + V3.u g) := by
    have h1 : (1 + V3.u g) ^ ((3 : ℝ) / 2) =
        (1 + V3.u g) ^ (1 : ℝ) * (1 + V3.u g) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hp]; norm_num
    rw [h1, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [Real.rpow_neg hp.le, hpow, inv_eq_one_div]

theorem head_one_add_u_eq (g : ℝ) :
    head g (1 + V3.u g) =
      3 * √(1 + V3.u g) - (3 * g ^ 2) / (4 * ((1 + V3.u g) * √(1 + V3.u g))) :=
  rfl

theorem tail_one (g : ℝ) : tail g 1 = (3 / 8) * g ^ 3 := by
  simp only [tail, Real.sqrt_one]
  ring

/-- Algebraic expansion used by V3: the Lemma-E majorant of `head(1+u)+tail(1)-3`. -/
theorem V3_expand {g : ℝ} (hg : 0 < g) :
    3 + (3 / 2) * V3.u g - (3 / 8) * (V3.u g) ^ 2 + (3 / 16) * (V3.u g) ^ 3
        - (3 * g ^ 2) / (4 * ((1 + V3.u g) * √(1 + V3.u g)))
        + (3 / 8) * g ^ 3 - 3
      = (3 / 4) * g ^ 2 + g ^ 3 + g ^ 3 * Xi g 1 := by
  have hg0 : 0 ≤ g := le_of_lt hg
  have hp := one_add_u_pos hg0
  have hinv := one_add_u_rpow hg0
  have hv : V3.u g = g ^ 2 * V3.v g := rfl
  have hone : (1 : ℝ) ^ (-((5 : ℝ) / 2)) = 1 := Real.one_rpow _
  have hden :
      (3 * g ^ 2) / (4 * ((1 + V3.u g) * √(1 + V3.u g))) =
        (3 * g ^ 2) / 4 * (1 + V3.u g) ^ (-((3 : ℝ) / 2)) := by
    rw [hinv]
    field_simp [ne_of_gt hp, ne_of_gt (sqrt_pos.mpr hp)]
  have hscale :
      (3 * g ^ 2) / 4 * (1 - (1 + V3.u g) ^ (-((3 : ℝ) / 2))) =
        g ^ 3 * ((3 / (4 * g)) * (1 - (1 + V3.u g) ^ (-((3 : ℝ) / 2)))) := by
    field_simp [ne_of_gt hg]
    ring
  have hu2 : (V3.u g) ^ 2 = g ^ 4 * (V3.v g) ^ 2 := by
    rw [hv]; ring
  have hu3 : (V3.u g) ^ 3 = g ^ 6 * (V3.v g) ^ 3 := by
    rw [hv]; ring
  have h32u : (3 / 2) * V3.u g = (3 / 2) * g ^ 2 + g ^ 3 := by
    rw [hv]; simp only [V3.v]; ring
  simp only [Xi]
  rw [hone, hden, hu2, hu3, h32u]
  have hsplit :
      (3 * g ^ 2) / 4 * (1 + V3.u g) ^ (-((3 : ℝ) / 2)) =
        (3 * g ^ 2) / 4
          - (3 * g ^ 2) / 4 * (1 - (1 + V3.u g) ^ (-((3 : ℝ) / 2))) := by
    ring
  rw [hsplit, hscale]
  ring

theorem Xi_one_lt {g : ℝ} (hg : 0 < g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    Xi g 1 < (3 : ℝ) / 4 :=
  prop_V3 g 1 hg hgdom (le_rfl)

theorem head_tail_le_NB {g : ℝ} (hg : 0 < g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    head g (1 + V3.u g) + tail g 1 ≤ 3 + NBdef g := by
  have hg0 : 0 ≤ g := le_of_lt hg
  have hE := three_sqrt_one_add_u hg0
  have hp := one_add_u_pos hg0
  have hhead : head g (1 + V3.u g) ≤
      3 + (3 / 2) * V3.u g - (3 / 8) * (V3.u g) ^ 2 + (3 / 16) * (V3.u g) ^ 3
        - (3 * g ^ 2) / (4 * ((1 + V3.u g) * √(1 + V3.u g))) := by
    simp only [head]
    linarith [hE]
  have htail : tail g 1 = (3 / 8) * g ^ 3 := tail_one g
  have hexp := V3_expand hg
  have hΞ := Xi_one_lt hg hgdom
  have hg3 : 0 < g ^ 3 := pow_pos hg 3
  have hcmp :
      (3 / 4) * g ^ 2 + g ^ 3 + g ^ 3 * Xi g 1
        < (3 / 4) * g ^ 2 + (7 / 4) * g ^ 3 := by
    nlinarith [hΞ, hg3]
  have hNB : 3 + NBdef g = 3 + (3 / 4) * g ^ 2 + (7 / 4) * g ^ 3 := by
    simp only [NBdef]; ring
  have : head g (1 + V3.u g) + tail g 1 ≤
      3 + (3 / 2) * V3.u g - (3 / 8) * (V3.u g) ^ 2 + (3 / 16) * (V3.u g) ^ 3
        - (3 * g ^ 2) / (4 * ((1 + V3.u g) * √(1 + V3.u g)))
        + (3 / 8) * g ^ 3 := by
    linarith [hhead, htail]
  have : head g (1 + V3.u g) + tail g 1 - 3 ≤
      (3 / 4) * g ^ 2 + g ^ 3 + g ^ 3 * Xi g 1 := by
    linarith [this, hexp]
  linarith [this, hcmp, hNB]

/-- Theorem D + V3: if `1 ≤ a ≤ 1+u` then `Σ ≤ 3+N_B`. -/
theorem Sigma_le_three_add_NB {g a ψ : ℝ}
    (hg : 0 < g) (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)))
    (ha : 0 < a) (ha1 : (1 : ℝ) ≤ a) (hau : a ≤ 1 + V3.u g)
    (hga : 2 * g ≤ a) :
    TheoremD.Sigma (2 * g) a ψ ≤ 3 + NBdef g := by
  have hg0 : 0 ≤ g := le_of_lt hg
  have hD := theorem_D_le_head_tail (ψ := ψ) ha hg0 hga
  have hc : Real.cos (3 * ψ) ≤ 1 := Real.cos_le_one _
  have ht0 : 0 ≤ tail g a := by simp only [tail]; positivity
  have hcos : tail g a * Real.cos (3 * ψ) ≤ tail g a := by nlinarith [hc]
  have h1 : TheoremD.Sigma (2 * g) a ψ ≤ head g a + tail g a := by
    linarith [hD, hcos]
  have hhead := head_mono hg0 ha hau
  have htail := tail_anti hg0 (by norm_num : (0 : ℝ) < 1) ha1
  have h2 : head g a + tail g a ≤ head g (1 + V3.u g) + tail g 1 := by
    linarith [hhead, htail]
  exact le_trans h1 (le_trans h2 (head_tail_le_NB hg hgdom))

theorem two_rpow_two_thirds_lt :
    (2 : ℝ) ^ ((2 : ℝ) / 3) < (8 : ℝ) / 5 := by
  have h : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 < ((8 : ℝ) / 5) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h

theorem two_neg_two_thirds_lt :
    (2 : ℝ) ^ (-((2 : ℝ) / 3)) < (2 : ℝ) / 3 := by
  have h : ((2 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 < ((2 : ℝ) / 3) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h

theorem f_two_pow_le_one_add_u {g : ℝ} (hg : 0 ≤ g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    (2 : ℝ) ^ (-((2 : ℝ) / 3)) + g ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) ≤
      1 + V3.u g := by
  have h1u : 1 + V3.u g = 1 + g ^ 2 + (2 / 3) * g ^ 3 := by
    simp only [V3.u, V3.v]; ring
  rw [h1u]
  have hg2 : g ^ 2 ≤ (3 : ℝ) ^ (-((2 : ℝ) / 3)) := by
    have hpow : g ^ 2 ≤ ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 2 :=
      pow_le_pow_left₀ hg hgdom 2
    have hR : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 2 =
        (3 : ℝ) ^ (-((2 : ℝ) / 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [hR] at hpow
  have h3inv : (3 : ℝ) ^ (-((2 : ℝ) / 3)) < (1 : ℝ) / 2 := by
    have h : ((3 : ℝ) ^ (-((2 : ℝ) / 3))) ^ 3 < ((1 : ℝ) / 2) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h
  have hL : g ^ 2 * ((2 : ℝ) ^ ((2 : ℝ) / 3) - 1) < (3 : ℝ) / 10 := by
    have hcoef : (2 : ℝ) ^ ((2 : ℝ) / 3) - 1 < (3 : ℝ) / 5 := by
      linarith [two_rpow_two_thirds_lt]
    have hnn : 0 ≤ g ^ 2 := sq_nonneg _
    have hg2' : g ^ 2 < 1 / 2 := lt_of_le_of_lt hg2 h3inv
    nlinarith [hcoef, hnn, hg2']
  have hR : (1 : ℝ) / 3 < 1 - (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by
    linarith [two_neg_two_thirds_lt]
  have hcmp : (3 : ℝ) / 10 < (1 : ℝ) / 3 := by norm_num
  nlinarith [pow_nonneg hg 3, hL, hR, hcmp]

theorem rpow_neg_inv_two :
    ((2 : ℝ) ^ (-((2 : ℝ) / 3)))⁻¹ = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem f_xi_anti {g ξ₁ ξ₂ : ℝ} (_hg : 0 ≤ g) (hξ1 : 0 < ξ₁)
    (h12 : ξ₁ ≤ ξ₂) (h2g : ξ₂ < g) :
    ξ₂ + g ^ 2 / ξ₂ ≤ ξ₁ + g ^ 2 / ξ₁ := by
  have hξ2 : 0 < ξ₂ := lt_of_lt_of_le hξ1 h12
  have hdiff :
      (ξ₁ + g ^ 2 / ξ₁) - (ξ₂ + g ^ 2 / ξ₂)
        = (ξ₂ - ξ₁) * (g ^ 2 / (ξ₁ * ξ₂) - 1) := by
    field_simp [ne_of_gt hξ1, ne_of_gt hξ2]
    ring
  have hfac : 0 ≤ ξ₂ - ξ₁ := sub_nonneg.mpr h12
  have hprod : ξ₁ * ξ₂ < g ^ 2 := by
    have hξξ : ξ₁ * ξ₂ ≤ ξ₂ * ξ₂ :=
      mul_le_mul_of_nonneg_right h12 (le_of_lt hξ2)
    have hξ2g : ξ₂ * ξ₂ < g * g :=
      mul_lt_mul'' h2g h2g (le_of_lt hξ2) (le_of_lt hξ2)
    have : ξ₂ ^ 2 < g ^ 2 := by simpa [pow_two] using hξ2g
    exact lt_of_le_of_lt (by simpa [pow_two] using hξξ) this
  have hsec : 0 ≤ g ^ 2 / (ξ₁ * ξ₂) - 1 := by
    have hpos : 0 < ξ₁ * ξ₂ := mul_pos hξ1 hξ2
    exact sub_nonneg.mpr ((one_le_div hpos).mpr (le_of_lt hprod))
  linarith [hdiff, mul_nonneg hfac hsec]

theorem aOf_le_one_add_u {γ : ℂ} (hg0 : 0 < Complex.abs γ)
    (hgdom : Complex.abs γ ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    aOf (Pof γ) (Qof γ) ≤ 1 + V3.u (Complex.abs γ) := by
  have hg : 0 ≤ Complex.abs γ := le_of_lt hg0
  by_cases hξg : Complex.abs γ ≤ Complex.abs (Pof γ) ^ 2
  · exact le_trans (aOf_le_aBar γ hξg) (aBar_le_one_add_u hg0)
  · have hP := aOf_eq_xi_plus (Pof_ne_zero γ)
    have hξlo := xi_ge_two_pow γ
    have hξlt : Complex.abs (Pof γ) ^ 2 < Complex.abs γ := lt_of_not_ge hξg
    have hξpos : 0 < Complex.abs (Pof γ) ^ 2 :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((2 : ℝ) / 3))) hξlo
    have hanti := f_xi_anti hg (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-((2 : ℝ) / 3)))
      hξlo hξlt
    have hrew : Complex.abs γ ^ 2 / (2 : ℝ) ^ (-((2 : ℝ) / 3)) =
        Complex.abs γ ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [div_eq_mul_inv, rpow_neg_inv_two]
    have hbound := f_two_pow_le_one_add_u hg hgdom
    rw [hP]
    linarith [hanti, hrew, hbound]

theorem SigmaHat_le_three_add_NB {p : RealNorm} {φ : ℝ}
    (hPi : PiC p φ ≠ 0) (hg0 : 0 < gOf p φ)
    (hgdom : gOf p φ ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)))
    (ha1 : (1 : ℝ) ≤ aOf (Pφ p φ) (Qφ p φ)) :
    SigmaHat p φ ≤ 3 + NBdef (gOf p φ) := by
  have hsum := SigmaHat_eq_ThmD hPi
  have hrho := rho_eq_two_g p φ
  have ha : 0 < aOf (Pφ p φ) (Qφ p φ) := aOf_pos _
  have hau := aOf_le_one_add_u (γ := gamma p φ) (by simpa [gOf] using hg0)
    (by simpa [gOf] using hgdom)
  have hga : 2 * gOf p φ ≤ aOf (Pφ p φ) (Qφ p φ) := by
    simpa [Pφ, Qφ, gOf] using aOf_ge_two_g (gamma p φ)
  rw [hsum, hrho]
  simpa [Pφ, Qφ, gOf] using
    Sigma_le_three_add_NB hg0 hgdom ha ha1 (by simpa [Pφ, Qφ, gOf] using hau) hga

/-! ## `a ≥ 1` via the principal square root (zone B, `g < 1/2`) -/

theorem csqrt_abs (z : ℂ) :
    Complex.abs (csqrt z) = √(Complex.abs z) := by
  by_cases h : z = 0
  · simp [csqrt, h]
  · simp only [csqrt, h, ↓reduceIte]
    rw [Complex.abs_exp]
    have hpos : 0 < Complex.abs z := Complex.abs.pos h
    have hre : (Complex.log z / 2).re = Real.log (Complex.abs z) / 2 := by
      simp [div_eq_mul_inv, Complex.mul_re, Complex.log_re]
    rw [hre, div_eq_mul_inv, ← Real.rpow_def_of_pos hpos, Real.sqrt_eq_rpow]
    norm_num

theorem cos_half_arg {z : ℂ} (_hz : z ≠ 0) :
    Real.cos (z.arg / 2) = √((1 + Real.cos z.arg) / 2) := by
  have harg : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hle : |z.arg / 2| ≤ Real.pi / 2 := by
    have habs2 : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
    rw [abs_div, habs2]
    linarith [harg, Real.pi_pos]
  have hcos0 : 0 ≤ Real.cos (z.arg / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨neg_le_of_abs_le hle, le_of_abs_le hle⟩
  have hhalf : Real.cos (z.arg / 2) ^ 2 = (1 + Real.cos z.arg) / 2 := by
    have h := Real.cos_two_mul (z.arg / 2)
    have : 2 * (z.arg / 2) = z.arg := by ring
    rw [this] at h
    nlinarith [h]
  have hnn : 0 ≤ (1 + Real.cos z.arg) / 2 := by
    have : -1 ≤ Real.cos z.arg := Real.neg_one_le_cos _
    linarith
  apply (sq_eq_sq₀ hcos0 (sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hnn, hhalf]

theorem csqrt_re_eq (z : ℂ) :
    (csqrt z).re = √((Complex.abs z + z.re) / 2) := by
  by_cases h : z = 0
  · simp [csqrt, h]
  · have hpos : 0 < Complex.abs z := Complex.abs.pos h
    have him : (Complex.log z / 2).im = z.arg / 2 := by
      simp [div_eq_mul_inv, Complex.mul_im, Complex.log_im]
    have hre : (Complex.log z / 2).re = Real.log (Complex.abs z) / 2 := by
      simp [div_eq_mul_inv, Complex.mul_re, Complex.log_re]
    have hexp : Real.exp ((Complex.log z / 2).re) = √(Complex.abs z) := by
      rw [hre, div_eq_mul_inv, ← Real.rpow_def_of_pos hpos, Real.sqrt_eq_rpow]
      norm_num
    simp only [csqrt, h, ↓reduceIte, Complex.exp_re, him, hexp, cos_half_arg h,
      Complex.cos_arg h]
    have hden : Complex.abs z ≠ 0 := ne_of_gt hpos
    have hnn : 0 ≤ Complex.abs z := le_of_lt hpos
    have hsum : 0 ≤ Complex.abs z + z.re := by
      have := Complex.abs_re_le_abs z
      linarith [neg_le_abs z.re, this]
    calc
      √(Complex.abs z) * √((1 + z.re / Complex.abs z) / 2)
          = √(Complex.abs z * ((1 + z.re / Complex.abs z) / 2)) := by
            rw [Real.sqrt_mul hnn]
      _ = √((Complex.abs z + z.re) / 2) := by
            congr 1
            field_simp [hden]
            ring

theorem disc_re_ge {γ : ℂ} :
    1 - 4 * Complex.abs γ ^ 3 ≤ (1 - 4 * γ ^ 3).re := by
  have hre : (1 - 4 * γ ^ 3).re = 1 - 4 * (γ ^ 3).re := by
    simp [sub_re, Complex.one_re, Complex.mul_re]
  have hle : (γ ^ 3).re ≤ Complex.abs γ ^ 3 := by
    have := Complex.re_le_abs (γ ^ 3)
    rwa [map_pow] at this
  rw [hre]
  linarith [hle]

theorem discRoot_re_ge_sqrt {γ : ℂ}
    (h : 4 * Complex.abs γ ^ 3 ≤ 1) :
    √(1 - 4 * Complex.abs γ ^ 3) ≤ (discRoot γ).re := by
  have hz : 0 ≤ 1 - 4 * Complex.abs γ ^ 3 := sub_nonneg.mpr h
  have hre0 : 0 ≤ (1 - 4 * γ ^ 3).re := le_trans hz (disc_re_ge (γ := γ))
  have habs : Complex.abs (1 - 4 * γ ^ 3) ≥ (1 - 4 * γ ^ 3).re :=
    le_trans (le_abs_self _) (Complex.abs_re_le_abs _)
  have hsum : 2 * (1 - 4 * Complex.abs γ ^ 3) ≤
      Complex.abs (1 - 4 * γ ^ 3) + (1 - 4 * γ ^ 3).re := by
    linarith [disc_re_ge (γ := γ), habs]
  have hcs : (discRoot γ).re =
      √((Complex.abs (1 - 4 * γ ^ 3) + (1 - 4 * γ ^ 3).re) / 2) := by
    simp only [discRoot, csqrt_re_eq]
  rw [hcs]
  have hnn : 0 ≤ (Complex.abs (1 - 4 * γ ^ 3) + (1 - 4 * γ ^ 3).re) / 2 := by
    have : 0 ≤ Complex.abs (1 - 4 * γ ^ 3) := Complex.abs.nonneg _
    linarith [hre0]
  have : 1 - 4 * Complex.abs γ ^ 3 ≤
      (Complex.abs (1 - 4 * γ ^ 3) + (1 - 4 * γ ^ 3).re) / 2 := by
    linarith [hsum]
  exact Real.sqrt_le_sqrt this

noncomputable def pPlusReal (g : ℝ) : ℝ :=
  (1 + √(1 - 4 * g ^ 3)) / 2

noncomputable def pMinusReal (g : ℝ) : ℝ :=
  (1 - √(1 - 4 * g ^ 3)) / 2

theorem pPlus_pos {g : ℝ} (_h : 4 * g ^ 3 ≤ 1) : 0 < pPlusReal g := by
  have : 0 ≤ √(1 - 4 * g ^ 3) := sqrt_nonneg _
  simp only [pPlusReal]
  linarith

theorem pMinus_nonneg {g : ℝ} (hg : 0 ≤ g) (_h : 4 * g ^ 3 ≤ 1) :
    0 ≤ pMinusReal g := by
  have hle : √(1 - 4 * g ^ 3) ≤ 1 := by
    have hnn : 0 ≤ 4 * g ^ 3 := by positivity
    have : √(1 - 4 * g ^ 3) ≤ √(1 : ℝ) := Real.sqrt_le_sqrt (by linarith [hnn])
    simpa [Real.sqrt_one] using this
  simp only [pMinusReal]
  linarith [hle]

theorem pPlus_add_pMinus (g : ℝ) : pPlusReal g + pMinusReal g = 1 := by
  simp only [pPlusReal, pMinusReal]; ring

theorem pPlus_mul_pMinus {g : ℝ} (h : 4 * g ^ 3 ≤ 1) :
    pPlusReal g * pMinusReal g = g ^ 3 := by
  have hnn : 0 ≤ 1 - 4 * g ^ 3 := sub_nonneg.mpr h
  simp only [pPlusReal, pMinusReal]
  have : ((1 : ℝ) + √(1 - 4 * g ^ 3)) * (1 - √(1 - 4 * g ^ 3)) =
      1 - (√(1 - 4 * g ^ 3)) ^ 2 := by ring
  rw [div_mul_div_comm, this, Real.sq_sqrt hnn]
  ring

theorem rpow_two_thirds_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsum : x + y = 1) :
    (1 : ℝ) ≤ x ^ ((2 : ℝ) / 3) + y ^ ((2 : ℝ) / 3) := by
  set a := x ^ ((1 : ℝ) / 3) with ha
  set b := y ^ ((1 : ℝ) / 3) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hx _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hy _
  have ha3 : a ^ 3 = x := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hb3 : b ^ 3 = y := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have ha2 : a ^ 2 = x ^ ((2 : ℝ) / 3) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hb2 : b ^ 2 = y ^ ((2 : ℝ) / 3) := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hx1 : x ≤ 1 := by linarith [hy, hsum]
  have hy1 : y ≤ 1 := by linarith [hx, hsum]
  have ha1 : a ≤ 1 := by
    have : a ^ 3 ≤ (1 : ℝ) ^ 3 := by
      rw [ha3]; simpa using hx1
    exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by norm_num) this
  have hb1 : b ≤ 1 := by
    have : b ^ 3 ≤ (1 : ℝ) ^ 3 := by
      rw [hb3]; simpa using hy1
    exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by norm_num) this
  have hid : a ^ 2 + b ^ 2 - a ^ 3 - b ^ 3 = a ^ 2 * (1 - a) + b ^ 2 * (1 - b) := by
    ring
  have hnn : 0 ≤ a ^ 2 * (1 - a) + b ^ 2 * (1 - b) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ha1))
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hb1))
  linarith [hid, ha2, hb2, ha3, hb3, hsum, hnn]

theorem abs_P_ge_pPlus {γ : ℂ} (h : 4 * Complex.abs γ ^ 3 ≤ 1) :
    pPlusReal (Complex.abs γ) ≤ Complex.abs (Pof γ) ^ 3 := by
  have hP := abs_P_pow_three γ
  have hΔ := discRoot_re_ge_sqrt h
  have h1 := abs_one_add_re γ
  have : (1 + √(1 - 4 * Complex.abs γ ^ 3)) / 2 ≤
      Complex.abs (1 + discRoot γ) / 2 := by linarith [hΔ, h1]
  simpa [hP, pPlusReal] using this

theorem xi_ge_pPlus {γ : ℂ} (h : 4 * Complex.abs γ ^ 3 ≤ 1) :
    pPlusReal (Complex.abs γ) ^ ((2 : ℝ) / 3) ≤ Complex.abs (Pof γ) ^ 2 := by
  have hP0 : 0 ≤ Complex.abs (Pof γ) := Complex.abs.nonneg _
  have hp := pPlus_pos (g := Complex.abs γ) h
  have hle := abs_P_ge_pPlus h
  have hpow := Real.rpow_le_rpow (le_of_lt hp) hle (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hR : (Complex.abs (Pof γ) ^ 3) ^ ((2 : ℝ) / 3) =
      Complex.abs (Pof γ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0]
    norm_num
  rwa [hR] at hpow

theorem pPlus_rpow_ge_g {g : ℝ} (hg : 0 ≤ g) (h : 4 * g ^ 3 ≤ 1) :
    g ≤ pPlusReal g ^ ((2 : ℝ) / 3) := by
  have hp := pPlus_pos (g := g) h
  -- equivalent to g^{3/2} ≤ pPlus, i.e. 2 g^{3/2} ≤ 1 + √(1-4g³)
  have ht : g ^ ((3 : ℝ) / 2) ≤ (1 : ℝ) / 2 := by
    have hcube : g ^ 3 ≤ (1 : ℝ) / 4 := by linarith [h]
    have hpow :=
      Real.rpow_le_rpow (pow_nonneg hg 3) hcube (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hL : (g ^ 3) ^ ((1 : ℝ) / 2) = g ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg]; norm_num
    have hR : ((1 : ℝ) / 4) ^ ((1 : ℝ) / 2) = (1 : ℝ) / 2 := by
      rw [← Real.sqrt_eq_rpow]
      have : ((1 : ℝ) / 4) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rwa [hL, hR] at hpow
  have : 2 * g ^ ((3 : ℝ) / 2) ≤ 1 := by linarith [ht]
  -- 2t ≤ 1 ⇒ 2t − 1 ≤ 0 ≤ √(1-4g³)
  have hsqrt0 : 0 ≤ √(1 - 4 * g ^ 3) := sqrt_nonneg _
  have hcmp : 2 * g ^ ((3 : ℝ) / 2) ≤ 1 + √(1 - 4 * g ^ 3) := by linarith
  have hP : g ^ ((3 : ℝ) / 2) ≤ pPlusReal g := by
    simp only [pPlusReal]
    linarith [hcmp]
  have := Real.rpow_le_rpow (by positivity) hP (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hL : (g ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = g := by
    rw [← Real.rpow_mul hg]; norm_num
  have hR : (pPlusReal g) ^ ((2 : ℝ) / 3) = pPlusReal g ^ ((2 : ℝ) / 3) := rfl
  rwa [hL] at this

theorem aOf_ge_one_of_disc {γ : ℂ} (h : 4 * Complex.abs γ ^ 3 ≤ 1) :
    (1 : ℝ) ≤ aOf (Pof γ) (Qof γ) := by
  have hg : 0 ≤ Complex.abs γ := Complex.abs.nonneg _
  have hP := aOf_eq_xi_plus (Pof_ne_zero γ)
  have hξ := xi_ge_pPlus h
  have hξg := pPlus_rpow_ge_g hg h
  have hp := pPlus_pos (g := Complex.abs γ) h
  have hξpos : 0 < pPlusReal (Complex.abs γ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hp _
  have hmono := f_xi_mono hg hξpos hξg hξ
  have hmn := pMinus_nonneg hg h
  have hprod := pPlus_mul_pMinus (g := Complex.abs γ) h
  have hquot :
      Complex.abs γ ^ 2 / (pPlusReal (Complex.abs γ) ^ ((2 : ℝ) / 3)) =
        pMinusReal (Complex.abs γ) ^ ((2 : ℝ) / 3) := by
    have hne : pPlusReal (Complex.abs γ) ^ ((2 : ℝ) / 3) ≠ 0 := ne_of_gt hξpos
    have hcube : (Complex.abs γ ^ 3) ^ ((2 : ℝ) / 3) = Complex.abs γ ^ 2 := by
      rw [← Real.rpow_natCast (Complex.abs γ) 3, ← Real.rpow_mul hg]
      norm_num
    have hg2 : Complex.abs γ ^ 2 =
        (pPlusReal (Complex.abs γ) * pMinusReal (Complex.abs γ)) ^ ((2 : ℝ) / 3) := by
      rw [hprod, hcube]
    have hmul :
        (pPlusReal (Complex.abs γ) * pMinusReal (Complex.abs γ)) ^ ((2 : ℝ) / 3) =
          pPlusReal (Complex.abs γ) ^ ((2 : ℝ) / 3) *
            pMinusReal (Complex.abs γ) ^ ((2 : ℝ) / 3) :=
      Real.mul_rpow (le_of_lt hp) hmn
    rw [hg2, hmul]
    field_simp [hne]
  have hsum := rpow_two_thirds_add (le_of_lt hp) hmn (pPlus_add_pMinus _)
  rw [hP]
  linarith [hmono, hquot, hsum]

theorem aOf_ge_one (γ : ℂ) : (1 : ℝ) ≤ aOf (Pof γ) (Qof γ) := by
  by_cases hg : (1 : ℝ) / 2 ≤ Complex.abs γ
  · exact aOf_ge_one_of_half hg
  · have hg0 : Complex.abs γ < 1 / 2 := lt_of_not_ge hg
    have hgabs : 0 ≤ Complex.abs γ := Complex.abs.nonneg _
    have hg3 : Complex.abs γ ^ 3 < (1 / 2) ^ 3 :=
      pow_lt_pow_left₀ hg0 hgabs (by norm_num : (3 : ℕ) ≠ 0)
    have : 4 * Complex.abs γ ^ 3 < 1 / 2 := by
      have : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
      nlinarith [hg3]
    exact aOf_ge_one_of_disc (le_of_lt (by linarith))

theorem SigmaHat_ge_three {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    (3 : ℝ) ≤ SigmaHat p φ := by
  have hsum := SigmaHat_eq_sum_xj' hPi
  obtain ⟨hx0, hx1, hx2⟩ := xj_abs_pos (gamma p φ)
  have hprod := prod_abs_xj (gamma p φ)
  rw [hsum]
  simpa [Pφ, Qφ] using
    sum_ge_three_of_mul_one hx0 hx1 hx2 hprod

theorem SigmaHat_le_three_add_NB' {p : RealNorm} {φ : ℝ}
    (hPi : PiC p φ ≠ 0) (hg0 : 0 < gOf p φ)
    (hgdom : gOf p φ ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    SigmaHat p φ ≤ 3 + NBdef (gOf p φ) :=
  SigmaHat_le_three_add_NB hPi hg0 hgdom
    (by simpa [Pφ, Qφ] using aOf_ge_one (gamma p φ))

theorem zOf_le_three_quarters_iff {g : ℝ} (hg : 0 < g) :
    zOf g ≤ (3 : ℝ) / 4 ↔ (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g := by
  have hden : 0 < 4 * g ^ 3 := mul_pos (by norm_num) (pow_pos hg 3)
  have hiff : zOf g ≤ (3 : ℝ) / 4 ↔ (1 : ℝ) / 3 ≤ g ^ 3 := by
    simp only [zOf]
    constructor
    · intro h
      have := (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)).mp h
      -- 1 * 4 ≤ (3/4) wait: a/b ≤ c/d → a*d ≤ b*c
      -- 1 * 4 ≤ 4g³ * (3/4) ? 
      nlinarith
    · intro h
      have : 4 ≤ 12 * g ^ 3 := by nlinarith
      exact (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)).mpr (by nlinarith)
  have h3 : (0 : ℝ) < 3 := by norm_num
  constructor
  · intro hz
    have hg3 : (1 : ℝ) / 3 ≤ g ^ 3 := hiff.mp hz
    have : (3 : ℝ) ^ (-(1 : ℝ)) ≤ g ^ 3 := by
      rwa [Real.rpow_neg h3.le, Real.rpow_one, inv_eq_one_div]
    have hpow := Real.rpow_le_rpow (by positivity) this (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hL : ((3 : ℝ) ^ (-(1 : ℝ))) ^ ((1 : ℝ) / 3) = (3 : ℝ) ^ (-((1 : ℝ) / 3)) := by
      rw [← Real.rpow_mul (le_of_lt h3)]; norm_num
    have hR : (g ^ 3) ^ ((1 : ℝ) / 3) = g := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hg)]; norm_num
    rwa [hL, hR] at hpow
  · intro hg3
    apply hiff.mpr
    have hpow := Real.rpow_le_rpow (by positivity) hg3 (by norm_num : (0 : ℝ) ≤ 3)
    have hL : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ (3 : ℝ) = (3 : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_mul (le_of_lt h3)]; norm_num
    have hR : g ^ (3 : ℝ) = g ^ 3 := Real.rpow_natCast g 3
    have : (3 : ℝ) ^ (-(1 : ℝ)) ≤ g ^ 3 := by rwa [hL, hR] at hpow
    rwa [Real.rpow_neg h3.le, Real.rpow_one, inv_eq_one_div] at this

theorem gOf_pos_of {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : PiC p φ ≠ 0) : 0 < gOf p φ := by
  have hg := gOf_eq hPi
  have hA : 0 < cardanoA p := by
    simp only [cardanoA]
    positivity
  have hden : 0 < 3 * PiAbs p φ ^ ((1 : ℝ) / 3) := by
    have hPi0 := PiAbs_pos_of_PiC hPi
    positivity
  rw [hg]
  exact div_pos hA hden

/-- Pointwise defect bound: `dint ≤ Φ(z) / (3 κ^{2/3})`. -/
theorem dint_le_Phi {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : PiC p φ ≠ 0) :
    dint p φ ≤
      (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * Phi (zOf (gOf p φ)) := by
  have hPi0 := PiAbs_pos_of_PiC hPi
  have hg0 := gOf_pos_of hpκ hPi
  have hscale := dint_eq_scale hPi0
  have hgΩ := gOf_eq_Omega hpκ hPi
  have hgint := gint_eq_Omega_scale hpκ hPi0
  have hSig := SigmaHat_ge_three hPi
  have hrew : gint p φ = p.κ ^ (-((2 : ℝ) / 3)) * gOf p φ := by
    rw [hgint, hgΩ]
  have hform : dint p φ =
      ((SigmaHat p φ - 3) / 3) * (p.κ ^ (-((2 : ℝ) / 3)) * gOf p φ) := by
    rw [hscale, hrew]
  rw [hform]
  have hmul :
      ((SigmaHat p φ - 3) / 3) * (p.κ ^ (-((2 : ℝ) / 3)) * gOf p φ) =
        (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * ((SigmaHat p φ - 3) * gOf p φ) := by
    ring
  rw [hmul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hA : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ gOf p φ
  · have hSigA := SigmaHat_le_NA hPi hA
    have hNA := NA_to_PhiA hg0
    have hz : zOf (gOf p φ) ≤ (3 : ℝ) / 4 := (zOf_le_three_quarters_iff hg0).mpr hA
    have hPhi : Phi (zOf (gOf p φ)) = PhiA (zOf (gOf p φ)) := if_pos hz
    have hnn : 0 ≤ gOf p φ := le_of_lt hg0
    have : (SigmaHat p φ - 3) * gOf p φ ≤ (NA (gOf p φ) - 3) * gOf p φ :=
      mul_le_mul_of_nonneg_right (by linarith [hSigA]) hnn
    linarith [this, hNA, hPhi, hSig]
  · have hB : gOf p φ ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)) := le_of_not_ge hA
    have hSigB := SigmaHat_le_three_add_NB' hPi hg0 hB
    have hNB := NB_to_PhiB hg0
    have hz : ¬ zOf (gOf p φ) ≤ (3 : ℝ) / 4 := by
      rw [zOf_le_three_quarters_iff hg0]; exact hA
    have hPhi : Phi (zOf (gOf p φ)) = PhiB (zOf (gOf p φ)) := if_neg hz
    have hnn : 0 ≤ gOf p φ := le_of_lt hg0
    have : (SigmaHat p φ - 3) * gOf p φ ≤ NBdef (gOf p φ) * gOf p φ :=
      mul_le_mul_of_nonneg_right (by linarith [hSigB]) hnn
    linarith [this, hNB, hPhi, hSig]

end LeanEhpD3.CoareaMaj
