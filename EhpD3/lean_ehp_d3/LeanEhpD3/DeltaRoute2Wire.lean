import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound
import LeanEhpD3.GammaBeta
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaIdent
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.DeltaRoute2
import LeanEhpD3.DeltaRoute2Lambda
import LeanEhpD3.DeltaRoute2Close
import LeanEhpD3.DeltaRoute2Gap
import LeanEhpD3.DeltaRoute2Mono

/-!
# Route 2 wiring — `Υ`, `Λ`, `gapFlat`, `thr₂`

Identifies `Υ(0)` with `B16`, splits `Υ(ε) = Λ(ε)+Λ(1-ε)`, compares to `Λ♯`,
and closes the Route-2 threshold on `[1/5,1/2]`.
-/

set_option maxHeartbeats 800000

namespace LeanEhpD3.DeltaRoute2

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.Coarea LeanEhpD3.CoareaIdent
open LeanEhpD3.DeltaPrime LeanEhpD3.DeltaRoute1
open LeanEhpD3.BetaBound LeanEhpD3.GammaBeta

/-! ## `Υ(0) = B16` via half-interval split + reflection -/

theorem ups0_eq_betaRefl {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    upsilonIntegrand 0 x = betaFun16Refl x := by
  rw [CoareaIdent.ups0_eq hx0 hx1]
  simp only [betaFun16Refl]
  ring

theorem ups0_at_zero : upsilonIntegrand 0 0 = 0 := by
  simp only [upsilonIntegrand, sub_zero, abs_zero, sub_self, mul_zero]
  norm_num

theorem betaFun16Refl_at_zero : betaFun16Refl 0 = 0 := by
  simp only [betaFun16Refl, sub_self, one_pow, mul_zero]
  norm_num

theorem betaFun16_at_zero : betaFun16 0 = 0 := by
  simp only [betaFun16, sub_self, one_pow, mul_zero]
  norm_num

theorem ups0_at_one : upsilonIntegrand 0 1 = 0 := by
  simp only [upsilonIntegrand, sub_self, abs_zero, one_mul, mul_zero, sub_self]
  norm_num

theorem betaFun16Refl_at_one : betaFun16Refl 1 = 0 := by
  simp only [betaFun16Refl, sub_self, zero_rpow (by norm_num : (-(5 : ℝ) / 6) ≠ 0), mul_zero]
  norm_num

theorem ups0_eq_betaRefl_Icc01 :
    EqOn (upsilonIntegrand 0) betaFun16Refl (uIcc (0 : ℝ) 1) := by
  intro x hx
  have hxI : x ∈ Icc (0 : ℝ) 1 := by
    rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  rcases eq_or_lt_of_le hxI.1 with hx0 | hx0
  · subst hx0
    rw [ups0_at_zero, betaFun16Refl_at_zero]
  · rcases eq_or_lt_of_le hxI.2 with hx1 | hx1
    · subst hx1
      rw [ups0_at_one, betaFun16Refl_at_one]
    · exact ups0_eq_betaRefl hx0 hx1

theorem integral_ups0_eq_integral_betaRefl :
    (∫ x in (0 : ℝ)..1, upsilonIntegrand 0 x) =
      ∫ x in (0 : ℝ)..1, betaFun16Refl x := by
  exact intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 1)
    (f := upsilonIntegrand 0) (g := betaFun16Refl) ups0_eq_betaRefl_Icc01

theorem integral_betaRefl_eq_B16 :
    (∫ x in (0 : ℝ)..1, betaFun16Refl x) = B16 := by
  dsimp [B16]
  have h := intervalIntegral.integral_comp_sub_left betaFun16Refl 1 (a := 0) (b := 1)
  rw [reflect_betaFun16] at h
  norm_num at h
  exact h.symm

theorem Upsilon0_eq_B16 : Upsilon 0 = B16 := by
  simp only [Upsilon]
  rw [integral_ups0_eq_integral_betaRefl, integral_betaRefl_eq_B16]

/-! ## Pointwise links `Λ` ↔ `Υ` -/

theorem lambda_eq_ups_left {ε x : ℝ} (hx0 : 0 < x) (hxε : x ≤ ε) (hx1 : x < 1) :
    lambdaIntegrand ε x = upsilonIntegrand ε x := by
  have habs : |x - ε| = ε - x := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxε), neg_sub]
  have h1 : 0 < 1 - x := by linarith
  have hprod : (x * (1 - x)) ^ (-((1 : ℝ) / 2)) =
      x ^ (-((1 : ℝ) / 2)) * (1 - x) ^ (-((1 : ℝ) / 2)) :=
    mul_rpow hx0.le h1.le
  simp only [lambdaIntegrand, upsilonIntegrand, habs, hprod]
  ring

theorem lambda_eq_ups_right_subst {ε y : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 - ε)
    (hε : 0 < ε) (_hε1 : ε < 1) :
    lambdaIntegrand (1 - ε) y = upsilonIntegrand ε (1 - y) := by
  have h1y : 0 < 1 - y := by linarith [hy, hε]
  have habs : |1 - y - ε| = (1 - ε) - y := by
    have hle : y ≤ 1 - ε := hy
    rw [show 1 - y - ε = (1 - ε) - y by ring,
      abs_of_nonneg (sub_nonneg.mpr hle)]
  have hprod : ((1 - y) * y) ^ (-((1 : ℝ) / 2)) =
      (1 - y) ^ (-((1 : ℝ) / 2)) * y ^ (-((1 : ℝ) / 2)) :=
    mul_rpow h1y.le hy0.le
  simp only [lambdaIntegrand, upsilonIntegrand, habs]
  rw [show (1 - y) * (1 - (1 - y)) = (1 - y) * y from by ring, hprod]
  ring

/-! ## Split `Υ(ε) = Λ(ε) + Λ(1-ε)` -/

theorem Upsilon_eq_Lambda_sum_route2 {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    Upsilon ε = Lambda ε + Lambda (1 - ε) := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hsplit :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_upsε_left hε hεw).trans (intervalIntegrable_upsε_midL hε hεw))
      ((intervalIntegrable_upsε_midR hε hεw).trans
        (intervalIntegrable_upsε_right hε hεw))).symm
  simp only [Upsilon, Lambda]
  rw [hsplit]
  have hleft :
      (∫ x in (0 : ℝ)..ε, upsilonIntegrand ε x) = ∫ x in (0 : ℝ)..ε, lambdaIntegrand ε x := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) ε := by
      rwa [uIcc_of_le hε.le] at hx
    rcases eq_or_lt_of_le hxI.1 with hx0 | hx0
    · subst hx0
      simp [upsilonIntegrand, lambdaIntegrand, sub_self,
        Real.zero_rpow (by norm_num : (-((1 : ℝ) / 3)) ≠ 0),
        Real.zero_rpow (by norm_num : (-((1 : ℝ) / 2)) ≠ 0)]
    · exact (lambda_eq_ups_left hx0 hxI.2 (lt_of_le_of_lt hxI.2 hε1)).symm
  have hcomp :
      (∫ x in ε..1, upsilonIntegrand ε x) =
        ∫ y in (0 : ℝ)..(1 - ε), upsilonIntegrand ε (1 - y) := by
    have h := intervalIntegral.integral_comp_sub_left (upsilonIntegrand ε) 1
      (a := 0) (b := 1 - ε)
    rw [sub_zero, sub_sub_self] at h
    exact h.symm
  have hright :
      (∫ y in (0 : ℝ)..(1 - ε), upsilonIntegrand ε (1 - y)) =
        ∫ y in (0 : ℝ)..(1 - ε), lambdaIntegrand (1 - ε) y := by
    refine intervalIntegral.integral_congr ?_
    intro y hy
    have hyI : y ∈ Icc (0 : ℝ) (1 - ε) := by
      rwa [uIcc_of_le (by linarith [hε])] at hy
    rcases eq_or_lt_of_le hyI.1 with hy0 | hy0
    · subst hy0
      simp [upsilonIntegrand, lambdaIntegrand, sub_self,
        Real.zero_rpow (by norm_num : (-((1 : ℝ) / 2)) ≠ 0),
        Real.zero_rpow (by norm_num : (-((1 : ℝ) / 3)) ≠ 0)]
    · exact (lambda_eq_ups_right_subst hy0 hyI.2 hε hε1).symm
  rw [hleft, hcomp, hright]

theorem Upsilon_le_LambdaSharp_sum {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    Upsilon ε ≤ LambdaSharp ε + LambdaSharp (1 - ε) := by
  have hε1 : ε < 1 := lt_of_le_of_lt hεw (by norm_num)
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rw [Upsilon_eq_Lambda_sum_route2 hε hεw]
  linarith [Lambda_le_LambdaSharp_uncond hε hε1,
    Lambda_le_LambdaSharp_uncond h1ε (by linarith [hεw])]

/-! ## Gain comparison -/

noncomputable def DeltaGUps (ε : ℝ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * (Upsilon 0 - Upsilon ε)

theorem DeltaGUps_eq_DeltaG {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    DeltaGUps ε = DeltaG ε (Mfun ε) := by
  unfold DeltaGUps DeltaG
  rw [Upsilon_diff_eq_M hε hεw]
  ring

theorem DeltaG_ge_DeltaGFlat {ε : ℝ} (hε : 0 < ε) (hεw : ε ≤ 1 / 2) :
    DeltaGFlat B16 ε ≤ DeltaG ε (Mfun ε) := by
  unfold DeltaGFlat DeltaG
  have hM := Upsilon_diff_eq_M hε hεw
  have hU := Upsilon_le_LambdaSharp_sum hε hεw
  have h0 := Upsilon0_eq_B16
  have hgap : gapFlat B16 ε ≤ Upsilon 0 - Upsilon ε := by
    rw [show Upsilon 0 = B16 from h0]
    unfold gapFlat
    linarith [hU]
  calc (2 : ℝ) ^ ((1 : ℝ) / 3) * gapFlat B16 ε
      ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * (Upsilon 0 - Upsilon ε) :=
        mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * ε ^ ((1 : ℝ) / 6) * Mfun ε := by rw [hM]; ring

/-! ## Route-2 gap and threshold (cut + conditional packaging) -/

theorem gapFlat_eq_sub_sum (B0 ε : ℝ) :
    gapFlat B0 ε = B0 - LambdaSharpSum ε := by
  unfold gapFlat LambdaSharpSum
  ring

theorem gapFlat_route2_ge {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (41 : ℝ) / 25 ≤ gapFlat B16 ε := by
  rw [gapFlat_eq_sub_sum]
  have hmaj := Lam_maj_gap_arith
  have hB0 := B16_ge
  linarith [LambdaSharpSum_le_Lammaj_uncond hε0 hε1, hmaj, hB0]

theorem thr2_route2_of_gap {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hgap : (41 : ℝ) / 25 ≤ gapFlat B16 ε) :
    (19 : ℝ) / 5 < thr2 ε (DeltaG ε (Mfun ε)) := by
  have hε : 0 < ε := by linarith
  have hΔ := DeltaG_ge_DeltaGFlat hε hε1
  exact thr2_gt_nineteen_fifths hε0 hε1 hgap hΔ

/-- Unconditional threshold at the cut `ε = 1/5`. -/
theorem Route2_of_eps_fifth :
    (19 : ℝ) / 5 < thr2 ((1 : ℝ) / 5) (DeltaG ((1 : ℝ) / 5) (Mfun ((1 : ℝ) / 5))) := by
  have hε : 0 < (1 : ℝ) / 5 := by norm_num
  have hgap := gapFlat_fifth_ge_B16
  exact thr2_route2_of_gap (by norm_num) (by norm_num) hgap

/-- Route-2 threshold on `[1/5,1/2]`. -/
theorem Route2_of_eps {ε : ℝ} (hε0 : (1 : ℝ) / 5 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (19 : ℝ) / 5 < thr2 ε (DeltaG ε (Mfun ε)) :=
  thr2_route2_of_gap hε0 hε1 (gapFlat_route2_ge hε0 hε1)

end LeanEhpD3.DeltaRoute2
