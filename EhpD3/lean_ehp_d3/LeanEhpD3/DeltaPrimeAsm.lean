import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.DeltaPrimeClose
import LeanEhpD3.DeltaPrimeId
import LeanEhpD3.GammaBeta
import LeanEhpD3.BetaBound
import LeanEhpD3.DeltaPrime

/-!
# Assembly of `I₅₆ = −(2/5) J₅`, `I_tail = 2 Jₘ`, and `∫ N = B`
-/

namespace LeanEhpD3.DeltaPrimeAsm

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.DeltaPrimeClose LeanEhpD3.DeltaPrimeId
open LeanEhpD3.GammaBeta LeanEhpD3.BetaBound LeanEhpD3.DeltaPrime

theorem intervalIntegrable_I56_subset {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable I56Integrand volume a b :=
  intervalIntegrable_I56.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb) le_rfl

theorem I56_split {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    I56 = (∫ w in (0 : ℝ)..δ, I56Integrand w) + I56window δ η +
      ∫ w in (1 - η)..1, I56Integrand w := by
  have hδη : δ ≤ 1 - η := by linarith
  have h0 : IntervalIntegrable I56Integrand volume 0 δ :=
    intervalIntegrable_I56_subset (by linarith) (by linarith) hδ.le
  have h1 : IntervalIntegrable I56Integrand volume δ (1 - η) :=
    intervalIntegrable_I56_subset hδ.le (by linarith) hδη
  have h2 : IntervalIntegrable I56Integrand volume (1 - η) 1 :=
    intervalIntegrable_I56_subset (by linarith) le_rfl (by linarith)
  have hadd := integral_add_adjacent_intervals h0 h1
  have hadd' := integral_add_adjacent_intervals (h0.trans h1) h2
  simp only [I56, I56window]
  linarith

theorem abs_I56_left {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    |I56Integrand w| ≤ 2 * w ^ ((5 : ℝ) / 6) := by
  have hpow : 0 ≤ w ^ (-(1 : ℝ) / 6) := (Real.rpow_pos_of_pos hw0 _).le
  have habs : |I56Integrand w| = w ^ (-(1 : ℝ) / 6) * |gFun w| := by
    simp only [I56Integrand]
    rw [abs_mul, abs_of_nonneg hpow]
  have hg := gFun_abs_le_of_le_half hw0.le hw
  have hmul : w ^ (-(1 : ℝ) / 6) * |gFun w| ≤ w ^ (-(1 : ℝ) / 6) * (2 * w) :=
    mul_le_mul_of_nonneg_left hg hpow
  have hsum : -(1 : ℝ) / 6 + 1 = (5 : ℝ) / 6 := by ring
  have hwprod : w ^ (-(1 : ℝ) / 6) * w = w ^ ((5 : ℝ) / 6) := by
    nth_rw 2 [← Real.rpow_one w]
    rw [← Real.rpow_add hw0, hsum]
  rw [habs]
  nlinarith [hwprod]

theorem I56_left_remainder {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |∫ w in (0 : ℝ)..δ, I56Integrand w| ≤ 2 * δ ^ ((2 : ℝ) / 3) := by
  have hf := intervalIntegrable_I56_subset (by linarith) (by linarith) hδ.le
  have hb : IntervalIntegrable (fun w : ℝ => (2 : ℝ) * w ^ ((5 : ℝ) / 6)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
  have hmono :
      (∫ w in (0 : ℝ)..δ, |I56Integrand w|) ≤
        ∫ w in (0 : ℝ)..δ, (2 : ℝ) * w ^ ((5 : ℝ) / 6) :=
    intervalIntegral.integral_mono_on hδ.le hf.abs hb fun w hw => by
      rcases eq_or_lt_of_le hw.1 with h0 | h0
      · subst h0
        simp only [I56Integrand]
        have hz : (0 : ℝ) ^ (-(1 : ℝ) / 6) = 0 := Real.zero_rpow (by norm_num)
        have hz2 : (0 : ℝ) ^ ((5 : ℝ) / 6) = 0 := Real.zero_rpow (by norm_num)
        rw [hz, zero_mul, abs_zero, hz2, mul_zero]
      · exact abs_I56_left h0 (le_trans hw.2 hδ1)
  have habs :
      |∫ w in (0 : ℝ)..δ, I56Integrand w| ≤ ∫ w in (0 : ℝ)..δ, |I56Integrand w| :=
    abs_integral_le_integral_abs hδ.le
  have hmul :
      (∫ w in (0 : ℝ)..δ, (2 : ℝ) * w ^ ((5 : ℝ) / 6)) =
        2 * ∫ w in (0 : ℝ)..δ, w ^ ((5 : ℝ) / 6) :=
    intervalIntegral.integral_const_mul _ _
  have hr := integral_rpow (r := (5 : ℝ) / 6) (a := (0 : ℝ)) (b := δ)
    (Or.inl (by norm_num : (-1 : ℝ) < (5 : ℝ) / 6))
  have h0 : (0 : ℝ) ^ ((5 : ℝ) / 6 + 1) = 0 := by
    have : (5 : ℝ) / 6 + 1 = (11 : ℝ) / 6 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : (5 : ℝ) / 6 + 1 = (11 : ℝ) / 6 := by ring
  have hinter : (∫ w in (0 : ℝ)..δ, w ^ ((5 : ℝ) / 6)) = (6 / 11) * δ ^ ((11 : ℝ) / 6) := by
    rw [hr, h0, hden]
    have hne : (11 : ℝ) ≠ 0 := by norm_num
    field_simp
    ring
  have hle1 : (12 / 11) * δ ^ ((11 : ℝ) / 6) ≤ 2 * δ ^ ((2 : ℝ) / 3) := by
    have hexp : δ ^ ((11 : ℝ) / 6) ≤ δ ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hδ (by linarith : δ ≤ 1)
        (by norm_num : (2 : ℝ) / 3 ≤ (11 : ℝ) / 6)
    have hnn : 0 ≤ δ ^ ((11 : ℝ) / 6) := (Real.rpow_pos_of_pos hδ _).le
    nlinarith [hexp, hnn, Real.rpow_nonneg hδ.le ((2 : ℝ) / 3)]
  have : 2 * ((6 / 11) * δ ^ ((11 : ℝ) / 6)) = (12 / 11) * δ ^ ((11 : ℝ) / 6) := by ring
  linarith [habs, hmono, hmul, hinter, this, hle1]

theorem abs_I56_right {w : ℝ} (hw : (1 : ℝ) / 2 ≤ w) (hw1 : w < 1) :
    |I56Integrand w| ≤ 2 * (1 + (1 - w) ^ (-(1 : ℝ) / 3)) := by
  have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw
  have h1w : 0 < 1 - w := by linarith
  have hpow : 0 ≤ w ^ (-(1 : ℝ) / 6) := (Real.rpow_pos_of_pos hw0 _).le
  have hwle : w ^ (-(1 : ℝ) / 6) ≤ 2 := by
    have : w ^ (-(1 : ℝ) / 6) ≤ ((1 : ℝ) / 2) ^ (-(1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) hw (by norm_num)
    exact le_trans (this.trans_eq half_neg_sixth) two_sixth_le_two
  have hge : 1 ≤ (1 - w) ^ (-(1 : ℝ) / 3) := by
    have : (1 : ℝ) ^ (-(1 : ℝ) / 3) ≤ (1 - w) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_nonpos h1w (by linarith) (by norm_num)
    simpa [Real.one_rpow] using this
  have hg : |gFun w| = (1 - w) ^ (-(1 : ℝ) / 3) - 1 := by
    simp only [gFun]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
  have : |gFun w| ≤ 1 + (1 - w) ^ (-(1 : ℝ) / 3) := by
    rw [hg]; linarith
  simp only [I56Integrand]
  rw [abs_mul, abs_of_nonneg hpow]
  have : w ^ (-(1 : ℝ) / 6) * |gFun w| ≤ 2 * (1 + (1 - w) ^ (-(1 : ℝ) / 3)) :=
    mul_le_mul hwle this (abs_nonneg _) (by norm_num)
  exact this

theorem I56_right_remainder {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    |∫ w in (1 - η)..1, I56Integrand w| ≤ 2 * η + 3 * η ^ ((2 : ℝ) / 3) := by
  have hab : 1 - η ≤ 1 := by linarith
  have hf := intervalIntegrable_I56_subset (by linarith) le_rfl hab
  have hb : IntervalIntegrable
      (fun w : ℝ => (2 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3))) volume (1 - η) 1 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1 - η) 1 :=
      intervalIntegrable_const
    have hr := intervalIntegrable_one_sub_neg_third.mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl) le_rfl
    exact (h1.add hr).const_mul 2
  have hmono :
      (∫ w in (1 - η)..1, |I56Integrand w|) ≤
        ∫ w in (1 - η)..1, (2 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3)) := by
    refine intervalIntegral.integral_mono_on hab hf.abs hb fun w hw => ?_
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · rw [h1]
      simp only [I56Integrand, Real.one_rpow, gFun, sub_self,
        Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3) ≠ 0), sub_zero, mul_one,
        abs_one]
      have : (0 : ℝ) ≤ 2 * (1 + (0 : ℝ) ^ (-(1 : ℝ) / 3)) := by positivity
      nlinarith
    · exact abs_I56_right (le_trans (by linarith : (1 : ℝ) / 2 ≤ 1 - η) hw.1) h1
  have habs :
      |∫ w in (1 - η)..1, I56Integrand w| ≤ ∫ w in (1 - η)..1, |I56Integrand w| :=
    abs_integral_le_integral_abs hab
  have hmul :
      (∫ w in (1 - η)..1, (2 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3))) =
        2 * ((∫ w in (1 - η)..1, (1 : ℝ)) +
          ∫ w in (1 - η)..1, (1 - w) ^ (-(1 : ℝ) / 3)) := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1 - η) 1 :=
      intervalIntegrable_const
    have hr := intervalIntegrable_one_sub_neg_third.mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl) le_rfl
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 hr]
  have hone : (∫ w in (1 - η)..1, (1 : ℝ)) = η := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hinter := integral_one_sub_neg_third hη hη1
  have : 2 * (η + (3 / 2) * η ^ ((2 : ℝ) / 3)) = 2 * η + 3 * η ^ ((2 : ℝ) / 3) := by ring
  linarith [habs, hmono, hmul, hone, hinter, this]

theorem gFun_one_sub {η : ℝ} : gFun (1 - η) = 1 - η ^ (-(1 : ℝ) / 3) := by
  simp only [gFun, sub_sub_cancel]

theorem abs_gFun_one_sub {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    |gFun (1 - η)| ≤ η ^ (-(1 : ℝ) / 3) := by
  have hge : 1 ≤ η ^ (-(1 : ℝ) / 3) := by
    have : (1 : ℝ) ^ (-(1 : ℝ) / 3) ≤ η ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_nonpos hη hη1 (by norm_num)
    simpa [Real.one_rpow] using this
  rw [gFun_one_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
  linarith

theorem I56_window_error {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1)
    (hδ1 : δ ≤ 1 / 2) (hη1 : η ≤ 1 / 2) :
    |I56window δ η + ((2 : ℝ) / 5) * J5window δ η| ≤
      (12 / 5) * δ + (12 / 5) * η ^ ((2 : ℝ) / 3) + (12 / 5) * η := by
  have hid := I56_window_J5 hδ hη h
  have hE : I56window δ η + ((2 : ℝ) / 5) * J5window δ η =
      (6 / 5) * gFun δ * ((1 - η) ^ ((5 : ℝ) / 6) - δ ^ ((5 : ℝ) / 6)) -
        (6 / 5) * (1 - (1 - η) ^ ((5 : ℝ) / 6)) * (gFun (1 - η) - gFun δ) := by
    linarith [hid]
  have hgδ := gFun_abs_le_of_le_half hδ.le hδ1
  have hdiff1 : |(1 - η) ^ ((5 : ℝ) / 6) - δ ^ ((5 : ℝ) / 6)| ≤ 1 := by
    have ha : 0 ≤ (1 - η) ^ ((5 : ℝ) / 6) :=
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - η) _).le
    have hb : 0 ≤ δ ^ ((5 : ℝ) / 6) := (Real.rpow_pos_of_pos hδ _).le
    have ha1 : (1 - η) ^ ((5 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    have hb1 : δ ^ ((5 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one hδ.le (by linarith) (by norm_num)
    rw [abs_le]
    constructor
    · linarith
    · linarith
  have hE1 : |(6 / 5) * gFun δ * ((1 - η) ^ ((5 : ℝ) / 6) - δ ^ ((5 : ℝ) / 6))| ≤
      (12 / 5) * δ := by
    have h65 : (0 : ℝ) ≤ (6 : ℝ) / 5 := by norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg h65]
    have hmul1 : ((6 : ℝ) / 5) * |gFun δ| ≤ ((6 : ℝ) / 5) * (2 * δ) :=
      mul_le_mul_of_nonneg_left hgδ h65
    have hb : (0 : ℝ) ≤ ((6 : ℝ) / 5) * (2 * δ) :=
      mul_nonneg h65 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le)
    have hmul2 :
        ((6 : ℝ) / 5) * |gFun δ| * |(1 - η) ^ ((5 : ℝ) / 6) - δ ^ ((5 : ℝ) / 6)| ≤
          ((6 : ℝ) / 5) * (2 * δ) * 1 :=
      mul_le_mul hmul1 hdiff1 (abs_nonneg _) hb
    have hsimp : ((6 : ℝ) / 5) * (2 * δ) * 1 = (12 / 5) * δ := by ring
    linarith [hmul2, hsimp]
  have hη2 : 1 - (1 - η) ^ ((5 : ℝ) / 6) ≤ 2 * η := by
    have := one_sub_rpow_five_sixths_le (by linarith : (1 : ℝ) / 2 ≤ 1 - η)
      (by linarith : 1 - η < 1)
    simpa [sub_sub_cancel] using this
  have hη20 : 0 ≤ 1 - (1 - η) ^ ((5 : ℝ) / 6) := by
    have : (1 - η) ^ ((5 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
    linarith
  have hgg : |gFun (1 - η) - gFun δ| ≤ η ^ (-(1 : ℝ) / 3) + 1 := by
    have h1 := abs_gFun_one_sub hη (le_trans hη1 (by norm_num))
    have h2 : |gFun δ| ≤ 1 := le_trans hgδ (by linarith : 2 * δ ≤ 1)
    linarith [abs_sub (gFun (1 - η)) (gFun δ)]
  have hE2 : |(6 / 5) * (1 - (1 - η) ^ ((5 : ℝ) / 6)) * (gFun (1 - η) - gFun δ)| ≤
      (12 / 5) * η ^ ((2 : ℝ) / 3) + (12 / 5) * η := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (6 : ℝ) / 5),
      abs_of_nonneg hη20]
    have hprod : (1 - (1 - η) ^ ((5 : ℝ) / 6)) * |gFun (1 - η) - gFun δ| ≤
        (2 * η) * (η ^ (-(1 : ℝ) / 3) + 1) :=
      mul_le_mul hη2 hgg (abs_nonneg _) (by linarith)
    rw [mul_assoc]
    have hpow : η * η ^ (-(1 : ℝ) / 3) = η ^ ((2 : ℝ) / 3) := by
      nth_rw 1 [← Real.rpow_one η]
      rw [← Real.rpow_add hη]
      congr 1
      ring
    have hr : (2 * η) * (η ^ (-(1 : ℝ) / 3) + 1) = 2 * η ^ ((2 : ℝ) / 3) + 2 * η := by
      rw [mul_add]
      have : 2 * η * η ^ (-(1 : ℝ) / 3) = 2 * (η * η ^ (-(1 : ℝ) / 3)) := by ring
      rw [this, hpow]
      ring
    calc
      (6 / 5) * ((1 - (1 - η) ^ ((5 : ℝ) / 6)) * |gFun (1 - η) - gFun δ|)
          ≤ (6 / 5) * ((2 * η) * (η ^ (-(1 : ℝ) / 3) + 1)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = (6 / 5) * (2 * η ^ ((2 : ℝ) / 3) + 2 * η) := by rw [hr]
      _ = (12 / 5) * η ^ ((2 : ℝ) / 3) + (12 / 5) * η := by ring
  rw [hE]
  have hsum := abs_sub
    ((6 / 5) * gFun δ * ((1 - η) ^ ((5 : ℝ) / 6) - δ ^ ((5 : ℝ) / 6)))
    ((6 / 5) * (1 - (1 - η) ^ ((5 : ℝ) / 6)) * (gFun (1 - η) - gFun δ))
  linarith [hsum, hE1, hE2]

theorem I56_plus_two_fifths_J5_remainder {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1)
    (hδ1 : δ ≤ 1 / 2) (hη1 : η ≤ 1 / 2) :
    |I56 + ((2 : ℝ) / 5) * J5| ≤
      4 * δ ^ ((2 : ℝ) / 3) + 8 * η ^ ((2 : ℝ) / 3) + 5 * δ + 5 * η := by
  have hI := I56_split hδ hη h
  have hJ := J5_split hδ hη h
  have hE := I56_window_error hδ hη h hδ1 hη1
  have hLI := I56_left_remainder hδ hδ1
  have hRI := I56_right_remainder hη hη1
  have hL5 := J5_left_remainder hδ hδ1
  have hR5 := J5_right_remainder hη hη1
  set LI := ∫ w in (0 : ℝ)..δ, I56Integrand w
  set RI := ∫ w in (1 - η)..1, I56Integrand w
  set L5 := ∫ t in (0 : ℝ)..δ, J5integrand t
  set R5 := ∫ t in (1 - η)..1, J5integrand t
  have hdecomp : I56 + ((2 : ℝ) / 5) * J5 =
      (I56window δ η + ((2 : ℝ) / 5) * J5window δ η) + LI + RI +
        ((2 : ℝ) / 5) * L5 + ((2 : ℝ) / 5) * R5 := by
    linarith
  have habs :
      |I56 + ((2 : ℝ) / 5) * J5| ≤
        |I56window δ η + ((2 : ℝ) / 5) * J5window δ η| + |LI| + |RI| +
          ((2 : ℝ) / 5) * |L5| + ((2 : ℝ) / 5) * |R5| := by
    rw [hdecomp]
    have h6 := abs_sum6 (I56window δ η + ((2 : ℝ) / 5) * J5window δ η) LI RI
      (((2 : ℝ) / 5) * L5) (((2 : ℝ) / 5) * R5) 0
    simp only [add_zero, abs_zero] at h6
    have hm1 : |((2 : ℝ) / 5) * L5| = ((2 : ℝ) / 5) * |L5| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)]
    have hm2 : |((2 : ℝ) / 5) * R5| = ((2 : ℝ) / 5) * |R5| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 5)]
    linarith [h6, hm1, hm2]
  have hL5' : ((2 : ℝ) / 5) * |L5| ≤ ((8 : ℝ) / 5) * δ := by nlinarith [hL5]
  have hR5' : ((2 : ℝ) / 5) * |R5| ≤ ((6 : ℝ) / 5) * η ^ ((2 : ℝ) / 3) := by nlinarith [hR5]
  have hE' : |I56window δ η + ((2 : ℝ) / 5) * J5window δ η| ≤
      (12 / 5) * δ + (12 / 5) * η ^ ((2 : ℝ) / 3) + (12 / 5) * η := hE
  calc
    |I56 + ((2 : ℝ) / 5) * J5|
        ≤ |I56window δ η + ((2 : ℝ) / 5) * J5window δ η| + |LI| + |RI| +
            ((2 : ℝ) / 5) * |L5| + ((2 : ℝ) / 5) * |R5| := habs
    _ ≤ (12 / 5) * δ + (12 / 5) * η ^ ((2 : ℝ) / 3) + (12 / 5) * η +
          2 * δ ^ ((2 : ℝ) / 3) + (2 * η + 3 * η ^ ((2 : ℝ) / 3)) +
          ((8 : ℝ) / 5) * δ + ((6 : ℝ) / 5) * η ^ ((2 : ℝ) / 3) := by
        linarith [hE', hLI, hRI, hL5', hR5']
    _ ≤ 4 * δ ^ ((2 : ℝ) / 3) + 8 * η ^ ((2 : ℝ) / 3) + 5 * δ + 5 * η := by
        nlinarith [Real.rpow_nonneg hδ.le ((2 : ℝ) / 3),
          Real.rpow_nonneg hη.le ((2 : ℝ) / 3)]

theorem I56_eq_neg_two_fifths_J5 : I56 = -((2 : ℝ) / 5) * J5 := by
  have hzero : I56 + ((2 : ℝ) / 5) * J5 = 0 := by
    refine eq_zero_of_le_nat (C := (30 : ℝ)) (by norm_num) ?_
    intro n hn
    have hn0 : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 4) hn)
    have hδ : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
    have hδ1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (2 : ℕ) ≤ 4) hn)
      have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      simpa using this
    have hsum : (n : ℝ)⁻¹ + (n : ℝ)⁻¹ < 1 := by
      have hn2 : (2 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (2 : ℕ) < 4) hn)
      have h2 : (n : ℝ)⁻¹ + (n : ℝ)⁻¹ = (2 : ℝ) / n := by field_simp; ring
      rw [h2]
      exact (div_lt_one hn0).mpr hn2
    have hrem := I56_plus_two_fifths_J5_remainder hδ hδ hsum hδ1 hδ1
    have hle : 4 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) + 8 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) +
        5 * (n : ℝ)⁻¹ + 5 * (n : ℝ)⁻¹ ≤ 30 * (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
      have hinv2 : ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
        rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      have hinv1 : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (n : ℝ)).symm
      have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_exponent_le hn1
          (by norm_num : -(1 : ℝ) ≤ -((2 : ℝ) / 3))
      rw [hinv2, hinv1]
      nlinarith [h1, Real.rpow_nonneg (Nat.cast_nonneg n) (-((2 : ℝ) / 3))]
    exact le_trans hrem hle
  linarith [hzero]

theorem J5_eq_Beta : J5 = -3 + ((5 : ℝ) / 3) * Beta := by
  have hI := I56_eq
  have hB : B56 = ((2 : ℝ) / 3) * Beta := B56_eq_two_thirds_Beta
  have hIJ := I56_eq_neg_two_fifths_J5
  have : I56 = (6 : ℝ) / 5 - ((2 : ℝ) / 3) * Beta := by rw [hI, hB]
  have : -((2 : ℝ) / 5) * J5 = (6 : ℝ) / 5 - ((2 : ℝ) / 3) * Beta := by
    rw [← hIJ]; exact this
  linarith

theorem Jm_eq_Beta_sub_three : Jm = Beta - 3 := by
  have h := three_J5_sub_five_Jm_eq_six
  have hJ5 := J5_eq_Beta
  linarith [h, hJ5]

/-! ## Integrability of the tail kernel and `I_tail = 2 Jₘ` -/

theorem abs_tail_left {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    |tailIntegrand w| ≤ 2 * w ^ (-(1 : ℝ) / 6) := by
  have hpow : 0 ≤ w ^ (-(7 : ℝ) / 6) := (Real.rpow_pos_of_pos hw0 _).le
  have habs : |tailIntegrand w| = w ^ (-(7 : ℝ) / 6) * |gFun w| := by
    simp only [tailIntegrand]
    rw [abs_mul, abs_of_nonneg hpow]
  have hg := gFun_abs_le_of_le_half hw0.le hw
  have hmul : w ^ (-(7 : ℝ) / 6) * |gFun w| ≤ w ^ (-(7 : ℝ) / 6) * (2 * w) :=
    mul_le_mul_of_nonneg_left hg hpow
  have hsum : -(7 : ℝ) / 6 + 1 = -(1 : ℝ) / 6 := by ring
  have hwprod : w ^ (-(7 : ℝ) / 6) * w = w ^ (-(1 : ℝ) / 6) := by
    nth_rw 2 [← Real.rpow_one w]
    rw [← Real.rpow_add hw0, hsum]
  rw [habs]
  nlinarith [hwprod]

theorem two_rpow_seven_sixths_le_four : (2 : ℝ) ^ ((7 : ℝ) / 6) ≤ 4 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have : (2 : ℝ) ^ ((7 : ℝ) / 6) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_add h2]
    norm_num
  rw [this, Real.rpow_one]
  nlinarith [two_sixth_le_two]

theorem abs_tail_right {w : ℝ} (hw : (1 : ℝ) / 2 ≤ w) (hw1 : w < 1) :
    |tailIntegrand w| ≤ 4 * (1 + (1 - w) ^ (-(1 : ℝ) / 3)) := by
  have hw0 : 0 < w := lt_of_lt_of_le (by norm_num) hw
  have h1w : 0 < 1 - w := by linarith
  have hpow : 0 ≤ w ^ (-(7 : ℝ) / 6) := (Real.rpow_pos_of_pos hw0 _).le
  have hwle : w ^ (-(7 : ℝ) / 6) ≤ 4 := by
    have : w ^ (-(7 : ℝ) / 6) ≤ ((1 : ℝ) / 2) ^ (-(7 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) hw (by norm_num)
    have hinv : ((1 : ℝ) / 2) ^ (-(7 : ℝ) / 6) = (2 : ℝ) ^ ((7 : ℝ) / 6) := by
      have h2 : (0 : ℝ) < 2 := by norm_num
      have hx : ((1 : ℝ) / 2) ^ (-(7 : ℝ) / 6) =
          (1 : ℝ) ^ (-(7 : ℝ) / 6) / (2 : ℝ) ^ (-(7 : ℝ) / 6) :=
        Real.div_rpow (by norm_num) (le_of_lt h2) _
      rw [hx, Real.one_rpow]
      have hne : (2 : ℝ) ^ (-(7 : ℝ) / 6) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h2 _)
      field_simp [hne]
      rw [← Real.rpow_add h2]
      norm_num
    exact le_trans this (hinv.trans_le two_rpow_seven_sixths_le_four)
  have hge : 1 ≤ (1 - w) ^ (-(1 : ℝ) / 3) := by
    have : (1 : ℝ) ^ (-(1 : ℝ) / 3) ≤ (1 - w) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_nonpos h1w (by linarith) (by norm_num)
    simpa [Real.one_rpow] using this
  have hg : |gFun w| = (1 - w) ^ (-(1 : ℝ) / 3) - 1 := by
    simp only [gFun]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
  have : |gFun w| ≤ 1 + (1 - w) ^ (-(1 : ℝ) / 3) := by rw [hg]; linarith
  simp only [tailIntegrand]
  rw [abs_mul, abs_of_nonneg hpow]
  exact mul_le_mul hwle this (abs_nonneg _) (by norm_num)

theorem intervalIntegrable_tail_left :
    IntervalIntegrable tailIntegrand volume 0 (1 / 2) := by
  have hab : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hbound : IntervalIntegrable
      (fun w : ℝ => (2 : ℝ) * w ^ (-(1 : ℝ) / 6)) volume 0 (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn (fun w : ℝ => (2 : ℝ) * w ^ (-(1 : ℝ) / 6))
      (Ioc 0 (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable tailIntegrand (volume.restrict (Ioc 0 (1 / 2))) := by
    have hc : ContinuousOn tailIntegrand (Ioo (0 : ℝ) (1 / 2)) := by
      unfold tailIntegrand gFun
      apply ContinuousOn.mul
      · exact ContinuousOn.rpow_const continuousOn_id
          fun w hw => Or.inl (ne_of_gt hw.1)
      · exact continuousOn_const.sub
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun w hw => Or.inl (by linarith [hw.2] : (1 : ℝ) - w ≠ 0))
    have hμ : volume.restrict (Ioc (0 : ℝ) (1 / 2)) =
        volume.restrict (Ioo (0 : ℝ) (1 / 2)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rwa [hμ]
  have hnorm : ∀ᵐ w ∂volume.restrict (Ioc 0 (1 / 2)),
      ‖tailIntegrand w‖ ≤ (2 : ℝ) * w ^ (-(1 : ℝ) / 6) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => ?_
    have : |tailIntegrand w| ≤ 2 * w ^ (-(1 : ℝ) / 6) := abs_tail_left hw.1 hw.2
    simpa [Real.norm_eq_abs] using this
  exact hg.mono' hmeas hnorm

theorem intervalIntegrable_tail_right :
    IntervalIntegrable tailIntegrand volume (1 / 2) 1 := by
  have hab : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hbound : IntervalIntegrable
      (fun w : ℝ => (4 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3))) volume (1 / 2) 1 :=
    (intervalIntegrable_const.add intervalIntegrable_one_sub_neg_third).const_mul 4
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn (fun w : ℝ => (4 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3)))
      (Ioc (1 / 2) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable tailIntegrand (volume.restrict (Ioc (1 / 2) 1)) := by
    have hc : ContinuousOn tailIntegrand (Ioo (1 / 2 : ℝ) 1) := by
      unfold tailIntegrand gFun
      apply ContinuousOn.mul
      · exact ContinuousOn.rpow_const continuousOn_id
          fun w hw => Or.inl (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hw.1))
      · exact continuousOn_const.sub
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun w hw => Or.inl (by linarith [hw.2] : (1 : ℝ) - w ≠ 0))
    have hμ : volume.restrict (Ioc (1 / 2 : ℝ) 1) =
        volume.restrict (Ioo (1 / 2 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have := hc.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    rwa [hμ]
  have hnorm : ∀ᵐ w ∂volume.restrict (Ioc (1 / 2) 1),
      ‖tailIntegrand w‖ ≤ (4 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => ?_
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · rw [h1]
      simp only [tailIntegrand, Real.one_rpow, gFun, sub_self,
        Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3) ≠ 0), sub_zero, mul_one,
        Real.norm_eq_abs, abs_one]
      have : (0 : ℝ) ≤ 4 * (1 + (0 : ℝ) ^ (-(1 : ℝ) / 3)) := by positivity
      nlinarith
    · have : |tailIntegrand w| ≤ 4 * (1 + (1 - w) ^ (-(1 : ℝ) / 3)) :=
        abs_tail_right (le_of_lt hw.1) h1
      simpa [Real.norm_eq_abs] using this
  exact hg.mono' hmeas hnorm

theorem intervalIntegrable_tail : IntervalIntegrable tailIntegrand volume 0 1 :=
  intervalIntegrable_tail_left.trans intervalIntegrable_tail_right

theorem intervalIntegrable_tail_subset {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable tailIntegrand volume a b :=
  intervalIntegrable_tail.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb) le_rfl

theorem Itail_split {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    Itail = (∫ w in (0 : ℝ)..δ, tailIntegrand w) + Itailwindow δ η +
      ∫ w in (1 - η)..1, tailIntegrand w := by
  have hδη : δ ≤ 1 - η := by linarith
  have h0 : IntervalIntegrable tailIntegrand volume 0 δ :=
    intervalIntegrable_tail_subset (by linarith) (by linarith) hδ.le
  have h1 : IntervalIntegrable tailIntegrand volume δ (1 - η) :=
    intervalIntegrable_tail_subset hδ.le (by linarith) hδη
  have h2 : IntervalIntegrable tailIntegrand volume (1 - η) 1 :=
    intervalIntegrable_tail_subset (by linarith) le_rfl (by linarith)
  have hadd := integral_add_adjacent_intervals h0 h1
  have hadd' := integral_add_adjacent_intervals (h0.trans h1) h2
  simp only [Itail, Itailwindow]
  linarith

theorem Itail_left_remainder {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |∫ w in (0 : ℝ)..δ, tailIntegrand w| ≤ (12 / 5) * δ ^ ((5 : ℝ) / 6) := by
  have hf := intervalIntegrable_tail_subset (by linarith) (by linarith) hδ.le
  have hb : IntervalIntegrable (fun w : ℝ => (2 : ℝ) * w ^ (-(1 : ℝ) / 6)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul 2
  have hmono :
      (∫ w in (0 : ℝ)..δ, |tailIntegrand w|) ≤
        ∫ w in (0 : ℝ)..δ, (2 : ℝ) * w ^ (-(1 : ℝ) / 6) :=
    intervalIntegral.integral_mono_on hδ.le hf.abs hb fun w hw => by
      rcases eq_or_lt_of_le hw.1 with h0 | h0
      · subst h0
        simp only [tailIntegrand]
        have hz : (0 : ℝ) ^ (-(7 : ℝ) / 6) = 0 := Real.zero_rpow (by norm_num)
        have hz2 : (0 : ℝ) ^ (-(1 : ℝ) / 6) = 0 := Real.zero_rpow (by norm_num)
        rw [hz, zero_mul, abs_zero, hz2, mul_zero]
      · exact abs_tail_left h0 (le_trans hw.2 hδ1)
  have habs :
      |∫ w in (0 : ℝ)..δ, tailIntegrand w| ≤ ∫ w in (0 : ℝ)..δ, |tailIntegrand w| :=
    abs_integral_le_integral_abs hδ.le
  have hmul :
      (∫ w in (0 : ℝ)..δ, (2 : ℝ) * w ^ (-(1 : ℝ) / 6)) =
        2 * ∫ w in (0 : ℝ)..δ, w ^ (-(1 : ℝ) / 6) :=
    intervalIntegral.integral_const_mul _ _
  have hinter := integral_rpow_neg_sixth_zero hδ
  have : 2 * ((6 / 5) * δ ^ ((5 : ℝ) / 6)) = (12 / 5) * δ ^ ((5 : ℝ) / 6) := by ring
  linarith [habs, hmono, hmul, hinter, this]

theorem Itail_right_remainder {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    |∫ w in (1 - η)..1, tailIntegrand w| ≤ 4 * η + 6 * η ^ ((2 : ℝ) / 3) := by
  have hab : 1 - η ≤ 1 := by linarith
  have hf := intervalIntegrable_tail_subset (by linarith) le_rfl hab
  have hb : IntervalIntegrable
      (fun w : ℝ => (4 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3))) volume (1 - η) 1 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1 - η) 1 :=
      intervalIntegrable_const
    have hr := intervalIntegrable_one_sub_neg_third.mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl) le_rfl
    exact (h1.add hr).const_mul 4
  have hmono :
      (∫ w in (1 - η)..1, |tailIntegrand w|) ≤
        ∫ w in (1 - η)..1, (4 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3)) := by
    refine intervalIntegral.integral_mono_on hab hf.abs hb fun w hw => ?_
    rcases eq_or_lt_of_le hw.2 with h1 | h1
    · rw [h1]
      simp only [tailIntegrand, Real.one_rpow, gFun, sub_self,
        Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3) ≠ 0), sub_zero, mul_one, abs_one]
      have : (0 : ℝ) ≤ 4 * (1 + (0 : ℝ) ^ (-(1 : ℝ) / 3)) := by positivity
      nlinarith
    · exact abs_tail_right (le_trans (by linarith : (1 : ℝ) / 2 ≤ 1 - η) hw.1) h1
  have habs :
      |∫ w in (1 - η)..1, tailIntegrand w| ≤ ∫ w in (1 - η)..1, |tailIntegrand w| :=
    abs_integral_le_integral_abs hab
  have hmul :
      (∫ w in (1 - η)..1, (4 : ℝ) * (1 + (1 - w) ^ (-(1 : ℝ) / 3))) =
        4 * ((∫ w in (1 - η)..1, (1 : ℝ)) +
          ∫ w in (1 - η)..1, (1 - w) ^ (-(1 : ℝ) / 3)) := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1 - η) 1 :=
      intervalIntegrable_const
    have hr := intervalIntegrable_one_sub_neg_third.mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl) le_rfl
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1 hr]
  have hone : (∫ w in (1 - η)..1, (1 : ℝ)) = η := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hinter := integral_one_sub_neg_third hη hη1
  have : 4 * (η + (3 / 2) * η ^ ((2 : ℝ) / 3)) = 4 * η + 6 * η ^ ((2 : ℝ) / 3) := by ring
  linarith [habs, hmono, hmul, hone, hinter, this]

theorem Itail_window_error {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1)
    (hδ1 : δ ≤ 1 / 2) (hη1 : η ≤ 1 / 2) :
    |Itailwindow δ η - (2 : ℝ) * Jmwindow δ η| ≤
      12 * δ ^ ((5 : ℝ) / 6) + 24 * δ + 12 * η ^ ((2 : ℝ) / 3) + 12 * η := by
  have hid := Itail_window_Jm hδ hη h
  have hE : Itailwindow δ η - (2 : ℝ) * Jmwindow δ η =
      (6 : ℝ) * gFun δ * (δ ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6)) -
        (6 : ℝ) * ((1 - η) ^ (-(1 : ℝ) / 6) - 1) * (gFun (1 - η) - gFun δ) := by
    linarith [hid]
  have hgδ := gFun_abs_le_of_le_half hδ.le hδ1
  have hηpow : (1 - η) ^ (-(1 : ℝ) / 6) ≤ 2 := by
    have : (1 - η) ^ (-(1 : ℝ) / 6) ≤ ((1 : ℝ) / 2) ^ (-(1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) (by linarith) (by norm_num)
    exact le_trans (this.trans_eq half_neg_sixth) two_sixth_le_two
  have hdiff : |δ ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6)| ≤
      δ ^ (-(1 : ℝ) / 6) + 2 := by
    have ha : 0 ≤ δ ^ (-(1 : ℝ) / 6) := (Real.rpow_pos_of_pos hδ _).le
    have hb : 0 ≤ (1 - η) ^ (-(1 : ℝ) / 6) :=
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - η) _).le
    have := abs_sub (δ ^ (-(1 : ℝ) / 6)) ((1 - η) ^ (-(1 : ℝ) / 6))
    rw [abs_of_nonneg ha, abs_of_nonneg hb] at this
    linarith
  have hE1 : |(6 : ℝ) * gFun δ * (δ ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6))| ≤
      12 * δ ^ ((5 : ℝ) / 6) + 24 * δ := by
    have h6 : (0 : ℝ) ≤ 6 := by norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg h6]
    have hmul1 : (6 : ℝ) * |gFun δ| ≤ 6 * (2 * δ) := mul_le_mul_of_nonneg_left hgδ h6
    have hb : (0 : ℝ) ≤ (6 : ℝ) * (2 * δ) := by nlinarith [hδ.le]
    have hmul2 : (6 : ℝ) * |gFun δ| * |δ ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6)| ≤
        (6 : ℝ) * (2 * δ) * (δ ^ (-(1 : ℝ) / 6) + 2) :=
      mul_le_mul hmul1 hdiff (abs_nonneg _) hb
    have hpow : δ * δ ^ (-(1 : ℝ) / 6) = δ ^ ((5 : ℝ) / 6) := by
      nth_rw 1 [← Real.rpow_one δ]
      rw [← Real.rpow_add hδ]
      ring_nf
    have hsimp : (6 : ℝ) * (2 * δ) * (δ ^ (-(1 : ℝ) / 6) + 2) =
        12 * δ ^ ((5 : ℝ) / 6) + 24 * δ := by
      rw [mul_add]
      have : (6 : ℝ) * (2 * δ) * δ ^ (-(1 : ℝ) / 6) = 12 * (δ * δ ^ (-(1 : ℝ) / 6)) := by ring
      rw [this, hpow]
      ring
    linarith [hmul2, hsimp]
  have hη2 : (1 - η) ^ (-(1 : ℝ) / 6) - 1 ≤ 2 * η := by
    have := rpow_neg_sixth_sub_one_le (by linarith : (1 : ℝ) / 2 ≤ 1 - η)
      (by linarith : 1 - η < 1)
    simpa [sub_sub_cancel] using this
  have hη20 : 0 ≤ (1 - η) ^ (-(1 : ℝ) / 6) - 1 := by
    have : (1 : ℝ) ^ (-(1 : ℝ) / 6) ≤ (1 - η) ^ (-(1 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by linarith : (0 : ℝ) < 1 - η)
        (by linarith) (by norm_num)
    simpa [Real.one_rpow] using sub_nonneg.mpr this
  have hgg : |gFun (1 - η) - gFun δ| ≤ η ^ (-(1 : ℝ) / 3) + 1 := by
    have h1 := abs_gFun_one_sub hη (le_trans hη1 (by norm_num))
    have h2 : |gFun δ| ≤ 1 := le_trans hgδ (by linarith : 2 * δ ≤ 1)
    linarith [abs_sub (gFun (1 - η)) (gFun δ)]
  have hE2 : |(6 : ℝ) * ((1 - η) ^ (-(1 : ℝ) / 6) - 1) * (gFun (1 - η) - gFun δ)| ≤
      12 * η ^ ((2 : ℝ) / 3) + 12 * η := by
    have h6 : (0 : ℝ) ≤ 6 := by norm_num
    rw [abs_mul, abs_mul, abs_of_nonneg h6, abs_of_nonneg hη20]
    rw [mul_assoc]
    have hprod : ((1 - η) ^ (-(1 : ℝ) / 6) - 1) * |gFun (1 - η) - gFun δ| ≤
        (2 * η) * (η ^ (-(1 : ℝ) / 3) + 1) :=
      mul_le_mul hη2 hgg (abs_nonneg _) (by linarith)
    have hpow : η * η ^ (-(1 : ℝ) / 3) = η ^ ((2 : ℝ) / 3) := by
      nth_rw 1 [← Real.rpow_one η]
      rw [← Real.rpow_add hη]
      congr 1
      ring
    have hr : (2 * η) * (η ^ (-(1 : ℝ) / 3) + 1) = 2 * η ^ ((2 : ℝ) / 3) + 2 * η := by
      rw [mul_add]
      have : 2 * η * η ^ (-(1 : ℝ) / 3) = 2 * (η * η ^ (-(1 : ℝ) / 3)) := by ring
      rw [this, hpow]
      ring
    calc
      (6 : ℝ) * (((1 - η) ^ (-(1 : ℝ) / 6) - 1) * |gFun (1 - η) - gFun δ|)
          ≤ 6 * ((2 * η) * (η ^ (-(1 : ℝ) / 3) + 1)) :=
            mul_le_mul_of_nonneg_left hprod h6
      _ = 6 * (2 * η ^ ((2 : ℝ) / 3) + 2 * η) := by rw [hr]
      _ = 12 * η ^ ((2 : ℝ) / 3) + 12 * η := by ring
  rw [hE]
  have hsum := abs_sub
    ((6 : ℝ) * gFun δ * (δ ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6)))
    ((6 : ℝ) * ((1 - η) ^ (-(1 : ℝ) / 6) - 1) * (gFun (1 - η) - gFun δ))
  linarith [hsum, hE1, hE2]

theorem Itail_sub_two_Jm_remainder {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1)
    (hδ1 : δ ≤ 1 / 2) (hη1 : η ≤ 1 / 2) :
    |Itail - (2 : ℝ) * Jm| ≤
      30 * δ ^ ((5 : ℝ) / 6) + 40 * δ + 40 * η ^ ((2 : ℝ) / 3) + 20 * η := by
  have hI := Itail_split hδ hη h
  have hJ := Jm_split hδ hη h
  have hE := Itail_window_error hδ hη h hδ1 hη1
  have hLt := Itail_left_remainder hδ hδ1
  have hRt := Itail_right_remainder hη hη1
  have hLm := Jm_left_remainder hδ hδ1
  have hRm := Jm_right_remainder hη hη1
  set Lt := ∫ w in (0 : ℝ)..δ, tailIntegrand w
  set Rt := ∫ w in (1 - η)..1, tailIntegrand w
  set Lm := ∫ t in (0 : ℝ)..δ, Jmintegrand t
  set Rm := ∫ t in (1 - η)..1, Jmintegrand t
  have hdecomp : Itail - (2 : ℝ) * Jm =
      (Itailwindow δ η - (2 : ℝ) * Jmwindow δ η) + Lt + Rt +
        -((2 : ℝ) * Lm) + -((2 : ℝ) * Rm) := by
    linarith
  have habs :
      |Itail - (2 : ℝ) * Jm| ≤
        |Itailwindow δ η - (2 : ℝ) * Jmwindow δ η| + |Lt| + |Rt| +
          2 * |Lm| + 2 * |Rm| := by
    rw [hdecomp]
    have h6 := abs_sum6 (Itailwindow δ η - (2 : ℝ) * Jmwindow δ η) Lt Rt
      (-((2 : ℝ) * Lm)) (-((2 : ℝ) * Rm)) 0
    simp only [add_zero, abs_zero, abs_neg, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ))] at h6
    exact h6
  have hLm' : 2 * |Lm| ≤ 8 * δ + (48 / 5) * δ ^ ((5 : ℝ) / 6) := by nlinarith [hLm]
  have hRm' : 2 * |Rm| ≤ 6 * η ^ ((2 : ℝ) / 3) := by nlinarith [hRm]
  calc
    |Itail - (2 : ℝ) * Jm|
        ≤ |Itailwindow δ η - (2 : ℝ) * Jmwindow δ η| + |Lt| + |Rt| +
            2 * |Lm| + 2 * |Rm| := habs
    _ ≤ 12 * δ ^ ((5 : ℝ) / 6) + 24 * δ + 12 * η ^ ((2 : ℝ) / 3) + 12 * η +
          (12 / 5) * δ ^ ((5 : ℝ) / 6) + (4 * η + 6 * η ^ ((2 : ℝ) / 3)) +
          (8 * δ + (48 / 5) * δ ^ ((5 : ℝ) / 6)) + 6 * η ^ ((2 : ℝ) / 3) := by
        linarith [hE, hLt, hRt, hLm', hRm']
    _ ≤ 30 * δ ^ ((5 : ℝ) / 6) + 40 * δ + 40 * η ^ ((2 : ℝ) / 3) + 20 * η := by
        nlinarith [Real.rpow_nonneg hδ.le ((5 : ℝ) / 6),
          Real.rpow_nonneg hη.le ((2 : ℝ) / 3)]

theorem Itail_eq_two_Jm : Itail = (2 : ℝ) * Jm := by
  have hzero : Itail - (2 : ℝ) * Jm = 0 := by
    refine eq_zero_of_le_nat (C := (130 : ℝ)) (by norm_num) ?_
    intro n hn
    have hn0 : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 4) hn)
    have hδ : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
    have hδ1 : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (2 : ℕ) ≤ 4) hn)
      have : (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
      simpa using this
    have hsum : (n : ℝ)⁻¹ + (n : ℝ)⁻¹ < 1 := by
      have hn2 : (2 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (2 : ℕ) < 4) hn)
      have h2 : (n : ℝ)⁻¹ + (n : ℝ)⁻¹ = (2 : ℝ) / n := by field_simp; ring
      rw [h2]
      exact (div_lt_one hn0).mpr hn2
    have hrem := Itail_sub_two_Jm_remainder hδ hδ hsum hδ1 hδ1
    have hle : 30 * ((n : ℝ)⁻¹) ^ ((5 : ℝ) / 6) + 40 * (n : ℝ)⁻¹ +
        40 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) + 20 * (n : ℝ)⁻¹ ≤
          130 * (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
      have hinv2 : ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
        rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      have hinv5 : ((n : ℝ)⁻¹) ^ ((5 : ℝ) / 6) = (n : ℝ) ^ (-((5 : ℝ) / 6)) := by
        rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      have hinv1 : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_neg_one (n : ℝ)).symm
      have h56 : (n : ℝ) ^ (-((5 : ℝ) / 6)) ≤ (n : ℝ) ^ (-((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_exponent_le hn1
          (by norm_num : -((5 : ℝ) / 6) ≤ -((2 : ℝ) / 3))
      have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_exponent_le hn1
          (by norm_num : -(1 : ℝ) ≤ -((2 : ℝ) / 3))
      rw [hinv2, hinv5, hinv1]
      nlinarith [h56, h1, Real.rpow_nonneg (Nat.cast_nonneg n) (-((2 : ℝ) / 3))]
    exact le_trans hrem hle
  linarith [hzero]

theorem Itail_eq_two_Beta_sub_six : Itail = (2 : ℝ) * Beta - 6 := by
  rw [Itail_eq_two_Jm, Jm_eq_Beta_sub_three]
  ring

end LeanEhpD3.DeltaPrimeAsm



