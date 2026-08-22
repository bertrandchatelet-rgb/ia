import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.BetaBound
import LeanEhpD3.GammaBeta
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaPrimeId
import LeanEhpD3.LemmaPsi
import LeanEhpD3.V1

/-!
# Closure of Theorem Δ′ (`proof_d3_en.md` Part VII §3)

Assembles the elementary identities of `DeltaPrimeId` into
`∫₀^∞ N = B(1/2,2/3)` and the Route-1 minorant
`M(ε) ≥ B − 2 ε^{5/6}` on `(0,1/5]`.
-/

namespace LeanEhpD3.DeltaPrimeClose

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.BetaBound LeanEhpD3.GammaBeta
open LeanEhpD3.DeltaPrime LeanEhpD3.DeltaPrimeId
open LeanEhpD3.LemmaPsi LeanEhpD3.V1

/-! ## Algebraic kernels -/

theorem gderiv_J5 {t : ℝ} :
    gderiv t * (1 - t ^ ((5 : ℝ) / 6)) = -((1 : ℝ) / 3) * J5integrand t := by
  simp only [gderiv, J5integrand]
  ring

theorem gderiv_Jm {t : ℝ} :
    gderiv t * (t ^ (-(1 : ℝ) / 6) - 1) = ((1 : ℝ) / 3) * Jmintegrand t := by
  simp only [gderiv, Jmintegrand]
  ring

noncomputable def J5window (δ η : ℝ) : ℝ :=
  ∫ t in δ..(1 - η), J5integrand t

noncomputable def Jmwindow (δ η : ℝ) : ℝ :=
  ∫ t in δ..(1 - η), Jmintegrand t

theorem Fanti_combo_window {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    (∫ t in δ..(1 - η), 3 * J5integrand t - 5 * Jmintegrand t) =
      Fanti (1 - η) - Fanti δ := by
  have hδη : δ ≤ 1 - η := by linarith
  have h1η : 1 - η < 1 := by linarith
  have hcongr : ∀ t ∈ uIcc δ (1 - η),
      3 * J5integrand t - 5 * Jmintegrand t =
        5 * t ^ (-(1 : ℝ) / 6) * (1 - t) ^ (-(1 : ℝ) / 3) +
          2 * (t ^ ((5 : ℝ) / 6) - 1) * (1 - t) ^ (-(4 : ℝ) / 3) := by
    intro t ht
    rw [uIcc_of_le hδη] at ht
    exact (Fderiv_eq_Jcombo (lt_of_lt_of_le hδ ht.1)
        (lt_of_le_of_lt ht.2 h1η)).symm
  rw [intervalIntegral.integral_congr hcongr]
  exact integral_Fanti_window hδ hη h

/-! ## Substitution `υ = 1/w` for `N` -/

theorem one_div_w_gt_one {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) : 1 < w⁻¹ :=
  (one_lt_inv₀ hw0).mpr hw1

theorem abs_inv_sub_one {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    |w⁻¹ - 1| = (1 - w) / w := by
  have : 0 < w⁻¹ - 1 := sub_pos.mpr (one_div_w_gt_one hw0 hw1)
  rw [abs_of_pos this]
  field_simp

theorem N_comp_inv {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    Nfun w⁻¹ * (w ^ 2)⁻¹ = tailIntegrand w := by
  have h1w : 0 < 1 - w := by linarith
  have habs : |w⁻¹ - 1| = (1 - w) / w := abs_inv_sub_one hw0 hw1
  have hA : (w⁻¹) ^ (-((1 : ℝ) / 2)) = w ^ ((1 : ℝ) / 2) := by
    rw [Real.inv_rpow hw0.le, Real.rpow_neg hw0.le, inv_inv]
  have hB : (w⁻¹) ^ (-((1 : ℝ) / 3)) = w ^ ((1 : ℝ) / 3) := by
    rw [Real.inv_rpow hw0.le, Real.rpow_neg hw0.le, inv_inv]
  have hC : ((1 - w) / w) ^ (-((1 : ℝ) / 3)) =
      w ^ ((1 : ℝ) / 3) * (1 - w) ^ (-((1 : ℝ) / 3)) := by
    rw [Real.div_rpow h1w.le hw0.le, Real.rpow_neg hw0.le, Real.rpow_neg h1w.le]
    field_simp
  simp only [Nfun, tailIntegrand, gFun, habs, hA, hB]
  rw [hC]
  have hpow : w ^ ((1 : ℝ) / 2) * w ^ ((1 : ℝ) / 3) = w ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hw0]; ring_nf
  have hsq : (w ^ 2)⁻¹ = w ^ (-(2 : ℝ)) := by
    have : w ^ 2 = w ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast w 2).symm
    rw [this, Real.rpow_neg hw0.le]
    norm_num
  calc
    w ^ ((1 : ℝ) / 2) *
          (w ^ ((1 : ℝ) / 3) - w ^ ((1 : ℝ) / 3) * (1 - w) ^ (-((1 : ℝ) / 3))) *
        (w ^ 2)⁻¹
        = w ^ ((1 : ℝ) / 2) * w ^ ((1 : ℝ) / 3) *
            (1 - (1 - w) ^ (-((1 : ℝ) / 3))) * (w ^ 2)⁻¹ := by ring
    _ = w ^ ((5 : ℝ) / 6) * (w ^ 2)⁻¹ *
            (1 - (1 - w) ^ (-((1 : ℝ) / 3))) := by rw [hpow]; ring
    _ = w ^ ((5 : ℝ) / 6) * w ^ (-(2 : ℝ)) *
            (1 - (1 - w) ^ (-((1 : ℝ) / 3))) := by rw [hsq]
    _ = w ^ (-(7 : ℝ) / 6) * (1 - (1 - w) ^ (-((1 : ℝ) / 3))) := by
        rw [← Real.rpow_add hw0]; ring_nf
    _ = tailIntegrand w := by
        simp only [tailIntegrand, gFun]
        ring_nf

theorem inv_maps_window {θ b : ℝ} (hθ : 0 < θ) (hb : 1 + θ ≤ b) :
    (fun t : ℝ => t⁻¹) '' uIcc (b⁻¹) ((1 + θ)⁻¹) ⊆ uIcc (1 + θ) b := by
  have hb0 : 0 < b := lt_of_lt_of_le (by linarith) hb
  have hθ1 : 0 < 1 + θ := by linarith
  have hhi : b⁻¹ ≤ (1 + θ)⁻¹ := inv_anti₀ hθ1 hb
  rw [uIcc_of_le hhi, uIcc_of_le hb]
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hb0) hx.1
  constructor
  · exact le_inv_of_le_inv₀ hx0 hx.2
  · have hx1' : b⁻¹ ≤ (x⁻¹)⁻¹ := by simpa [inv_inv] using hx.1
    have := le_inv_of_le_inv₀ (inv_pos.mpr hb0) hx1'
    simpa [inv_inv] using this

theorem cont_N_ge_one {θ b : ℝ} (hθ : 0 < θ) (hb : 1 + θ ≤ b) :
    ContinuousOn Nfun (uIcc (1 + θ) b) := by
  rw [uIcc_of_le hb]
  unfold Nfun
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const continuousOn_id fun υ hυ =>
      Or.inl (ne_of_gt (lt_of_lt_of_le (by linarith) hυ.1))
  · apply ContinuousOn.sub
    · exact ContinuousOn.rpow_const continuousOn_id fun υ hυ =>
        Or.inl (ne_of_gt (lt_of_lt_of_le (by linarith) hυ.1))
    · refine (continuous_abs.comp_continuousOn
          (continuousOn_id.sub continuousOn_const)).rpow_const ?_
      intro υ hυ
      have : (1 : ℝ) < υ := lt_of_lt_of_le (by linarith) hυ.1
      exact Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt this)))

/-- Compact substitution: `∫_{1+θ}^b N = ∫_{1/b}^{1/(1+θ)}` tail. -/
theorem integral_N_subst {θ b : ℝ} (hθ : 0 < θ) (hb : 1 + θ ≤ b) :
    (∫ υ in (1 + θ)..b, Nfun υ) =
      ∫ w in (b⁻¹)..((1 + θ)⁻¹), tailIntegrand w := by
  have hb0 : 0 < b := lt_of_lt_of_le (by linarith) hb
  have hθ1 : 0 < 1 + θ := by linarith
  have hhi : b⁻¹ ≤ (1 + θ)⁻¹ := inv_anti₀ hθ1 hb
  have hf : ∀ x ∈ uIcc (b⁻¹) ((1 + θ)⁻¹),
      HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hhi] at hx
    exact hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hb0) hx.1))
  have hf' : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (uIcc (b⁻¹) ((1 + θ)⁻¹)) := by
    rw [uIcc_of_le hhi]
    refine ContinuousOn.neg ?_
    refine (continuousOn_id.pow 2).inv₀ ?_
    intro x hx
    exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le (inv_pos.mpr hb0) hx.1))
  have hg : ContinuousOn Nfun ((fun t : ℝ => t⁻¹) '' uIcc (b⁻¹) ((1 + θ)⁻¹)) :=
    (cont_N_ge_one hθ hb).mono (inv_maps_window hθ hb)
  have hcomp :=
    intervalIntegral.integral_comp_mul_deriv' (f := fun t : ℝ => t⁻¹)
      (f' := fun x : ℝ => -(x ^ 2)⁻¹) (g := Nfun) hf hf' hg
  have hcomp' :
      (∫ w in (b⁻¹)..((1 + θ)⁻¹), Nfun w⁻¹ * (-(w ^ 2)⁻¹)) =
        ∫ υ in b..(1 + θ), Nfun υ := by
    simpa [Function.comp, inv_inv] using hcomp
  have hflip :
      (∫ υ in b..(1 + θ), Nfun υ) = -∫ υ in (1 + θ)..b, Nfun υ :=
    intervalIntegral.integral_symm _ _
  have htail : ∀ w ∈ uIcc (b⁻¹) ((1 + θ)⁻¹),
      Nfun w⁻¹ * (w ^ 2)⁻¹ = tailIntegrand w := by
    intro w hw
    rw [uIcc_of_le hhi] at hw
    have hw0 : 0 < w := lt_of_lt_of_le (inv_pos.mpr hb0) hw.1
    have hw1 : w < 1 := lt_of_le_of_lt hw.2 (inv_lt_one_of_one_lt₀ (by linarith))
    exact N_comp_inv hw0 hw1
  have heq :
      (∫ w in (b⁻¹)..((1 + θ)⁻¹), tailIntegrand w) =
        ∫ w in (b⁻¹)..((1 + θ)⁻¹), Nfun w⁻¹ * (w ^ 2)⁻¹ :=
    intervalIntegral.integral_congr fun w hw => (htail w hw).symm
  have hneg :
      (∫ w in (b⁻¹)..((1 + θ)⁻¹), Nfun w⁻¹ * (w ^ 2)⁻¹) =
        -∫ w in (b⁻¹)..((1 + θ)⁻¹), Nfun w⁻¹ * (-(w ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun w _ => by ring
  linarith [hcomp', hflip, heq, hneg]

theorem I56_window_J5 {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    I56window δ η =
      -((2 : ℝ) / 5) * J5window δ η +
        (6 / 5) * gFun δ *
          ((1 - η) ^ ((5 : ℝ) / 6) - δ ^ ((5 : ℝ) / 6)) -
        (6 / 5) * (1 - (1 - η) ^ ((5 : ℝ) / 6)) * (gFun (1 - η) - gFun δ) := by
  have hδη : δ ≤ 1 - η := by linarith
  have h1η : 1 - η < 1 := by linarith
  have hI := I56_window_eq hδ hη h
  have hrpow := integral_inner_rpow_neg_sixth (t := δ) (c := 1 - η) hδ hδη
  have hinter :
      (∫ t in δ..(1 - η),
          gderiv t * (∫ w in t..(1 - η), w ^ (-(1 : ℝ) / 6))) =
        (6 / 5) * ∫ t in δ..(1 - η),
          gderiv t * ((1 - η) ^ ((5 : ℝ) / 6) - t ^ ((5 : ℝ) / 6)) := by
    have hcongr : ∀ t ∈ uIcc δ (1 - η),
        gderiv t * (∫ w in t..(1 - η), w ^ (-(1 : ℝ) / 6)) =
          (6 / 5) * (gderiv t *
            ((1 - η) ^ ((5 : ℝ) / 6) - t ^ ((5 : ℝ) / 6))) := by
      intro t ht
      rw [uIcc_of_le hδη] at ht
      rw [integral_inner_rpow_neg_sixth (lt_of_lt_of_le hδ ht.1) ht.2]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  -- Split `(1-η)^{5/6} - t^{5/6} = (1 - t^{5/6}) - (1 - (1-η)^{5/6})`.
  have hsplit :
      (∫ t in δ..(1 - η),
          gderiv t * ((1 - η) ^ ((5 : ℝ) / 6) - t ^ ((5 : ℝ) / 6))) =
        (∫ t in δ..(1 - η), gderiv t * (1 - t ^ ((5 : ℝ) / 6))) -
          (1 - (1 - η) ^ ((5 : ℝ) / 6)) * (gFun (1 - η) - gFun δ) := by
    have hcongr : ∀ t ∈ uIcc δ (1 - η),
        gderiv t * ((1 - η) ^ ((5 : ℝ) / 6) - t ^ ((5 : ℝ) / 6)) =
          gderiv t * (1 - t ^ ((5 : ℝ) / 6)) -
            (1 - (1 - η) ^ ((5 : ℝ) / 6)) * gderiv t := by
      intro t _; ring
    have hintA : IntervalIntegrable
        (fun t : ℝ => gderiv t * (1 - t ^ ((5 : ℝ) / 6))) volume δ (1 - η) := by
      have hc : ContinuousOn
          (fun t : ℝ => gderiv t * (1 - t ^ ((5 : ℝ) / 6))) (uIcc δ (1 - η)) := by
        have hG : ContinuousOn gderiv (uIcc δ (1 - η)) := by
          rw [uIcc_of_le hδη]
          unfold gderiv
          exact continuousOn_const.mul
            (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
              fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0))
        exact hG.mul (continuousOn_const.sub
          (ContinuousOn.rpow_const continuousOn_id fun t ht =>
            Or.inl (by
              rw [uIcc_of_le hδη] at ht
              exact ne_of_gt (lt_of_lt_of_le hδ ht.1))))
      exact hc.intervalIntegrable
    have hintB : IntervalIntegrable gderiv volume δ (1 - η) := by
      have hc : ContinuousOn gderiv (uIcc δ (1 - η)) := by
        rw [uIcc_of_le hδη]
        unfold gderiv
        exact continuousOn_const.mul
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0))
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hintA (hintB.const_mul _),
      intervalIntegral.integral_const_mul, gFun_ftc hδ hδη h1η]
  have hJ :
      (∫ t in δ..(1 - η), gderiv t * (1 - t ^ ((5 : ℝ) / 6))) =
        -((1 : ℝ) / 3) * J5window δ η := by
    have hcongr : ∀ t ∈ uIcc δ (1 - η),
        gderiv t * (1 - t ^ ((5 : ℝ) / 6)) = -((1 : ℝ) / 3) * J5integrand t :=
      fun t _ => gderiv_J5
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    rfl
  simp only [I56window] at hI ⊢
  rw [hI, hrpow, hinter, hsplit, hJ]
  ring

theorem Itail_window_Jm {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    Itailwindow δ η =
      (2 : ℝ) * Jmwindow δ η +
        (6 : ℝ) * gFun δ *
          (δ ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6)) -
        (6 : ℝ) * ((1 - η) ^ (-(1 : ℝ) / 6) - 1) * (gFun (1 - η) - gFun δ) := by
  have hδη : δ ≤ 1 - η := by linarith
  have h1η : 1 - η < 1 := by linarith
  have hI := Itail_window_eq hδ hη h
  have hinter :
      (∫ t in δ..(1 - η),
          gderiv t * (∫ w in t..(1 - η), w ^ (-(7 : ℝ) / 6))) =
        (6 : ℝ) * ∫ t in δ..(1 - η),
          gderiv t * (t ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6)) := by
    have hcongr : ∀ t ∈ uIcc δ (1 - η),
        gderiv t * (∫ w in t..(1 - η), w ^ (-(7 : ℝ) / 6)) =
          (6 : ℝ) * (gderiv t *
            (t ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6))) := by
      intro t ht
      rw [uIcc_of_le hδη] at ht
      rw [integral_inner_rpow_neg_seven (lt_of_lt_of_le hδ ht.1) ht.2]
      ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hsplit :
      (∫ t in δ..(1 - η),
          gderiv t * (t ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6))) =
        (∫ t in δ..(1 - η), gderiv t * (t ^ (-(1 : ℝ) / 6) - 1)) -
          ((1 - η) ^ (-(1 : ℝ) / 6) - 1) * (gFun (1 - η) - gFun δ) := by
    have hcongr : ∀ t ∈ uIcc δ (1 - η),
        gderiv t * (t ^ (-(1 : ℝ) / 6) - (1 - η) ^ (-(1 : ℝ) / 6)) =
          gderiv t * (t ^ (-(1 : ℝ) / 6) - 1) -
            ((1 - η) ^ (-(1 : ℝ) / 6) - 1) * gderiv t := by
      intro t _; ring
    have hintA : IntervalIntegrable
        (fun t : ℝ => gderiv t * (t ^ (-(1 : ℝ) / 6) - 1)) volume δ (1 - η) := by
      have hc : ContinuousOn
          (fun t : ℝ => gderiv t * (t ^ (-(1 : ℝ) / 6) - 1)) (uIcc δ (1 - η)) := by
        have hG : ContinuousOn gderiv (uIcc δ (1 - η)) := by
          rw [uIcc_of_le hδη]
          unfold gderiv
          exact continuousOn_const.mul
            (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
              fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0))
        exact hG.mul
          ((ContinuousOn.rpow_const continuousOn_id fun t ht =>
              Or.inl (by
                rw [uIcc_of_le hδη] at ht
                exact ne_of_gt (lt_of_lt_of_le hδ ht.1))).sub
            continuousOn_const)
      exact hc.intervalIntegrable
    have hintB : IntervalIntegrable gderiv volume δ (1 - η) := by
      have hc : ContinuousOn gderiv (uIcc δ (1 - η)) := by
        rw [uIcc_of_le hδη]
        unfold gderiv
        exact continuousOn_const.mul
          (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0))
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hintA (hintB.const_mul _),
      intervalIntegral.integral_const_mul, gFun_ftc hδ hδη h1η]
  have hJ :
      (∫ t in δ..(1 - η), gderiv t * (t ^ (-(1 : ℝ) / 6) - 1)) =
        ((1 : ℝ) / 3) * Jmwindow δ η := by
    have hcongr : ∀ t ∈ uIcc δ (1 - η),
        gderiv t * (t ^ (-(1 : ℝ) / 6) - 1) = ((1 : ℝ) / 3) * Jmintegrand t :=
      fun t _ => gderiv_Jm
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    rfl
  have hrpow := integral_inner_rpow_neg_seven (t := δ) (c := 1 - η) hδ hδη
  simp only [Itailwindow] at hI ⊢
  rw [hI, hrpow, hinter, hsplit, hJ]
  ring

/-! ## Comparison bounds for integrability -/

theorem one_sub_rpow_five_sixths_le {t : ℝ} (ht : (1 : ℝ) / 2 ≤ t) (ht1 : t < 1) :
    1 - t ^ ((5 : ℝ) / 6) ≤ 2 * (1 - t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have h1t : 0 < 1 - t := by linarith
  let f : ℝ → ℝ := fun x => x ^ ((5 : ℝ) / 6)
  let f' : ℝ → ℝ := fun x => ((5 : ℝ) / 6) * x ^ (-(1 : ℝ) / 6)
  have hcont : ContinuousOn f (Icc t 1) :=
    ContinuousOn.rpow_const continuousOn_id
      fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ht0 hx.1))
  have hderiv : ∀ x ∈ Ioo t 1, HasDerivAt f (f' x) x := by
    intro x hx
    have := Real.hasDerivAt_rpow_const (p := (5 : ℝ) / 6) (x := x)
      (Or.inl (ne_of_gt (lt_trans ht0 hx.1)))
    convert this using 1
    simp only [f']
    ring
  obtain ⟨ξ, hξI, hξ⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : t < 1) hcont hderiv
  have hlen : (1 : ℝ) - t ≠ 0 := ne_of_gt h1t
  have hM : f 1 - f t = f' ξ * (1 - t) := by
    rw [hξ]
    field_simp [hlen]
  have h1 : (1 : ℝ) ^ ((5 : ℝ) / 6) = 1 := Real.one_rpow _
  have hrew : 1 - t ^ ((5 : ℝ) / 6) = ((5 : ℝ) / 6) * ξ ^ (-(1 : ℝ) / 6) * (1 - t) := by
    simp only [f, f'] at hM
    linarith [h1]
  have hξ0 : 0 < ξ := lt_trans ht0 hξI.1
  have hhalf : (1 : ℝ) / 2 ≤ ξ := le_trans ht (le_of_lt hξI.1)
  have hpow : ξ ^ (-(1 : ℝ) / 6) ≤ (2 : ℝ) ^ ((1 : ℝ) / 6) := by
    have := Real.rpow_le_rpow_of_exponent_nonpos (z := -(1 : ℝ) / 6)
      (by norm_num : (0 : ℝ) < 1 / 2) hhalf (by norm_num)
    rwa [half_neg_sixth] at this
  have hxi2 : ξ ^ (-(1 : ℝ) / 6) ≤ 2 := le_trans hpow two_sixth_le_two
  have hcoef : ((5 : ℝ) / 6) * ξ ^ (-(1 : ℝ) / 6) ≤ 2 := by
    have : ((5 : ℝ) / 6) * ξ ^ (-(1 : ℝ) / 6) ≤ ((5 : ℝ) / 6) * 2 :=
      mul_le_mul_of_nonneg_left hxi2 (by norm_num)
    linarith
  have h1tn : 0 ≤ 1 - t := le_of_lt h1t
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hcoef h1tn

theorem rpow_neg_sixth_sub_one_le {t : ℝ} (ht : (1 : ℝ) / 2 ≤ t) (ht1 : t < 1) :
    t ^ (-(1 : ℝ) / 6) - 1 ≤ 2 * (1 - t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have h1t : 0 < 1 - t := by linarith
  let f : ℝ → ℝ := fun x => x ^ (-(1 : ℝ) / 6)
  let f' : ℝ → ℝ := fun x => (-(1 : ℝ) / 6) * x ^ (-(7 : ℝ) / 6)
  have hcont : ContinuousOn f (Icc t 1) :=
    ContinuousOn.rpow_const continuousOn_id
      fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le ht0 hx.1))
  have hderiv : ∀ x ∈ Ioo t 1, HasDerivAt f (f' x) x := by
    intro x hx
    have := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 6) (x := x)
      (Or.inl (ne_of_gt (lt_trans ht0 hx.1)))
    convert this using 1
    simp only [f']
    ring
  obtain ⟨ξ, hξI, hξ⟩ :=
    exists_hasDerivAt_eq_slope f f' (by linarith : t < 1) hcont hderiv
  have hlen : (1 : ℝ) - t ≠ 0 := ne_of_gt h1t
  have hM : f 1 - f t = f' ξ * (1 - t) := by
    rw [hξ]
    field_simp [hlen]
  have h1 : (1 : ℝ) ^ (-(1 : ℝ) / 6) = 1 := Real.one_rpow _
  have hrew : 1 - t ^ (-(1 : ℝ) / 6) =
      (-(1 : ℝ) / 6) * ξ ^ (-(7 : ℝ) / 6) * (1 - t) := by
    simp only [f, f'] at hM
    linarith [h1]
  have hξ0 : 0 < ξ := lt_trans ht0 hξI.1
  have hhalf : (1 : ℝ) / 2 ≤ ξ := le_trans ht (le_of_lt hξI.1)
  have hpow : ξ ^ (-(7 : ℝ) / 6) ≤ ((1 : ℝ) / 2) ^ (-(7 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_nonpos (z := -(7 : ℝ) / 6)
      (by norm_num : (0 : ℝ) < 1 / 2) hhalf (by norm_num)
  have hhalf_inv : ((1 : ℝ) / 2) ^ (-(7 : ℝ) / 6) = (2 : ℝ) ^ ((7 : ℝ) / 6) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have h1 : ((1 : ℝ) / 2) ^ (-(7 : ℝ) / 6) =
        (1 : ℝ) ^ (-(7 : ℝ) / 6) / (2 : ℝ) ^ (-(7 : ℝ) / 6) :=
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt h2) _
    rw [h1, Real.one_rpow]
    have hne : (2 : ℝ) ^ (-(7 : ℝ) / 6) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos h2 _)
    field_simp [hne]
    rw [← Real.rpow_add h2]
    norm_num
  have h2 : (2 : ℝ) ^ ((7 : ℝ) / 6) ≤ 4 := by
    have : (2 : ℝ) ^ ((7 : ℝ) / 6) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rwa [h4] at this
  have hxi : ξ ^ (-(7 : ℝ) / 6) ≤ 4 :=
    le_trans hpow (hhalf_inv.trans_le h2)
  have hgoal : t ^ (-(1 : ℝ) / 6) - 1 =
      ((1 : ℝ) / 6) * ξ ^ (-(7 : ℝ) / 6) * (1 - t) := by
    linarith [hrew]
  have hcoef : ((1 : ℝ) / 6) * ξ ^ (-(7 : ℝ) / 6) ≤ 2 := by
    have : ((1 : ℝ) / 6) * ξ ^ (-(7 : ℝ) / 6) ≤ ((1 : ℝ) / 6) * 4 :=
      mul_le_mul_of_nonneg_left hxi (by norm_num)
    linarith
  have h1tn : 0 ≤ 1 - t := le_of_lt h1t
  rw [hgoal]
  exact mul_le_mul_of_nonneg_right hcoef h1tn

theorem gFun_abs_le_of_le_half {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    |gFun w| ≤ 2 * w := by
  have h1w : (1 : ℝ) / 2 ≤ 1 - w := by linarith
  have hw1 : w < 1 := by linarith
  have hpos : 0 < 1 - w := by linarith
  -- `(1-w)^{-1/3} - 1 = ∫_0^w (1/3)(1-t)^{-4/3} dt ≤ (1/3)·2^{4/3} w ≤ 2w`.
  have hder : HasDerivAt (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 3))
      ((1 / 3) * (1 - w) ^ (-(4 : ℝ) / 3)) w :=
    hasDerivAt_one_sub_rpow hw1
  have hg : gFun w = 1 - (1 - w) ^ (-(1 : ℝ) / 3) := rfl
  have hge : 1 ≤ (1 - w) ^ (-(1 : ℝ) / 3) := by
    have : (1 - w) ^ (-(1 : ℝ) / 3) ≥ (1 : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by linarith : (0 : ℝ) < 1 - w)
        (by linarith : 1 - w ≤ 1) (by norm_num)
    simpa [Real.one_rpow] using this
  have habs : |gFun w| = (1 - w) ^ (-(1 : ℝ) / 3) - 1 := by
    rw [hg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
  by_cases hwz : w = 0
  · simp only [hwz, gFun, sub_zero, Real.one_rpow, sub_self, abs_zero, mul_zero, le_refl]
  have hwpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hwz)
  let f : ℝ → ℝ := fun t => (1 - t) ^ (-(1 : ℝ) / 3)
  let f' : ℝ → ℝ := fun t => (1 / 3) * (1 - t) ^ (-(4 : ℝ) / 3)
  have hcont : ContinuousOn f (Icc 0 w) := by
    unfold f
    apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    intro t ht
    exact Or.inl (by linarith [ht.2, hw1] : (1 : ℝ) - t ≠ 0)
  have hderiv : ∀ t ∈ Ioo 0 w, HasDerivAt f (f' t) t := by
    intro t ht
    exact hasDerivAt_one_sub_rpow (lt_trans ht.2 hw1)
  obtain ⟨ξ, hξI, hξ⟩ :=
    exists_hasDerivAt_eq_slope f f' hwpos hcont hderiv
  have hwne : w ≠ 0 := ne_of_gt hwpos
  have hM : f w - f 0 = f' ξ * w := by
    have : (f w - f 0) / (w - 0) = f' ξ := hξ.symm
    rw [sub_zero] at this
    field_simp [hwne] at this
    linarith
  have h0 : f 0 = 1 := by simp only [f, sub_zero, Real.one_rpow]
  have hrew : (1 - w) ^ (-(1 : ℝ) / 3) - 1 =
      (1 / 3) * (1 - ξ) ^ (-(4 : ℝ) / 3) * w := by
    have hM' : (1 - w) ^ (-(1 : ℝ) / 3) - 1 =
        (1 / 3) * (1 - ξ) ^ (-(4 : ℝ) / 3) * w := by
      simpa [f, f', h0] using hM
    exact hM'
  have hξle : ξ ≤ 1 / 2 := le_trans (le_of_lt hξI.2) hw
  have h1ξ : (1 : ℝ) / 2 ≤ 1 - ξ := by linarith [hξI.1]
  have hpow : (1 - ξ) ^ (-(4 : ℝ) / 3) ≤ ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by linarith : (0 : ℝ) < 1 / 2) h1ξ
      (by norm_num)
  have hhalf_inv : ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have h1 : ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) =
        (1 : ℝ) ^ (-(4 : ℝ) / 3) / (2 : ℝ) ^ (-(4 : ℝ) / 3) :=
      Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt h2) _
    rw [h1, Real.one_rpow]
    have hne : (2 : ℝ) ^ (-(4 : ℝ) / 3) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos h2 _)
    field_simp [hne]
    rw [← Real.rpow_add h2]
    norm_num
  have h2 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
    have : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rwa [h4] at this
  have hxi : (1 - ξ) ^ (-(4 : ℝ) / 3) ≤ 4 :=
    le_trans hpow (hhalf_inv.trans_le h2)
  have hcoef : (1 / 3) * (1 - ξ) ^ (-(4 : ℝ) / 3) ≤ 2 := by
    have : (1 / 3) * (1 - ξ) ^ (-(4 : ℝ) / 3) ≤ (1 / 3) * 4 :=
      mul_le_mul_of_nonneg_left hxi (by norm_num)
    linarith
  rw [habs, hrew]
  exact mul_le_mul_of_nonneg_right hcoef hw0

/-! ## Integrability of the Fubini kernels on `[0,1]` -/

theorem cont_J5_left : ContinuousOn J5integrand (Icc (0 : ℝ) (1 / 2)) := by
  unfold J5integrand
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)
  · exact continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id fun t ht =>
      (lt_or_eq_of_le ht.1).elim (fun h => Or.inl (ne_of_gt h))
        fun h => Or.inr (by norm_num : (0 : ℝ) ≤ 5 / 6))

theorem intervalIntegrable_J5_left :
    IntervalIntegrable J5integrand volume 0 (1 / 2) := by
  have hc : ContinuousOn J5integrand (uIcc (0 : ℝ) (1 / 2)) := by
    rw [uIcc_of_le (by norm_num)]
    exact cont_J5_left
  exact hc.intervalIntegrable

theorem intervalIntegrable_one_sub_neg_third :
    IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 3)) volume (1 / 2) 1 := by
  have h : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' := h.comp_sub_left (1 : ℝ)
  have h1 : (1 : ℝ) - 0 = 1 := by ring
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, h2] at h'
  exact h'.symm

theorem abs_J5_right {t : ℝ} (ht : (1 : ℝ) / 2 ≤ t) (ht1 : t < 1) :
    |J5integrand t| ≤ 2 * (1 - t) ^ (-(1 : ℝ) / 3) := by
  have h1t : 0 < 1 - t := by linarith
  have hpow : 0 ≤ (1 - t) ^ (-(4 : ℝ) / 3) := (Real.rpow_pos_of_pos h1t _).le
  have hnum : 0 ≤ 1 - t ^ ((5 : ℝ) / 6) := by
    have : t ^ ((5 : ℝ) / 6) ≤ (1 : ℝ) ^ ((5 : ℝ) / 6) :=
      Real.rpow_le_rpow (lt_of_lt_of_le (by norm_num) ht).le (le_of_lt ht1) (by norm_num)
    simpa [Real.one_rpow] using sub_nonneg.mpr this
  have habs : |J5integrand t| =
      (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t ^ ((5 : ℝ) / 6)) := by
    simp only [J5integrand]
    rw [abs_mul, abs_of_nonneg hpow, abs_of_nonneg hnum]
  have hle := one_sub_rpow_five_sixths_le ht ht1
  have h1tn : 0 ≤ 1 - t := le_of_lt h1t
  have : (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t ^ ((5 : ℝ) / 6)) ≤
      (1 - t) ^ (-(4 : ℝ) / 3) * (2 * (1 - t)) :=
    mul_le_mul_of_nonneg_left hle hpow
  have hsum : -(4 : ℝ) / 3 + 1 = -(1 : ℝ) / 3 := by ring
  have hpow' : (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t) =
      (1 - t) ^ (-(1 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one (1 - t)]
    rw [← Real.rpow_add h1t, hsum]
  rw [habs]
  calc
    (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t ^ ((5 : ℝ) / 6))
        ≤ (1 - t) ^ (-(4 : ℝ) / 3) * (2 * (1 - t)) := this
    _ = 2 * ((1 - t) ^ (-(4 : ℝ) / 3) * (1 - t)) := by ring
    _ = 2 * (1 - t) ^ (-(1 : ℝ) / 3) := by rw [hpow']

theorem cont_J5_right_oo : ContinuousOn J5integrand (Ioo (1 / 2 : ℝ) 1) := by
  unfold J5integrand
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)
  · exact continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
      fun t ht => Or.inl (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht.1)))

theorem intervalIntegrable_J5_right :
    IntervalIntegrable J5integrand volume (1 / 2) 1 := by
  have hab : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hbound : IntervalIntegrable
      (fun t : ℝ => (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3)) volume (1 / 2) 1 :=
    intervalIntegrable_one_sub_neg_third.const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn (fun t : ℝ => (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3))
      (Ioc (1 / 2) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable J5integrand (volume.restrict (Ioc (1 / 2) 1)) := by
    have hc := cont_J5_right_oo.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    have hμ : volume.restrict (Ioc (1 / 2 : ℝ) 1) =
        volume.restrict (Ioo (1 / 2 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hμ]
  have hnorm : ∀ᵐ t ∂volume.restrict (Ioc (1 / 2) 1),
      ‖J5integrand t‖ ≤ (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have : |J5integrand t| ≤ 2 * (1 - t) ^ (-(1 : ℝ) / 3) := by
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · rw [h1]
        simp only [J5integrand, sub_self, Real.zero_rpow (by norm_num : (-(4 : ℝ) / 3) ≠ 0),
          Real.one_rpow, sub_self, mul_zero, abs_zero, Real.zero_rpow
            (by norm_num : (-(1 : ℝ) / 3) ≠ 0), mul_zero, le_refl]
      · exact abs_J5_right (le_of_lt ht.1) h1
    simpa [Real.norm_eq_abs] using this
  exact hg.mono' hmeas hnorm

theorem intervalIntegrable_J5 : IntervalIntegrable J5integrand volume 0 1 :=
  intervalIntegrable_J5_left.trans intervalIntegrable_J5_right

theorem abs_Jm_right {t : ℝ} (ht : (1 : ℝ) / 2 ≤ t) (ht1 : t < 1) :
    |Jmintegrand t| ≤ 2 * (1 - t) ^ (-(1 : ℝ) / 3) := by
  have h1t : 0 < 1 - t := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hpow : 0 ≤ (1 - t) ^ (-(4 : ℝ) / 3) := (Real.rpow_pos_of_pos h1t _).le
  have hnum : 0 ≤ t ^ (-(1 : ℝ) / 6) - 1 :=
    sub_nonneg.mpr <|
      (Real.one_rpow (-(1 : ℝ) / 6)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_nonpos ht0 (le_of_lt ht1) (by norm_num))
  have habs : |Jmintegrand t| =
      (1 - t) ^ (-(4 : ℝ) / 3) * (t ^ (-(1 : ℝ) / 6) - 1) := by
    simp only [Jmintegrand]
    have : |1 - t ^ (-(1 : ℝ) / 6)| = t ^ (-(1 : ℝ) / 6) - 1 := by
      rw [abs_sub_comm, abs_of_nonneg hnum]
    rw [abs_mul, abs_of_nonneg hpow, this]
  have hle := rpow_neg_sixth_sub_one_le ht ht1
  have hsum : -(4 : ℝ) / 3 + 1 = -(1 : ℝ) / 3 := by ring
  have hpow' : (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t) =
      (1 - t) ^ (-(1 : ℝ) / 3) := by
    nth_rw 2 [← Real.rpow_one (1 - t)]
    rw [← Real.rpow_add h1t, hsum]
  rw [habs]
  calc
    (1 - t) ^ (-(4 : ℝ) / 3) * (t ^ (-(1 : ℝ) / 6) - 1)
        ≤ (1 - t) ^ (-(4 : ℝ) / 3) * (2 * (1 - t)) :=
          mul_le_mul_of_nonneg_left hle hpow
    _ = 2 * ((1 - t) ^ (-(4 : ℝ) / 3) * (1 - t)) := by ring
    _ = 2 * (1 - t) ^ (-(1 : ℝ) / 3) := by rw [hpow']

theorem cont_Jm_right_oo : ContinuousOn Jmintegrand (Ioo (1 / 2 : ℝ) 1) := by
  unfold Jmintegrand
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)
  · exact continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
      fun t ht => Or.inl (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht.1)))

theorem intervalIntegrable_Jm_right :
    IntervalIntegrable Jmintegrand volume (1 / 2) 1 := by
  have hab : (1 : ℝ) / 2 ≤ 1 := by norm_num
  have hbound : IntervalIntegrable
      (fun t : ℝ => (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3)) volume (1 / 2) 1 :=
    intervalIntegrable_one_sub_neg_third.const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn (fun t : ℝ => (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3))
      (Ioc (1 / 2) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable Jmintegrand (volume.restrict (Ioc (1 / 2) 1)) := by
    have hc := cont_Jm_right_oo.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    have hμ : volume.restrict (Ioc (1 / 2 : ℝ) 1) =
        volume.restrict (Ioo (1 / 2 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hμ]
  have hnorm : ∀ᵐ t ∂volume.restrict (Ioc (1 / 2) 1),
      ‖Jmintegrand t‖ ≤ (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have : |Jmintegrand t| ≤ 2 * (1 - t) ^ (-(1 : ℝ) / 3) := by
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · subst h1
        simp only [Jmintegrand, sub_self, Real.zero_rpow (by norm_num : (-(4 : ℝ) / 3) ≠ 0),
          Real.one_rpow, sub_self, mul_zero, abs_zero, Real.zero_rpow
            (by norm_num : (-(1 : ℝ) / 3) ≠ 0), mul_zero, le_refl]
      · exact abs_Jm_right (le_of_lt ht.1) h1
    simpa [Real.norm_eq_abs] using this
  exact hg.mono' hmeas hnorm

theorem cont_Jm_left_oo : ContinuousOn Jmintegrand (Ioo (0 : ℝ) (1 / 2)) := by
  unfold Jmintegrand
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)
  · exact continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
      fun t ht => Or.inl (ne_of_gt ht.1))

theorem abs_Jm_left {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 2) :
    |Jmintegrand t| ≤ 4 * (1 + t ^ (-(1 : ℝ) / 6)) := by
  have h1t : (1 : ℝ) / 2 ≤ 1 - t := by linarith
  have hden : 0 < 1 - t := by linarith
  have hpow : 0 ≤ (1 - t) ^ (-(4 : ℝ) / 3) := (Real.rpow_pos_of_pos hden _).le
  have hdenle : (1 - t) ^ (-(4 : ℝ) / 3) ≤ 4 := by
    have : (1 - t) ^ (-(4 : ℝ) / 3) ≤ ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by norm_num : (0 : ℝ) < 1 / 2) h1t (by norm_num)
    have hinv : ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      have h2 : (0 : ℝ) < 2 := by norm_num
      have h1 : ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) =
          (1 : ℝ) ^ (-(4 : ℝ) / 3) / (2 : ℝ) ^ (-(4 : ℝ) / 3) :=
        Real.div_rpow (by norm_num) (le_of_lt h2) _
      rw [h1, Real.one_rpow]
      have hne : (2 : ℝ) ^ (-(4 : ℝ) / 3) ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos h2 _)
      field_simp [hne]
      rw [← Real.rpow_add h2]
      norm_num
    have h4 : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
      have hle : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hsq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    exact le_trans this (hinv.trans_le h4)
  have hfac : |1 - t ^ (-(1 : ℝ) / 6)| ≤ 1 + t ^ (-(1 : ℝ) / 6) := by
    have hp : 0 ≤ t ^ (-(1 : ℝ) / 6) := (Real.rpow_pos_of_pos ht0 _).le
    have hadd := abs_add (1 : ℝ) (-(t ^ (-(1 : ℝ) / 6)))
    rw [← sub_eq_add_neg] at hadd
    rw [abs_neg, abs_one] at hadd
    rwa [abs_of_nonneg hp] at hadd
  simp only [Jmintegrand]
  rw [abs_mul, abs_of_nonneg hpow]
  exact mul_le_mul hdenle hfac (abs_nonneg _) (by linarith : (0 : ℝ) ≤ 4)

theorem intervalIntegrable_rpow_neg_sixth_half :
    IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 6)) volume 0 (1 / 2) :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

theorem intervalIntegrable_Jm_left :
    IntervalIntegrable Jmintegrand volume 0 (1 / 2) := by
  have hab : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hbound : IntervalIntegrable
      (fun t : ℝ => (4 : ℝ) * (1 + t ^ (-(1 : ℝ) / 6))) volume 0 (1 / 2) := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (1 / 2) :=
      intervalIntegrable_const
    exact (h1.add intervalIntegrable_rpow_neg_sixth_half).const_mul 4
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn (fun t : ℝ => (4 : ℝ) * (1 + t ^ (-(1 : ℝ) / 6)))
      (Ioc 0 (1 / 2)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable Jmintegrand (volume.restrict (Ioc 0 (1 / 2))) := by
    have hc := cont_Jm_left_oo.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    have hμ : volume.restrict (Ioc (0 : ℝ) (1 / 2)) =
        volume.restrict (Ioo (0 : ℝ) (1 / 2)) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hμ]
  have hnorm : ∀ᵐ t ∂volume.restrict (Ioc 0 (1 / 2)),
      ‖Jmintegrand t‖ ≤ (4 : ℝ) * (1 + t ^ (-(1 : ℝ) / 6)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have : |Jmintegrand t| ≤ 4 * (1 + t ^ (-(1 : ℝ) / 6)) :=
      abs_Jm_left ht.1 ht.2
    simpa [Real.norm_eq_abs] using this
  exact hg.mono' hmeas hnorm

theorem intervalIntegrable_Jm : IntervalIntegrable Jmintegrand volume 0 1 :=
  intervalIntegrable_Jm_left.trans intervalIntegrable_Jm_right

theorem Fanti_zero : Fanti 0 = -6 := by
  simp only [Fanti, sub_zero]
  rw [Real.zero_rpow (by norm_num : ((5 : ℝ) / 6) ≠ 0)]
  have h1 : (1 : ℝ) ^ (-(1 : ℝ) / 3) = 1 := Real.one_rpow _
  rw [h1]
  ring

theorem continuousOn_Fanti_left : ContinuousOn Fanti (Icc (0 : ℝ) (1 / 2)) := by
  unfold Fanti
  apply ContinuousOn.mul
  · apply ContinuousOn.mul continuousOn_const
    exact (ContinuousOn.rpow_const continuousOn_id fun t ht =>
      (eq_or_lt_of_le ht.1).elim
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 5 / 6))
        fun h => Or.inl (ne_of_gt h)).sub continuousOn_const
  · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun t ht => Or.inl (by linarith [ht.2] : (1 : ℝ) - t ≠ 0)

/-! ## Window splits and the identity `3 J₅ − 5 Jₘ = 6` -/

theorem intervalIntegrable_J5_subset {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable J5integrand volume a b :=
  intervalIntegrable_J5.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb) le_rfl

theorem intervalIntegrable_Jm_subset {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable Jmintegrand volume a b :=
  intervalIntegrable_Jm.mono (by
    rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Icc_subset_Icc ha hb) le_rfl

theorem J5_split {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    J5 = (∫ t in (0 : ℝ)..δ, J5integrand t) + J5window δ η +
      ∫ t in (1 - η)..1, J5integrand t := by
  have hδη : δ ≤ 1 - η := by linarith
  have h0 : IntervalIntegrable J5integrand volume 0 δ :=
    intervalIntegrable_J5_subset (by linarith) (by linarith) hδ.le
  have h1 : IntervalIntegrable J5integrand volume δ (1 - η) :=
    intervalIntegrable_J5_subset hδ.le (by linarith) hδη
  have h2 : IntervalIntegrable J5integrand volume (1 - η) 1 :=
    intervalIntegrable_J5_subset (by linarith) le_rfl (by linarith)
  have hadd := integral_add_adjacent_intervals h0 h1
  have hadd' := integral_add_adjacent_intervals (h0.trans h1) h2
  simp only [J5, J5window]
  linarith

theorem Jm_split {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    Jm = (∫ t in (0 : ℝ)..δ, Jmintegrand t) + Jmwindow δ η +
      ∫ t in (1 - η)..1, Jmintegrand t := by
  have hδη : δ ≤ 1 - η := by linarith
  have h0 : IntervalIntegrable Jmintegrand volume 0 δ :=
    intervalIntegrable_Jm_subset (by linarith) (by linarith) hδ.le
  have h1 : IntervalIntegrable Jmintegrand volume δ (1 - η) :=
    intervalIntegrable_Jm_subset hδ.le (by linarith) hδη
  have h2 : IntervalIntegrable Jmintegrand volume (1 - η) 1 :=
    intervalIntegrable_Jm_subset (by linarith) le_rfl (by linarith)
  have hadd := integral_add_adjacent_intervals h0 h1
  have hadd' := integral_add_adjacent_intervals (h0.trans h1) h2
  simp only [Jm, Jmwindow]
  linarith

theorem two_rpow_four_thirds_le_four : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
  have hle : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hsq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  linarith

theorem one_sub_neg_four_thirds_le_four {t : ℝ} (ht : t ≤ 1 / 2) (_ht1 : t < 1) :
    (1 - t) ^ (-(4 : ℝ) / 3) ≤ 4 := by
  have h1t : (1 : ℝ) / 2 ≤ 1 - t := by linarith
  have : (1 - t) ^ (-(4 : ℝ) / 3) ≤ ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) h1t (by norm_num)
  have hinv : ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hx : ((1 : ℝ) / 2) ^ (-(4 : ℝ) / 3) =
        (1 : ℝ) ^ (-(4 : ℝ) / 3) / (2 : ℝ) ^ (-(4 : ℝ) / 3) :=
      Real.div_rpow (by norm_num) (le_of_lt h2) _
    rw [hx, Real.one_rpow]
    have hne : (2 : ℝ) ^ (-(4 : ℝ) / 3) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos h2 _)
    field_simp [hne]
    rw [← Real.rpow_add h2]
    norm_num
  exact le_trans this (hinv.trans_le two_rpow_four_thirds_le_four)

theorem J5integrand_le_four {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    |J5integrand t| ≤ 4 := by
  have ht1 : t < 1 := by linarith
  have hden : 0 < 1 - t := by linarith
  have hpow0 : 0 ≤ (1 - t) ^ (-(4 : ℝ) / 3) := (Real.rpow_pos_of_pos hden _).le
  have hnum : 0 ≤ 1 - t ^ ((5 : ℝ) / 6) := by
    have : t ^ ((5 : ℝ) / 6) ≤ (1 : ℝ) :=
      Real.rpow_le_one ht0 (by linarith) (by norm_num)
    linarith
  have hpow := one_sub_neg_four_thirds_le_four ht ht1
  simp only [J5integrand]
  rw [abs_mul, abs_of_nonneg hpow0, abs_of_nonneg hnum]
  have hnum1 : 1 - t ^ ((5 : ℝ) / 6) ≤ 1 := by
    have : 0 ≤ t ^ ((5 : ℝ) / 6) := Real.rpow_nonneg ht0 _
    linarith
  calc
    (1 - t) ^ (-(4 : ℝ) / 3) * (1 - t ^ ((5 : ℝ) / 6))
        ≤ 4 * (1 - t ^ ((5 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_right hpow hnum
    _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hnum1 (by norm_num)
    _ = 4 := by ring

theorem J5_left_remainder {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |∫ t in (0 : ℝ)..δ, J5integrand t| ≤ 4 * δ := by
  have hf := intervalIntegrable_J5_subset (by linarith) (by linarith) hδ.le
  have hc : IntervalIntegrable (fun _ : ℝ => (4 : ℝ)) volume 0 δ :=
    intervalIntegrable_const
  have hmono :
      (∫ t in (0 : ℝ)..δ, |J5integrand t|) ≤ ∫ t in (0 : ℝ)..δ, (4 : ℝ) :=
    intervalIntegral.integral_mono_on hδ.le hf.abs hc fun t ht =>
      J5integrand_le_four ht.1 (le_trans ht.2 hδ1)
  have habs :
      |∫ t in (0 : ℝ)..δ, J5integrand t| ≤ ∫ t in (0 : ℝ)..δ, |J5integrand t| :=
    abs_integral_le_integral_abs hδ.le
  have hconst : (∫ t in (0 : ℝ)..δ, (4 : ℝ)) = 4 * δ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  linarith [habs, hmono, hconst]

theorem integral_one_sub_neg_third {η : ℝ} (_hη : 0 < η) (_hη1 : η ≤ 1 / 2) :
    (∫ t in (1 - η)..1, (1 - t) ^ (-(1 : ℝ) / 3)) =
      (3 / 2) * η ^ ((2 : ℝ) / 3) := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun u : ℝ => u ^ (-(1 : ℝ) / 3)) (d := (1 : ℝ)) (a := 1 - η) (b := 1)
  have h1 : (1 : ℝ) - 1 = 0 := by ring
  have h2 : (1 : ℝ) - (1 - η) = η := by ring
  rw [h1, h2] at h
  have hr := integral_rpow (r := -(1 : ℝ) / 3) (a := (0 : ℝ)) (b := η)
    (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
  have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 3 + 1) = 0 := by
    have : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
  rw [h, hr, h0, hden]
  have hne : (2 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

theorem J5_right_remainder {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    |∫ t in (1 - η)..1, J5integrand t| ≤ 3 * η ^ ((2 : ℝ) / 3) := by
  have hab : 1 - η ≤ 1 := by linarith
  have hf := intervalIntegrable_J5_subset (by linarith) le_rfl hab
  have hb : IntervalIntegrable
      (fun t : ℝ => (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3)) volume (1 - η) 1 :=
    (intervalIntegrable_one_sub_neg_third.mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl) le_rfl).const_mul 2
  have hmono :
      (∫ t in (1 - η)..1, |J5integrand t|) ≤
        ∫ t in (1 - η)..1, (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3) := by
    refine intervalIntegral.integral_mono_on hab hf.abs hb fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      simp only [J5integrand, sub_self, Real.zero_rpow (by norm_num : (-(4 : ℝ) / 3) ≠ 0),
        Real.one_rpow, mul_zero, abs_zero, Real.zero_rpow
          (by norm_num : (-(1 : ℝ) / 3) ≠ 0), mul_zero, le_refl]
    · exact abs_J5_right (le_trans (by linarith : (1 : ℝ) / 2 ≤ 1 - η) ht.1) h1
  have habs :
      |∫ t in (1 - η)..1, J5integrand t| ≤ ∫ t in (1 - η)..1, |J5integrand t| :=
    abs_integral_le_integral_abs hab
  have hmul :
      (∫ t in (1 - η)..1, (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3)) =
        2 * ∫ t in (1 - η)..1, (1 - t) ^ (-(1 : ℝ) / 3) :=
    intervalIntegral.integral_const_mul _ _
  have hinter := integral_one_sub_neg_third hη hη1
  have : 2 * ((3 / 2) * η ^ ((2 : ℝ) / 3)) = 3 * η ^ ((2 : ℝ) / 3) := by ring
  linarith [habs, hmono, hmul, hinter, this]

theorem integral_rpow_neg_sixth_zero {δ : ℝ} (_hδ : 0 < δ) :
    (∫ t in (0 : ℝ)..δ, t ^ (-(1 : ℝ) / 6)) = (6 / 5) * δ ^ ((5 : ℝ) / 6) := by
  have h := integral_rpow (r := -(1 : ℝ) / 6) (a := (0 : ℝ)) (b := δ)
    (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 6))
  have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 6 + 1) = 0 := by
    have : -(1 : ℝ) / 6 + 1 = (5 : ℝ) / 6 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : -(1 : ℝ) / 6 + 1 = (5 : ℝ) / 6 := by ring
  rw [h, h0, hden]
  have hne : (5 : ℝ) ≠ 0 := by norm_num
  field_simp
  ring

theorem Jmintegrand_zero : |Jmintegrand 0| ≤ 4 * (1 + (0 : ℝ) ^ (-(1 : ℝ) / 6)) := by
  have h0 : (0 : ℝ) ^ (-(1 : ℝ) / 6) = 0 := Real.zero_rpow (by norm_num)
  have hJ : Jmintegrand 0 = 1 := by
    simp only [Jmintegrand, sub_zero, Real.one_rpow, h0, sub_zero, mul_one]
  rw [hJ, h0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

theorem Jm_left_remainder {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |∫ t in (0 : ℝ)..δ, Jmintegrand t| ≤ 4 * δ + (24 / 5) * δ ^ ((5 : ℝ) / 6) := by
  have hf := intervalIntegrable_Jm_subset (by linarith) (by linarith) hδ.le
  have hb : IntervalIntegrable
      (fun t : ℝ => (4 : ℝ) * (1 + t ^ (-(1 : ℝ) / 6))) volume 0 δ := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 δ :=
      intervalIntegrable_const
    have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 6)) volume 0 δ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (h1.add hr).const_mul 4
  have hmono :
      (∫ t in (0 : ℝ)..δ, |Jmintegrand t|) ≤
        ∫ t in (0 : ℝ)..δ, (4 : ℝ) * (1 + t ^ (-(1 : ℝ) / 6)) :=
    intervalIntegral.integral_mono_on hδ.le hf.abs hb fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · rw [← h0]; exact Jmintegrand_zero
      · exact abs_Jm_left h0 (le_trans ht.2 hδ1)
  have habs :
      |∫ t in (0 : ℝ)..δ, Jmintegrand t| ≤ ∫ t in (0 : ℝ)..δ, |Jmintegrand t| :=
    abs_integral_le_integral_abs hδ.le
  have hmul :
      (∫ t in (0 : ℝ)..δ, (4 : ℝ) * (1 + t ^ (-(1 : ℝ) / 6))) =
        4 * ((∫ t in (0 : ℝ)..δ, (1 : ℝ)) +
          ∫ t in (0 : ℝ)..δ, t ^ (-(1 : ℝ) / 6)) := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 δ :=
      intervalIntegrable_const
    have hr : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 6)) volume 0 δ :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add h1 hr]
  have hone : (∫ t in (0 : ℝ)..δ, (1 : ℝ)) = δ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hrpow := integral_rpow_neg_sixth_zero hδ
  have : 4 * (δ + (6 / 5) * δ ^ ((5 : ℝ) / 6)) =
      4 * δ + (24 / 5) * δ ^ ((5 : ℝ) / 6) := by ring
  linarith [habs, hmono, hmul, hone, hrpow, this]

theorem Jm_right_remainder {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    |∫ t in (1 - η)..1, Jmintegrand t| ≤ 3 * η ^ ((2 : ℝ) / 3) := by
  have hab : 1 - η ≤ 1 := by linarith
  have hf := intervalIntegrable_Jm_subset (by linarith) le_rfl hab
  have hb : IntervalIntegrable
      (fun t : ℝ => (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3)) volume (1 - η) 1 :=
    (intervalIntegrable_one_sub_neg_third.mono (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
      exact Icc_subset_Icc (by linarith) le_rfl) le_rfl).const_mul 2
  have hmono :
      (∫ t in (1 - η)..1, |Jmintegrand t|) ≤
        ∫ t in (1 - η)..1, (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3) := by
    refine intervalIntegral.integral_mono_on hab hf.abs hb fun t ht => ?_
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]
      simp only [Jmintegrand, sub_self, Real.zero_rpow (by norm_num : (-(4 : ℝ) / 3) ≠ 0),
        Real.one_rpow, sub_self, mul_zero, abs_zero, Real.zero_rpow
          (by norm_num : (-(1 : ℝ) / 3) ≠ 0), mul_zero, le_refl]
    · exact abs_Jm_right (le_trans (by linarith : (1 : ℝ) / 2 ≤ 1 - η) ht.1) h1
  have habs :
      |∫ t in (1 - η)..1, Jmintegrand t| ≤ ∫ t in (1 - η)..1, |Jmintegrand t| :=
    abs_integral_le_integral_abs hab
  have hmul :
      (∫ t in (1 - η)..1, (2 : ℝ) * (1 - t) ^ (-(1 : ℝ) / 3)) =
        2 * ∫ t in (1 - η)..1, (1 - t) ^ (-(1 : ℝ) / 3) :=
    intervalIntegral.integral_const_mul _ _
  have hinter := integral_one_sub_neg_third hη hη1
  have : 2 * ((3 / 2) * η ^ ((2 : ℝ) / 3)) = 3 * η ^ ((2 : ℝ) / 3) := by ring
  linarith [habs, hmono, hmul, hinter, this]

theorem Fanti_add_six_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    |Fanti δ + 6| ≤ 18 * δ ^ ((5 : ℝ) / 6) := by
  have hpos : 0 < 1 - δ := by linarith
  have hge : 1 ≤ (1 - δ) ^ (-(1 : ℝ) / 3) := by
    have : (1 : ℝ) ^ (-(1 : ℝ) / 3) ≤ (1 - δ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by linarith : (0 : ℝ) < 1 - δ)
        (by linarith : 1 - δ ≤ 1) (by norm_num)
    simpa [Real.one_rpow] using this
  have hr : (1 - δ) ^ (-(1 : ℝ) / 3) - 1 ≤ 2 * δ := by
    have habs := gFun_abs_le_of_le_half hδ.le hδ1
    have : |gFun δ| = (1 - δ) ^ (-(1 : ℝ) / 3) - 1 := by
      simp only [gFun]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  have hr0 : 0 ≤ (1 - δ) ^ (-(1 : ℝ) / 3) - 1 := sub_nonneg.mpr hge
  have hF : Fanti δ + 6 =
      6 * (δ ^ ((5 : ℝ) / 6) +
        (δ ^ ((5 : ℝ) / 6) - 1) * ((1 - δ) ^ (-(1 : ℝ) / 3) - 1)) := by
    simp only [Fanti]
    ring
  have hδp : 0 ≤ δ ^ ((5 : ℝ) / 6) := (Real.rpow_pos_of_pos hδ _).le
  have hδle : δ ≤ δ ^ ((5 : ℝ) / 6) := by
    have h := Real.rpow_le_rpow_of_exponent_ge hδ (by linarith : δ ≤ 1)
      (by norm_num : (5 : ℝ) / 6 ≤ (1 : ℝ))
    rwa [Real.rpow_one] at h
  have hinner :
      |δ ^ ((5 : ℝ) / 6) +
          (δ ^ ((5 : ℝ) / 6) - 1) * ((1 - δ) ^ (-(1 : ℝ) / 3) - 1)| ≤
        δ ^ ((5 : ℝ) / 6) + 2 * δ := by
    have hadd := abs_add (δ ^ ((5 : ℝ) / 6))
      ((δ ^ ((5 : ℝ) / 6) - 1) * ((1 - δ) ^ (-(1 : ℝ) / 3) - 1))
    have hm : |(δ ^ ((5 : ℝ) / 6) - 1) * ((1 - δ) ^ (-(1 : ℝ) / 3) - 1)| ≤
        2 * δ := by
      rw [abs_mul, abs_of_nonneg hr0]
      have : |δ ^ ((5 : ℝ) / 6) - 1| = 1 - δ ^ ((5 : ℝ) / 6) := by
        have : δ ^ ((5 : ℝ) / 6) ≤ 1 := Real.rpow_le_one hδ.le (by linarith) (by norm_num)
        rw [abs_of_nonpos (sub_nonpos.mpr this), neg_sub]
      rw [this]
      nlinarith [hr, hr0, hδp]
    rw [abs_of_nonneg hδp] at hadd
    linarith [hadd, hm]
  have habsF : |Fanti δ + 6| =
      6 * |δ ^ ((5 : ℝ) / 6) +
        (δ ^ ((5 : ℝ) / 6) - 1) * ((1 - δ) ^ (-(1 : ℝ) / 3) - 1)| := by
    rw [hF, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  rw [habsF]
  have : 6 * (δ ^ ((5 : ℝ) / 6) + 2 * δ) ≤ 18 * δ ^ ((5 : ℝ) / 6) := by
    nlinarith [hδle, hδp]
  linarith [hinner]

theorem abs_sum6 (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  calc
    |a + b + c + d + e + f|
        ≤ |a + b + c + d + e| + |f| := abs_add _ _
    _ ≤ |a + b + c + d| + |e| + |f| := by linarith [abs_add (a + b + c + d) e]
    _ ≤ |a + b + c| + |d| + |e| + |f| := by linarith [abs_add (a + b + c) d]
    _ ≤ |a + b| + |c| + |d| + |e| + |f| := by linarith [abs_add (a + b) c]
    _ ≤ |a| + |b| + |c| + |d| + |e| + |f| := by linarith [abs_add a b]

theorem combo_window_eq {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1) :
    3 * J5window δ η - 5 * Jmwindow δ η = Fanti (1 - η) - Fanti δ := by
  have hδη : δ ≤ 1 - η := by linarith
  have hJ5 := intervalIntegrable_J5_subset hδ.le (by linarith) hδη
  have hJm := intervalIntegrable_Jm_subset hδ.le (by linarith) hδη
  have hsplit :
      3 * J5window δ η - 5 * Jmwindow δ η =
        ∫ t in δ..(1 - η), 3 * J5integrand t - 5 * Jmintegrand t := by
    simp only [J5window, Jmwindow]
    rw [← intervalIntegral.integral_const_mul (3 : ℝ),
      ← intervalIntegral.integral_const_mul (5 : ℝ),
      ← intervalIntegral.integral_sub (hJ5.const_mul 3) (hJm.const_mul 5)]
  rw [hsplit]
  exact Fanti_combo_window hδ hη h

theorem combo_eq_six_remainder {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (h : δ + η < 1)
    (hδ1 : δ ≤ 1 / 2) (hη1 : η ≤ 1 / 2) :
    |3 * J5 - 5 * Jm - 6| ≤
      34 * η ^ ((2 : ℝ) / 3) + 42 * δ ^ ((5 : ℝ) / 6) + 32 * δ := by
  have hJ5s := J5_split hδ hη h
  have hJms := Jm_split hδ hη h
  have hwin := combo_window_eq hδ hη h
  have hL5 := J5_left_remainder hδ hδ1
  have hR5 := J5_right_remainder hη hη1
  have hLm := Jm_left_remainder hδ hδ1
  have hRm := Jm_right_remainder hη hη1
  have hFη := Fanti_one_small hη hη1
  have hFδ := Fanti_add_six_bound hδ hδ1
  set L5 := ∫ t in (0 : ℝ)..δ, J5integrand t
  set R5 := ∫ t in (1 - η)..1, J5integrand t
  set Lm := ∫ t in (0 : ℝ)..δ, Jmintegrand t
  set Rm := ∫ t in (1 - η)..1, Jmintegrand t
  have hdecomp : 3 * J5 - 5 * Jm - 6 =
      Fanti (1 - η) + -(Fanti δ + 6) + 3 * L5 + 3 * R5 + -(5 * Lm) + -(5 * Rm) := by
    linarith
  have habs :
      |3 * J5 - 5 * Jm - 6| ≤
        |Fanti (1 - η)| + |Fanti δ + 6| + 3 * |L5| + 3 * |R5| + 5 * |Lm| + 5 * |Rm| := by
    rw [hdecomp]
    have h6 := abs_sum6 (Fanti (1 - η)) (-(Fanti δ + 6)) (3 * L5) (3 * R5)
      (-(5 * Lm)) (-(5 * Rm))
    simp only [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (3 : ℝ)),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (5 : ℝ))] at h6
    exact h6
  nlinarith [habs, hFη, hFδ, hL5, hR5, hLm, hRm]

theorem eq_zero_of_le_nat {x C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 4 ≤ n → |x| ≤ C * (n : ℝ) ^ (-((2 : ℝ) / 3))) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  have hx0 : 0 < |x| := abs_pos.mpr hx
  by_cases hC0 : C = 0
  · have := h 4 (le_refl _)
    simp [hC0] at this
    linarith [abs_nonneg x]
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  let t := (C / |x|) ^ ((3 : ℝ) / 2) + 4
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hn4 : 4 ≤ n := by
    have ht : (4 : ℝ) ≤ t := le_add_of_nonneg_left (by positivity)
    have : (4 : ℝ) ≤ n := le_trans ht (le_of_lt hn)
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn4)
  have hpow : (C / |x|) ^ ((3 : ℝ) / 2) < n :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num)) hn
  have hgt : C / |x| < (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hlt := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 2 / 3)
    have hre : ((C / |x|) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = C / |x| := by
      rw [← Real.rpow_mul (by positivity)]
      convert Real.rpow_one (C / |x|) using 2
      norm_num
    rwa [hre] at hlt
  have hbound := h n hn4
  have hlt : C * (n : ℝ) ^ (-((2 : ℝ) / 3)) < |x| := by
    have hform : (n : ℝ) ^ (-((2 : ℝ) / 3)) = ((n : ℝ) ^ ((2 : ℝ) / 3))⁻¹ :=
      Real.rpow_neg (Nat.cast_nonneg n) _
    rw [hform, ← div_eq_mul_inv]
    have hden : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn0 _
    have : C < |x| * (n : ℝ) ^ ((2 : ℝ) / 3) :=
      ((div_lt_iff₀ hx0).mp hgt).trans_eq (mul_comm _ _)
    exact (div_lt_iff₀ hden).mpr this
  linarith [hbound, hlt]

/-- Same vanishing criterion with the slower rate `n^{-1/6}` (window remainders
of `m₀` and of the tail near `υ=1`). -/
theorem eq_zero_of_le_nat_sixth {x C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, 4 ≤ n → |x| ≤ C * (n : ℝ) ^ (-((1 : ℝ) / 6))) : x = 0 := by
  by_cases hx : x = 0
  · exact hx
  have hx0 : 0 < |x| := abs_pos.mpr hx
  by_cases hC0 : C = 0
  · have := h 4 (le_refl _)
    simp [hC0] at this
    linarith [abs_nonneg x]
  have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
  let t := (C / |x|) ^ (6 : ℝ) + 4
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hn4 : 4 ≤ n := by
    have ht : (4 : ℝ) ≤ t := le_add_of_nonneg_left (by positivity)
    have : (4 : ℝ) ≤ n := le_trans ht (le_of_lt hn)
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn4)
  have hpow : (C / |x|) ^ (6 : ℝ) < n :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num)) hn
  have hgt : C / |x| < (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hlt := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 6)
    have hre : ((C / |x|) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) = C / |x| := by
      rw [← Real.rpow_mul (by positivity)]
      convert Real.rpow_one (C / |x|) using 2
      norm_num
    rwa [hre] at hlt
  have hbound := h n hn4
  have hlt : C * (n : ℝ) ^ (-((1 : ℝ) / 6)) < |x| := by
    have hform : (n : ℝ) ^ (-((1 : ℝ) / 6)) = ((n : ℝ) ^ ((1 : ℝ) / 6))⁻¹ :=
      Real.rpow_neg (Nat.cast_nonneg n) _
    rw [hform, ← div_eq_mul_inv]
    have hden : 0 < (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn0 _
    have : C < |x| * (n : ℝ) ^ ((1 : ℝ) / 6) :=
      ((div_lt_iff₀ hx0).mp hgt).trans_eq (mul_comm _ _)
    exact (div_lt_iff₀ hden).mpr this
  linarith [hbound, hlt]

theorem three_J5_sub_five_Jm_eq_six : 3 * J5 - 5 * Jm = 6 := by
  have hzero : 3 * J5 - 5 * Jm - 6 = 0 := by
    refine eq_zero_of_le_nat (C := (108 : ℝ)) (by norm_num) ?_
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
    have hrem := combo_eq_six_remainder hδ hδ hsum hδ1 hδ1
    have hle : 34 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) +
        42 * ((n : ℝ)⁻¹) ^ ((5 : ℝ) / 6) + 32 * (n : ℝ)⁻¹ ≤
          108 * (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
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

end LeanEhpD3.DeltaPrimeClose






