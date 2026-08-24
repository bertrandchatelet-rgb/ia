import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.BetaBound
import LeanEhpD3.GammaBeta
import LeanEhpD3.DeltaRoute2
import LeanEhpD3.DeltaRoute2Chord

/-!
# Theorem `Λ ≤ Λ♯` — chord comparison and Beta dictionary

(`proof_d3_en.md` Part VI §4)

Sorry-free fragment:

* Gamma identities `Beta32 = B(3/2,2/3)`, `Beta52 = B(5/2,2/3)`;
* definitions of `Λ` and the chord majorant integrand;
* pointwise chord comparison of integrands;
* change-of-variables for the incomplete Beta slices `x = a u`;
* conditional assembly `Λ ≤ Λ♯` once the majorant integral equals `Λ♯`
  (the three evaluated slices).
-/

namespace LeanEhpD3.DeltaRoute2

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.BetaBound LeanEhpD3.GammaBeta

/-! ## Recurrence matching the paper dictionary -/

theorem Beta32_eq_Gamma :
    Beta32 =
      Real.Gamma ((3 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) / Real.Gamma ((13 : ℝ) / 6) := by
  simp only [Beta32]
  exact B32_Gamma.symm

theorem Beta52_eq_Gamma :
    Beta52 =
      Real.Gamma ((5 : ℝ) / 2) * Real.Gamma ((2 : ℝ) / 3) / Real.Gamma ((19 : ℝ) / 6) := by
  simp only [Beta52]
  exact B52_Gamma.symm

theorem Beta32_def : Beta32 = ((3 : ℝ) / 7) * Beta := rfl
theorem Beta52_def : Beta52 = ((27 : ℝ) / 91) * Beta := rfl

/-! ## The integral `Λ` -/

/-- Integrand of `Λ(a)`. -/
noncomputable def lambdaIntegrand (a x : ℝ) : ℝ :=
  (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) * (1 - x) ^ (-(1 : ℝ) / 2)

/-- Chord majorant of `(1-x)^{-1/2}`. -/
noncomputable def chordMaj (a x : ℝ) : ℝ :=
  1 + x / 2 + mu a * x ^ 2

noncomputable def lambdaMajIntegrand (a x : ℝ) : ℝ :=
  (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) * chordMaj a x

/-- `Λ(a) = ∫₀ᵃ (a-x)^{-1/3} / (√x √(1-x)) dx`. -/
noncomputable def Lambda (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, lambdaIntegrand a x

theorem chord_integrand_le {a x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) (ha0 : 0 < a)
    (ha1 : a < 1) :
    lambdaIntegrand a x ≤ lambdaMajIntegrand a x := by
  have hchord := chord_lemma hx0 hxa ha0 ha1
  have hax : (0 : ℝ) ≤ a - x := by linarith
  have hxpow : (0 : ℝ) ≤ x ^ (-(1 : ℝ) / 2) := by
    rcases eq_or_lt_of_le hx0 with h | h
    · subst h; simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 2) ≠ 0)]
    · exact (Real.rpow_pos_of_pos h _).le
  have haxpow : (0 : ℝ) ≤ (a - x) ^ (-(1 : ℝ) / 3) := by
    rcases eq_or_lt_of_le hax with h | h
    · simp [show a - x = 0 by linarith, Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3) ≠ 0)]
    · exact (Real.rpow_pos_of_pos h _).le
  have hfac : (0 : ℝ) ≤ (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) :=
    mul_nonneg haxpow hxpow
  simp only [lambdaIntegrand, lambdaMajIntegrand, chordMaj]
  -- Reassociate to `(fac) * (1-x)^{-1/2}` vs `(fac) * chordMaj`
  have hre : (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) * (1 - x) ^ (-(1 : ℝ) / 2) =
      ((a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2)) * (1 - x) ^ (-(1 : ℝ) / 2) := by
    ring
  have hre' : (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2) * (1 + x / 2 + mu a * x ^ 2) =
      ((a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2)) * (1 + x / 2 + mu a * x ^ 2) := by
    ring
  rw [hre, hre']
  exact mul_le_mul_of_nonneg_left hchord hfac

/-! ## Change of variables `x = a u` -/

theorem power_slice_point {a u n : ℝ} (ha0 : 0 < a) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (a - a * u) ^ (-(1 : ℝ) / 3) * (a * u) ^ (n - (1 : ℝ) / 2) * a =
      a ^ (n + (1 : ℝ) / 6) *
        ((1 - u) ^ (-(1 : ℝ) / 3) * u ^ (n - (1 : ℝ) / 2)) := by
  have hau : a - a * u = a * (1 - u) := by ring
  rw [hau]
  have h1 : (a * (1 - u)) ^ (-(1 : ℝ) / 3) =
      a ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) :=
    mul_rpow ha0.le (by linarith)
  have h2 : (a * u) ^ (n - (1 : ℝ) / 2) =
      a ^ (n - (1 : ℝ) / 2) * u ^ (n - (1 : ℝ) / 2) :=
    mul_rpow ha0.le hu0
  rw [h1, h2]
  have hpow :
      a ^ (-(1 : ℝ) / 3) * a ^ (n - (1 : ℝ) / 2) * a = a ^ (n + (1 : ℝ) / 6) := by
    have e1 : a ^ (-(1 : ℝ) / 3) * a ^ (n - (1 : ℝ) / 2) =
        a ^ (-(1 : ℝ) / 3 + (n - (1 : ℝ) / 2)) :=
      (Real.rpow_add ha0 _ _).symm
    rw [e1, ← Real.rpow_add_one ha0.ne']
    congr 1
    ring
  calc
    a ^ (-(1 : ℝ) / 3) * (1 - u) ^ (-(1 : ℝ) / 3) *
          (a ^ (n - (1 : ℝ) / 2) * u ^ (n - (1 : ℝ) / 2)) * a
        = (a ^ (-(1 : ℝ) / 3) * a ^ (n - (1 : ℝ) / 2) * a) *
            ((1 - u) ^ (-(1 : ℝ) / 3) * u ^ (n - (1 : ℝ) / 2)) := by ring
    _ = a ^ (n + (1 : ℝ) / 6) *
            ((1 - u) ^ (-(1 : ℝ) / 3) * u ^ (n - (1 : ℝ) / 2)) := by rw [hpow]

/--
`∫₀ᵃ (a-x)^{-1/3} x^{n-1/2} dx = a^{n+1/6} ∫₀¹ (1-u)^{-1/3} u^{n-1/2} du`.
-/
theorem power_slice_subst {a n : ℝ} (ha0 : 0 < a) :
    (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ (n - (1 : ℝ) / 2)) =
      a ^ (n + (1 : ℝ) / 6) *
        ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 : ℝ) / 3) * u ^ (n - (1 : ℝ) / 2) := by
  have hscale :=
    intervalIntegral.smul_integral_comp_mul_left
      (f := fun x : ℝ => (a - x) ^ (-(1 : ℝ) / 3) * x ^ (n - (1 : ℝ) / 2))
      (c := a) (a := (0 : ℝ)) (b := (1 : ℝ))
  have hmul :
      (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ (n - (1 : ℝ) / 2)) =
        a * ∫ u in (0 : ℝ)..1,
          (a - a * u) ^ (-(1 : ℝ) / 3) * (a * u) ^ (n - (1 : ℝ) / 2) := by
    simpa [smul_eq_mul] using hscale.symm
  have hEqOn :
      EqOn
        (fun u : ℝ => (a - a * u) ^ (-(1 : ℝ) / 3) * (a * u) ^ (n - (1 : ℝ) / 2) * a)
        (fun u : ℝ =>
          a ^ (n + (1 : ℝ) / 6) *
            ((1 - u) ^ (-(1 : ℝ) / 3) * u ^ (n - (1 : ℝ) / 2)))
        (uIcc (0 : ℝ) 1) := by
    intro u hu
    have huI : u ∈ Icc (0 : ℝ) 1 := by
      rwa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact power_slice_point ha0 huI.1 huI.2
  have hint_scaled :
      (∫ u in (0 : ℝ)..1,
          (a - a * u) ^ (-(1 : ℝ) / 3) * (a * u) ^ (n - (1 : ℝ) / 2) * a) =
        ∫ u in (0 : ℝ)..1,
          a ^ (n + (1 : ℝ) / 6) *
            ((1 - u) ^ (-(1 : ℝ) / 3) * u ^ (n - (1 : ℝ) / 2)) :=
    intervalIntegral.integral_congr hEqOn
  -- Relating `a * ∫ f` to `∫ (f * a)`
  have hassoc :
      a * ∫ u in (0 : ℝ)..1,
          (a - a * u) ^ (-(1 : ℝ) / 3) * (a * u) ^ (n - (1 : ℝ) / 2) =
        ∫ u in (0 : ℝ)..1,
          (a - a * u) ^ (-(1 : ℝ) / 3) * (a * u) ^ (n - (1 : ℝ) / 2) * a := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    ring
  rw [hmul, hassoc, hint_scaled, intervalIntegral.integral_const_mul]

theorem unit_slice_eq_betaKernel (n : ℝ) :
    (fun u : ℝ => (1 - u) ^ (-(1 : ℝ) / 3) * u ^ (n - (1 : ℝ) / 2)) =
      fun u : ℝ => betaKernel (n + (1 : ℝ) / 2) ((2 : ℝ) / 3) u := by
  funext u
  simp only [betaKernel]
  have h1 : n + (1 : ℝ) / 2 - 1 = n - (1 : ℝ) / 2 := by ring
  have h2 : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by ring
  rw [h1, h2, mul_comm]

/-! ## Assembly `Λ ≤ Λ♯` -/

/--
If the chord majorant integrates to `Λ♯` and both integrands are interval-integrable,
then `Λ(a) ≤ Λ♯(a)`.
-/
theorem Lambda_le_LambdaSharp {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hintΛ : IntervalIntegrable (lambdaIntegrand a) volume 0 a)
    (hintM : IntervalIntegrable (lambdaMajIntegrand a) volume 0 a)
    (hmaj : (∫ x in (0 : ℝ)..a, lambdaMajIntegrand a x) = LambdaSharp a) :
    Lambda a ≤ LambdaSharp a := by
  have hle :
      (∫ x in (0 : ℝ)..a, lambdaIntegrand a x) ≤
        ∫ x in (0 : ℝ)..a, lambdaMajIntegrand a x := by
    refine intervalIntegral.integral_mono_on (le_of_lt ha0) hintΛ hintM ?_
    intro x hx
    exact chord_integrand_le hx.1 hx.2 ha0 ha1
  calc Lambda a
      = ∫ x in (0 : ℝ)..a, lambdaIntegrand a x := rfl
    _ ≤ ∫ x in (0 : ℝ)..a, lambdaMajIntegrand a x := hle
    _ = LambdaSharp a := hmaj

/--
Algebraic expansion: if the three incomplete Beta slices evaluate as in the paper,
the chord majorant integral equals `Λ♯`.
-/
theorem lambdaMaj_eq_LambdaSharp_of_slices {a : ℝ} (_ha0 : 0 < a)
    (h0 : (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2)) =
      a ^ ((1 : ℝ) / 6) * Beta)
    (h1 : (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) =
      a ^ ((7 : ℝ) / 6) * Beta32)
    (h2 : (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2)) =
      a ^ ((13 : ℝ) / 6) * Beta52)
    (hsplit :
      (∫ x in (0 : ℝ)..a, lambdaMajIntegrand a x) =
        (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ (-(1 : ℝ) / 2)) +
          (1 / 2) * (∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((1 : ℝ) / 2)) +
          mu a * ∫ x in (0 : ℝ)..a, (a - x) ^ (-(1 : ℝ) / 3) * x ^ ((3 : ℝ) / 2)) :
    (∫ x in (0 : ℝ)..a, lambdaMajIntegrand a x) = LambdaSharp a := by
  rw [hsplit, h0, h1, h2]
  simp only [LambdaSharp]
  ring

end LeanEhpD3.DeltaRoute2
