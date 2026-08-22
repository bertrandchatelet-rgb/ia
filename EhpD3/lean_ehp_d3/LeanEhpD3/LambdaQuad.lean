import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.TheoremZ
import LeanEhpD3.TheoremLambda
import LeanEhpD3.TheoremW

/-!
# Logarithmic quadrature `Λ_log` (`proof_d3_en.md` Part VI §3)

The closed form `Λ_log = log(16 S₊² S₋² / 9)` is taken as the *definition*
of the quadrature (the paper obtains it by evaluating the antiderivative
`ℱ(z)=log z − log(2+bz+2√P)` at the endpoints).  Lemma S applied to the
*actual* `S±` (not the model product in `u`) yields
`0 ≤ Λ_log ≤ log(256/9)`, hence `U_A + U_B(Λ_log) < 19/5` with no extra
hypothesis, on every `RealNorm`.
-/

namespace LeanEhpD3.LambdaQuad

open Real MeasureTheory Set intervalIntegral Filter Topology
open LeanEhpD3.TheoremZ LeanEhpD3.TheoremLambda

/-! ## Sign and comparison of `S±²` -/

theorem SplusSq_nonneg (p : RealNorm) : 0 ≤ SplusSq p.β₀ p.κ := by
  simp only [SplusSq]
  nlinarith [p.beta0_nonneg, Real.sqrt_nonneg (Pplus p.β₀ p.κ ((3 : ℝ) / 4))]

theorem SminusSq_nonneg (p : RealNorm) : 0 ≤ SminusSq p.β₀ p.κ := by
  simp only [SminusSq]
  nlinarith [p.beta0_nonneg, p.beta0_le_one,
    Real.sqrt_nonneg (Pminus p.β₀ p.κ ((3 : ℝ) / 4))]

theorem sq_one_add_sqrt {u : ℝ} (hu : 0 ≤ 1 + u) :
    (1 + √(1 + u)) ^ 2 = 2 + u + 2 * √(1 + u) := by
  have h : (1 + √(1 + u)) ^ 2 = 1 + 2 * √(1 + u) + √(1 + u) ^ 2 := by ring
  rw [h, Real.sq_sqrt hu]; ring

theorem SplusSq_le_square (p : RealNorm) :
    SplusSq p.β₀ p.κ ≤ (1 + √(1 + (3 / 4) * p.β₀)) ^ 2 := by
  have hu : 0 ≤ 1 + (3 / 4) * p.β₀ := by nlinarith [p.beta0_nonneg]
  have hP : Pplus p.β₀ p.κ ((3 : ℝ) / 4) ≤ 1 + (3 / 4) * p.β₀ := by
    simp only [Pplus]; nlinarith [sq_nonneg p.κ]
  have hroot := Real.sqrt_le_sqrt hP
  rw [sq_one_add_sqrt hu]
  simp only [SplusSq]
  linarith [hroot]

theorem SminusSq_le_square (p : RealNorm) :
    SminusSq p.β₀ p.κ ≤ (1 + √(1 - (3 / 4) * p.β₀)) ^ 2 := by
  have hu : 0 ≤ 1 - (3 / 4) * p.β₀ := by nlinarith [p.beta0_nonneg, p.beta0_le_one]
  have hP : Pminus p.β₀ p.κ ((3 : ℝ) / 4) ≤ 1 - (3 / 4) * p.β₀ := by
    simp only [Pminus]; nlinarith [sq_nonneg p.κ]
  have hroot := Real.sqrt_le_sqrt hP
  have hexp : (1 + √(1 - (3 / 4) * p.β₀)) ^ 2
      = 2 - (3 / 4) * p.β₀ + 2 * √(1 - (3 / 4) * p.β₀) := by
    simpa using sq_one_add_sqrt (u := -((3 / 4) * p.β₀)) hu
  rw [hexp]
  simp only [SminusSq]
  linarith [hroot]

/-- Lemma S for the actual endpoints: `S₊² S₋² ≤ 16`. -/
theorem S_product_le_sixteen (p : RealNorm) :
    SplusSq p.β₀ p.κ * SminusSq p.β₀ p.κ ≤ 16 := by
  set u := (3 / 4) * p.β₀
  have hu0 : 0 ≤ u := mul_nonneg (by norm_num) p.beta0_nonneg
  have hu1 : u ≤ (3 : ℝ) / 4 := by
    have hβ := p.beta0_le_one
    calc u = (3 / 4) * p.β₀ := rfl
      _ ≤ (3 / 4) * 1 := mul_le_mul_of_nonneg_left hβ (by norm_num)
      _ = 3 / 4 := by ring
  have hSp : SplusSq p.β₀ p.κ ≤ (1 + √(1 + u)) ^ 2 := by
    simpa [u] using SplusSq_le_square p
  have hSm : SminusSq p.β₀ p.κ ≤ (1 + √(1 - u)) ^ 2 := by
    simpa [u] using SminusSq_le_square p
  have hmul := mul_le_mul hSp hSm (SminusSq_nonneg p) (sq_nonneg _)
  have hexp : (1 + √(1 + u)) ^ 2 * (1 + √(1 - u)) ^ 2
      = ((1 + √(1 + u)) * (1 + √(1 - u))) ^ 2 := by ring
  have h16sq : ((1 + √(1 + u)) * (1 + √(1 - u))) ^ 2 ≤ 16 :=
    LeanEhpD3.TheoremLambda.S_product_le_sixteen hu0 hu1
  nlinarith [hmul, hexp, h16sq]

theorem S_product_ge_five_halves (p : RealNorm) :
    (5 : ℝ) / 2 ≤ SplusSq p.β₀ p.κ * SminusSq p.β₀ p.κ := by
  have hSp : (2 : ℝ) + (3 / 4) * p.β₀ ≤ SplusSq p.β₀ p.κ := by
    simp only [SplusSq]
    nlinarith [Real.sqrt_nonneg (Pplus p.β₀ p.κ ((3 : ℝ) / 4))]
  have hSm : (2 : ℝ) - (3 / 4) * p.β₀ ≤ SminusSq p.β₀ p.κ := by
    simp only [SminusSq]
    nlinarith [Real.sqrt_nonneg (Pminus p.β₀ p.κ ((3 : ℝ) / 4))]
  have hu : (3 / 4) * p.β₀ ≤ (3 : ℝ) / 4 := by
    nlinarith [p.beta0_le_one]
  nlinarith [hSp, hSm, hu, p.beta0_nonneg, SplusSq_nonneg p, SminusSq_nonneg p]

/-! ## The quadrature, by its closed form -/

/-- `Λ_log = log(16 S₊² S₋² / 9)`. -/
noncomputable def LambdaLog (p : RealNorm) : ℝ :=
  Real.log (16 * SplusSq p.β₀ p.κ * SminusSq p.β₀ p.κ / 9)

theorem LambdaLog_arg_ge_one (p : RealNorm) :
    (1 : ℝ) ≤ 16 * SplusSq p.β₀ p.κ * SminusSq p.β₀ p.κ / 9 := by
  have h := S_product_ge_five_halves p
  nlinarith [SplusSq_nonneg p, SminusSq_nonneg p]

/-- `0 ≤ Λ_log ≤ log(256/9)`, from Lemma S. -/
theorem LambdaLog_bracket (p : RealNorm) :
    0 ≤ LambdaLog p ∧ LambdaLog p ≤ Real.log ((256 : ℝ) / 9) := by
  constructor
  · exact Real.log_nonneg (LambdaLog_arg_ge_one p)
  · refine Real.log_le_log (by linarith [LambdaLog_arg_ge_one p]) ?_
    have h16 := S_product_le_sixteen p
    have hSp := SplusSq_nonneg p
    have hSm := SminusSq_nonneg p
    -- `16 * prod / 9 ≤ 16 * 16 / 9 = 256 / 9`
    have : 16 * SplusSq p.β₀ p.κ * SminusSq p.β₀ p.κ / 9
        ≤ 16 * 16 / 9 := by
      have : 16 * SplusSq p.β₀ p.κ * SminusSq p.β₀ p.κ
          ≤ 16 * 16 := by nlinarith
      exact div_le_div_of_nonneg_right this (by norm_num)
    convert this using 1
    norm_num

/-- **Theorem U, unconditional.** `U_A + U_B(Λ_log) < 19/5`. -/
theorem UA_add_UB_lt_U (p : RealNorm) :
    LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p) < 19 / 5 := by
  obtain ⟨h0, hle⟩ := LambdaLog_bracket p
  exact LeanEhpD3.TheoremW.UA_add_UBof_lt_U h0 hle

/-- The closed form matches `Conjecture.LambdaClosedForm` after the
`u`-model of Lemma S; here the identity is the definition itself. -/
theorem LambdaLog_eq (p : RealNorm) :
    LambdaLog p = Real.log (16 * SplusSq p.β₀ p.κ * SminusSq p.β₀ p.κ / 9) :=
  rfl

/-! ## Antiderivative of `1/(z √P)` -/

noncomputable def Pquad (b κ z : ℝ) : ℝ := 1 + b * z - κ ^ 2 * z ^ 2

noncomputable def denF (b κ z : ℝ) : ℝ := 2 + b * z + 2 * √(Pquad b κ z)

noncomputable def Fanti (b κ z : ℝ) : ℝ := Real.log z - Real.log (denF b κ z)

theorem Pquad_hasDeriv (b κ z : ℝ) :
    HasDerivAt (fun t : ℝ => Pquad b κ t) (b - 2 * κ ^ 2 * z) z := by
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + b * t) b z := by
    simpa using ((hasDerivAt_id z).const_mul b).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => κ ^ 2 * t ^ 2) (2 * κ ^ 2 * z) z := by
    have := (hasDerivAt_pow 2 z).const_mul (κ ^ 2)
    convert this using 1; ring
  simpa [Pquad] using h1.sub h2

theorem denF_pos {b κ z : ℝ} (hP : 0 ≤ Pquad b κ z) : 0 < denF b κ z := by
  have h1 : 1 + b * z = Pquad b κ z + κ ^ 2 * z ^ 2 := by
    simp only [Pquad]; ring
  have : (0 : ℝ) < 2 + b * z := by
    have : 2 + b * z = 1 + (1 + b * z) := by ring
    rw [this, h1]; nlinarith [sq_nonneg κ, sq_nonneg z, hP]
  simp only [denF]; nlinarith [Real.sqrt_nonneg (Pquad b κ z)]

theorem Fanti_numer {b κ z : ℝ} (hP : 0 < Pquad b κ z) :
    √(Pquad b κ z) * denF b κ z
        - z * (b * √(Pquad b κ z) + (b - 2 * κ ^ 2 * z))
      = denF b κ z := by
  set P := Pquad b κ z
  set s := √P
  have hs2 : s ^ 2 = P := Real.sq_sqrt hP.le
  have hden : denF b κ z = 2 + b * z + 2 * s := rfl
  have hPeq : P = 1 + b * z - κ ^ 2 * z ^ 2 := rfl
  calc
    s * denF b κ z - z * (b * s + (b - 2 * κ ^ 2 * z))
        = s * (2 + b * z + 2 * s) - z * (b * s + (b - 2 * κ ^ 2 * z)) := by
          rw [hden]
    _ = 2 * s + b * z * s + 2 * s ^ 2 - z * b * s - z * b + 2 * κ ^ 2 * z ^ 2 := by
          ring
    _ = 2 * s + 2 * P - z * b + 2 * κ ^ 2 * z ^ 2 := by
          rw [hs2]; ring
    _ = 2 * s + 2 * (1 + b * z - κ ^ 2 * z ^ 2) - z * b + 2 * κ ^ 2 * z ^ 2 := by
          rw [hPeq]
    _ = 2 + b * z + 2 * s := by ring
    _ = denF b κ z := by rw [hden]

theorem Fanti_deriv_eq {b κ z : ℝ} (hz : 0 < z) (hP : 0 < Pquad b κ z) :
    (1 : ℝ) / z - (b + (b - 2 * κ ^ 2 * z) / √(Pquad b κ z)) / denF b κ z
      = 1 / (z * √(Pquad b κ z)) := by
  set P := Pquad b κ z
  set s := √P
  set Pp := b - 2 * κ ^ 2 * z
  set den := denF b κ z
  have hs : 0 < s := Real.sqrt_pos.mpr hP
  have hden : 0 < den := denF_pos hP.le
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hd0 : den ≠ 0 := ne_of_gt hden
  have hnum : s * den - z * (b * s + Pp) = den := by
    simpa [P, s, Pp, den] using Fanti_numer hP
  have hsplit : b + Pp / s = (b * s + Pp) / s := by field_simp [hs0]
  have hdiv : ((b * s + Pp) / s) / den = (b * s + Pp) / (s * den) :=
    div_div (b * s + Pp) s den
  have hclear :
      ((1 : ℝ) / z - (b * s + Pp) / (s * den)) * (z * s * den)
        = s * den - z * (b * s + Pp) := by
    have hA : ((1 : ℝ) / z) * (z * s * den) = s * den := by
      field_simp [hz0]; ring
    have hB : ((b * s + Pp) / (s * den)) * (z * s * den) = z * (b * s + Pp) := by
      field_simp [hs0, hd0]; ring
    rw [sub_mul, hA, hB]
  have hquot :
      (1 : ℝ) / z - (b + Pp / s) / den
        = (s * den - z * (b * s + Pp)) / (z * s * den) := by
    rw [hsplit, hdiv]
    have hne : z * s * den ≠ 0 := mul_ne_zero (mul_ne_zero hz0 hs0) hd0
    exact (eq_div_iff_mul_eq hne).2 hclear
  rw [hquot, hnum]
  field_simp [hz0, hs0, hd0]
  ring

theorem Pquad_eq_Pplus (b κ z : ℝ) : Pquad b κ z = Pplus b κ z := rfl

theorem Pquad_eq_Pminus (b κ z : ℝ) : Pquad (-b) κ z = Pminus b κ z := by
  simp only [Pquad, Pminus]; ring

theorem hasDerivAt_Fanti {b κ z : ℝ} (hz : 0 < z) (hP : 0 < Pquad b κ z) :
    HasDerivAt (Fanti b κ) (1 / (z * √(Pquad b κ z))) z := by
  have hs : 0 < √(Pquad b κ z) := Real.sqrt_pos.mpr hP
  have hden0 : 0 < denF b κ z := denF_pos hP.le
  have dP := Pquad_hasDeriv b κ z
  have dsqrt : HasDerivAt (fun t : ℝ => √(Pquad b κ t))
      ((b - 2 * κ ^ 2 * z) / (2 * √(Pquad b κ z))) z :=
    dP.sqrt (ne_of_gt hP)
  have d2 : HasDerivAt (fun t : ℝ => (2 : ℝ) * √(Pquad b κ t))
      ((b - 2 * κ ^ 2 * z) / √(Pquad b κ z)) z := by
    have := dsqrt.const_mul (2 : ℝ)
    convert this using 1
    field_simp [ne_of_gt hs]; ring
  have dbz : HasDerivAt (fun t : ℝ => (2 : ℝ) + b * t) b z := by
    simpa using ((hasDerivAt_id z).const_mul b).const_add (2 : ℝ)
  have dden : HasDerivAt (fun t : ℝ => (2 : ℝ) + b * t + 2 * √(Pquad b κ t))
      (b + (b - 2 * κ ^ 2 * z) / √(Pquad b κ z)) z :=
    dbz.add d2
  have dden' : HasDerivAt (denF b κ)
      (b + (b - 2 * κ ^ 2 * z) / √(Pquad b κ z)) z := by
    simpa [denF] using dden
  have dlogz : HasDerivAt Real.log (1 / z) z := by
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt hz)
  have dlogden : HasDerivAt (fun t => Real.log (denF b κ t))
      ((b + (b - 2 * κ ^ 2 * z) / √(Pquad b κ z)) / denF b κ z) z :=
    dden'.log (ne_of_gt hden0)
  have hsub : HasDerivAt (Fanti b κ)
      (1 / z - (b + (b - 2 * κ ^ 2 * z) / √(Pquad b κ z)) / denF b κ z) z := by
    simpa [Fanti] using dlogz.sub dlogden
  rwa [Fanti_deriv_eq hz hP] at hsub

/-! ## Endpoints, positivity, and the improper FTC -/

theorem Pplus_at_zPlus (p : RealNorm) (hε : 0 < p.ε) :
    Pplus p.β₀ p.κ (p.zPlus hε) = 0 := by
  rw [Pplus_factor]
  simp only [RealNorm.zPlus]
  have : (1 : ℝ) - p.ε * (1 / p.ε) = 0 := by field_simp [ne_of_gt hε]
  rw [this, mul_zero]

theorem Pminus_at_zMinus (p : RealNorm) :
    Pminus p.β₀ p.κ p.zMinus = 0 := by
  have hc := p.c_pos
  rw [Pminus_factor]
  simp only [RealNorm.zMinus]
  have : (1 : ℝ) - p.c * (1 / p.c) = 0 := by field_simp [ne_of_gt hc]
  rw [this, zero_mul]

theorem Pplus_pos_lt_zPlus (p : RealNorm) (hε : 0 < p.ε) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z < p.zPlus hε) :
    0 < Pplus p.β₀ p.κ z := by
  rw [Pplus_factor]
  have h1 : 0 < 1 + p.c * z := by nlinarith [p.c_pos, hz0]
  have h2 : 0 < 1 - p.ε * z := by
    have hmul : p.ε * z < p.ε * p.zPlus hε := mul_lt_mul_of_pos_left hz hε
    have : p.ε * p.zPlus hε = 1 := by
      simp only [RealNorm.zPlus]; field_simp [ne_of_gt hε]
    linarith
  exact mul_pos h1 h2

theorem Pminus_pos_lt_zMinus (p : RealNorm) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z < p.zMinus) :
    0 < Pminus p.β₀ p.κ z := by
  have hc := p.c_pos
  rw [Pminus_factor]
  have h1 : 0 < 1 + p.ε * z := by nlinarith [p.eps_nonneg, hz0]
  have h2 : 0 < 1 - p.c * z := by
    have hmul : p.c * z < p.c * p.zMinus := mul_lt_mul_of_pos_left hz hc
    have : p.c * p.zMinus = 1 := by
      simp only [RealNorm.zMinus]; field_simp [ne_of_gt hc]
    linarith
  exact mul_pos h2 h1

theorem Pplus_three_quarters_pos (p : RealNorm) :
    0 < Pplus p.β₀ p.κ ((3 : ℝ) / 4) := by
  have hκ : p.κ ^ 2 ≤ (1 : ℝ) / 4 := by
    have := sq_le_sq' (by linarith [p.hκ] : -(1 / 2) ≤ p.κ) p.hκ12
    nlinarith
  simp only [Pplus]
  nlinarith [p.beta0_nonneg, hκ]

theorem Pminus_three_quarters_pos (p : RealNorm) :
    0 < Pminus p.β₀ p.κ ((3 : ℝ) / 4) := by
  have hκ : p.κ ^ 2 ≤ (1 : ℝ) / 4 := by
    have := sq_le_sq' (by linarith [p.hκ] : -(1 / 2) ≤ p.κ) p.hκ12
    nlinarith
  simp only [Pminus]
  nlinarith [p.beta0_nonneg, p.beta0_le_one, hκ]

theorem SplusSq_pos (p : RealNorm) : 0 < SplusSq p.β₀ p.κ := by
  simp only [SplusSq]
  nlinarith [p.beta0_nonneg, Real.sqrt_nonneg (Pplus p.β₀ p.κ ((3 : ℝ) / 4))]

theorem SminusSq_pos (p : RealNorm) : 0 < SminusSq p.β₀ p.κ := by
  simp only [SminusSq]
  nlinarith [p.beta0_le_one, Real.sqrt_nonneg (Pminus p.β₀ p.κ ((3 : ℝ) / 4))]

theorem denF_three_quarters_plus (p : RealNorm) :
    denF p.β₀ p.κ ((3 : ℝ) / 4) = SplusSq p.β₀ p.κ := by
  simp only [denF, SplusSq, Pquad_eq_Pplus]; ring

theorem denF_three_quarters_minus (p : RealNorm) :
    denF (-p.β₀) p.κ ((3 : ℝ) / 4) = SminusSq p.β₀ p.κ := by
  simp only [denF, SminusSq, Pquad_eq_Pminus]; ring

theorem two_add_beta_zPlus (p : RealNorm) (hε : 0 < p.ε) :
    2 + p.β₀ * p.zPlus hε = p.zPlus hε := by
  simp only [RealNorm.zPlus]
  have hne : p.ε ≠ 0 := ne_of_gt hε
  field_simp [hne]
  have := p.two_eps_add_beta0
  linarith

theorem two_sub_beta_zMinus (p : RealNorm) :
    2 + (-p.β₀) * p.zMinus = p.zMinus := by
  have hc := p.c_pos
  simp only [RealNorm.zMinus]
  have hne : p.c ≠ 0 := ne_of_gt hc
  field_simp [hne]
  have := p.two_c_sub_beta0
  linarith

theorem zPlus_pos (p : RealNorm) (hε : 0 < p.ε) : 0 < p.zPlus hε := by
  simp only [RealNorm.zPlus]; positivity

theorem zMinus_pos (p : RealNorm) : 0 < p.zMinus := by
  simp only [RealNorm.zMinus]; exact div_pos one_pos p.c_pos

/-! ### Factorized integrand (avoids `IntervalIntegrable.congr`) -/

noncomputable def invZsqrtP (b κ z : ℝ) : ℝ := 1 / (z * √(Pquad b κ z))

noncomputable def prePlus (p : RealNorm) (z : ℝ) : ℝ :=
  1 / (z * √(1 + p.c * z) * √p.ε)

noncomputable def intgPlus (p : RealNorm) (hε : 0 < p.ε) (z : ℝ) : ℝ :=
  prePlus p z * (p.zPlus hε - z) ^ (-((1 : ℝ) / 2))

noncomputable def preMinus (p : RealNorm) (z : ℝ) : ℝ :=
  1 / (z * √(1 + p.ε * z) * √p.c)

noncomputable def intgMinus (p : RealNorm) (z : ℝ) : ℝ :=
  preMinus p z * (p.zMinus - z) ^ (-((1 : ℝ) / 2))

theorem rpow_neg_half_of_pos {t : ℝ} (ht : 0 < t) :
    t ^ (-((1 : ℝ) / 2)) = 1 / √t := by
  rw [show (-((1 : ℝ) / 2)) = -((1 : ℝ) / 2) by ring, Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow, one_div]

theorem intgPlus_eq (p : RealNorm) (hε : 0 < p.ε) {z : ℝ}
    (hz0 : 0 < z) (hz : z < p.zPlus hε) :
    intgPlus p hε z = invZsqrtP p.β₀ p.κ z := by
  have hcz : 0 < 1 + p.c * z := by nlinarith [p.c_pos, hz0.le]
  have hgap : 0 < p.zPlus hε - z := sub_pos.mpr hz
  have h1εz : 1 - p.ε * z = p.ε * (p.zPlus hε - z) := by
    simp only [RealNorm.zPlus]
    field_simp [ne_of_gt hε]
  have hP : Pquad p.β₀ p.κ z = (1 + p.c * z) * (1 - p.ε * z) := by
    rw [Pquad_eq_Pplus, Pplus_factor]
  have hPpos : 0 < Pquad p.β₀ p.κ z := by
    rw [Pquad_eq_Pplus]; exact Pplus_pos_lt_zPlus p hε hz0.le hz
  have hsqrt :
      √(Pquad p.β₀ p.κ z) =
        √(1 + p.c * z) * √p.ε * √(p.zPlus hε - z) := by
    have hεz : 0 ≤ 1 - p.ε * z := by
      have : p.ε * z < 1 := by
        have : p.ε * z < p.ε * p.zPlus hε := mul_lt_mul_of_pos_left hz hε
        have : p.ε * p.zPlus hε = 1 := by
          simp only [RealNorm.zPlus]; field_simp [ne_of_gt hε]
        linarith
      linarith
    rw [hP, Real.sqrt_mul hcz.le, h1εz, Real.sqrt_mul hε.le]
    ring
  simp only [intgPlus, prePlus, invZsqrtP, rpow_neg_half_of_pos hgap]
  rw [hsqrt]
  field_simp [ne_of_gt hz0, ne_of_gt (Real.sqrt_pos.mpr hcz), ne_of_gt (Real.sqrt_pos.mpr hε),
    ne_of_gt (Real.sqrt_pos.mpr hgap), ne_of_gt (Real.sqrt_pos.mpr hPpos)]
  ring

theorem intgMinus_eq (p : RealNorm) {z : ℝ}
    (hz0 : 0 < z) (hz : z < p.zMinus) :
    intgMinus p z = invZsqrtP (-p.β₀) p.κ z := by
  have hc := p.c_pos
  have hεz : 0 < 1 + p.ε * z := by nlinarith [p.eps_nonneg, hz0.le]
  have hgap : 0 < p.zMinus - z := sub_pos.mpr hz
  have hcz_lt : p.c * z < 1 := by
    have : p.c * z < p.c * p.zMinus := mul_lt_mul_of_pos_left hz hc
    have : p.c * p.zMinus = 1 := by
      simp only [RealNorm.zMinus]; field_simp [ne_of_gt hc]
    linarith
  have hcz0 : 0 < 1 - p.c * z := by linarith
  have h1cz : 1 - p.c * z = p.c * (p.zMinus - z) := by
    simp only [RealNorm.zMinus]; field_simp [ne_of_gt hc]
  have hP : Pquad (-p.β₀) p.κ z = (1 - p.c * z) * (1 + p.ε * z) := by
    rw [Pquad_eq_Pminus, Pminus_factor]
  have hPpos : 0 < Pquad (-p.β₀) p.κ z := by
    rw [Pquad_eq_Pminus]; exact Pminus_pos_lt_zMinus p hz0.le hz
  have hsqrt :
      √(Pquad (-p.β₀) p.κ z) = √(1 - p.c * z) * √(1 + p.ε * z) := by
    rw [hP, Real.sqrt_mul hcz0.le]
  have hsqrt2 : √(1 - p.c * z) = √p.c * √(p.zMinus - z) := by
    rw [h1cz, Real.sqrt_mul hc.le]
  simp only [intgMinus, preMinus, invZsqrtP, rpow_neg_half_of_pos hgap]
  rw [hsqrt, hsqrt2]
  field_simp [ne_of_gt hz0, ne_of_gt (Real.sqrt_pos.mpr hεz), ne_of_gt (Real.sqrt_pos.mpr hc),
    ne_of_gt (Real.sqrt_pos.mpr hgap), ne_of_gt (Real.sqrt_pos.mpr hPpos),
    ne_of_gt (Real.sqrt_pos.mpr hcz0)]
  ring

/-! ### Integrability of the factorized integrand -/

theorem continuousOn_prePlus (p : RealNorm) (hε : 0 < p.ε) :
    ContinuousOn (prePlus p) (uIcc ((3 : ℝ) / 4) (p.zPlus hε)) := by
  have hle : (3 : ℝ) / 4 ≤ p.zPlus hε := le_of_lt p.zPlus_gt_three_quarters
  rw [uIcc_of_le hle]
  have hinner : ContinuousOn (fun z : ℝ => (1 : ℝ) + p.c * z)
      (Icc ((3 : ℝ) / 4) (p.zPlus hε)) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hs : ContinuousOn (fun z : ℝ => √(1 + p.c * z))
      (Icc ((3 : ℝ) / 4) (p.zPlus hε)) :=
    Real.continuous_sqrt.comp_continuousOn hinner
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (continuousOn_id.mul hs).mul continuousOn_const
  · intro z hz
    have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hz.1
    have hcz : 0 < 1 + p.c * z := by nlinarith [p.c_pos, hz0.le]
    exact ne_of_gt (mul_pos (mul_pos hz0 (Real.sqrt_pos.mpr hcz)) (Real.sqrt_pos.mpr hε))

theorem continuousOn_preMinus (p : RealNorm) :
    ContinuousOn (preMinus p) (uIcc ((3 : ℝ) / 4) p.zMinus) := by
  have hle : (3 : ℝ) / 4 ≤ p.zMinus := le_of_lt p.zMinus_gt_three_quarters
  rw [uIcc_of_le hle]
  have hinner : ContinuousOn (fun z : ℝ => (1 : ℝ) + p.ε * z)
      (Icc ((3 : ℝ) / 4) p.zMinus) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hs : ContinuousOn (fun z : ℝ => √(1 + p.ε * z))
      (Icc ((3 : ℝ) / 4) p.zMinus) :=
    Real.continuous_sqrt.comp_continuousOn hinner
  refine ContinuousOn.div continuousOn_const ?_ ?_
  · exact (continuousOn_id.mul hs).mul continuousOn_const
  · intro z hz
    have hz0 : (0 : ℝ) < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hz.1
    have hεz : 0 < 1 + p.ε * z := by nlinarith [p.eps_nonneg, hz0.le]
    exact ne_of_gt (mul_pos (mul_pos hz0 (Real.sqrt_pos.mpr hεz)) (Real.sqrt_pos.mpr p.c_pos))

theorem intervalIntegrable_intgPlus (p : RealNorm) (hε : 0 < p.ε) :
    IntervalIntegrable (intgPlus p hε) volume ((3 : ℝ) / 4) (p.zPlus hε) := by
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
      volume 0 (p.zPlus hε - 3 / 4) :=
    intervalIntegrable_rpow' (by norm_num)
  have hcomp := hpow.comp_sub_left (p.zPlus hε)
  have hcomp' : IntervalIntegrable
      (fun z => (p.zPlus hε - z) ^ (-((1 : ℝ) / 2)))
      volume ((3 : ℝ) / 4) (p.zPlus hε) := by
    have e1 : p.zPlus hε - (0 : ℝ) = p.zPlus hε := sub_zero _
    have e2 : p.zPlus hε - (p.zPlus hε - 3 / 4) = (3 : ℝ) / 4 := by ring
    simpa [e1, e2] using hcomp.symm
  have hfun : intgPlus p hε =
      fun z => (p.zPlus hε - z) ^ (-((1 : ℝ) / 2)) * prePlus p z := by
    ext z; simp only [intgPlus]; ring
  rw [hfun]
  exact hcomp'.mul_continuousOn (continuousOn_prePlus p hε)

theorem intervalIntegrable_intgMinus (p : RealNorm) :
    IntervalIntegrable (intgMinus p) volume ((3 : ℝ) / 4) p.zMinus := by
  have hpow : IntervalIntegrable (fun t : ℝ => t ^ (-((1 : ℝ) / 2)))
      volume 0 (p.zMinus - 3 / 4) :=
    intervalIntegrable_rpow' (by norm_num)
  have hcomp := hpow.comp_sub_left p.zMinus
  have hcomp' : IntervalIntegrable
      (fun z => (p.zMinus - z) ^ (-((1 : ℝ) / 2)))
      volume ((3 : ℝ) / 4) p.zMinus := by
    have e1 : p.zMinus - (0 : ℝ) = p.zMinus := sub_zero _
    have e2 : p.zMinus - (p.zMinus - 3 / 4) = (3 : ℝ) / 4 := by ring
    simpa [e1, e2] using hcomp.symm
  have hfun : intgMinus p =
      fun z => (p.zMinus - z) ^ (-((1 : ℝ) / 2)) * preMinus p z := by
    ext z; simp only [intgMinus]; ring
  rw [hfun]
  exact hcomp'.mul_continuousOn (continuousOn_preMinus p)

/-! ### Limits of the antiderivative -/

theorem tendsto_Fanti_left_plus (p : RealNorm) :
    Tendsto (Fanti p.β₀ p.κ) (𝓝[>] ((3 : ℝ) / 4))
      (𝓝 (Fanti p.β₀ p.κ ((3 : ℝ) / 4))) := by
  have hP : 0 < Pquad p.β₀ p.κ ((3 : ℝ) / 4) := by
    rw [Pquad_eq_Pplus]; exact Pplus_three_quarters_pos p
  exact (hasDerivAt_Fanti (by norm_num) hP).continuousAt.tendsto.mono_left
    inf_le_left

theorem tendsto_Fanti_left_minus (p : RealNorm) :
    Tendsto (Fanti (-p.β₀) p.κ) (𝓝[>] ((3 : ℝ) / 4))
      (𝓝 (Fanti (-p.β₀) p.κ ((3 : ℝ) / 4))) := by
  have hP : 0 < Pquad (-p.β₀) p.κ ((3 : ℝ) / 4) := by
    rw [Pquad_eq_Pminus]; exact Pminus_three_quarters_pos p
  exact (hasDerivAt_Fanti (by norm_num) hP).continuousAt.tendsto.mono_left
    inf_le_left

theorem tendsto_Pquad_zPlus (p : RealNorm) (hε : 0 < p.ε) :
    Tendsto (fun z => Pquad p.β₀ p.κ z) (𝓝[<] p.zPlus hε) (𝓝 0) := by
  have h0 : Pquad p.β₀ p.κ (p.zPlus hε) = 0 := by
    rw [Pquad_eq_Pplus, Pplus_at_zPlus]
  have hcont : Continuous (fun z => Pquad p.β₀ p.κ z) := by
    unfold Pquad; fun_prop
  have := hcont.tendsto (p.zPlus hε)
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_Pquad_zMinus (p : RealNorm) :
    Tendsto (fun z => Pquad (-p.β₀) p.κ z) (𝓝[<] p.zMinus) (𝓝 0) := by
  have h0 : Pquad (-p.β₀) p.κ p.zMinus = 0 := by
    rw [Pquad_eq_Pminus, Pminus_at_zMinus]
  have hcont : Continuous (fun z => Pquad (-p.β₀) p.κ z) := by
    unfold Pquad; fun_prop
  have := hcont.tendsto p.zMinus
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem tendsto_denF_zPlus (p : RealNorm) (hε : 0 < p.ε) :
    Tendsto (denF p.β₀ p.κ) (𝓝[<] p.zPlus hε) (𝓝 (p.zPlus hε)) := by
  have hlin : Tendsto (fun z : ℝ => (2 : ℝ) + p.β₀ * z) (𝓝[<] p.zPlus hε)
      (𝓝 (2 + p.β₀ * p.zPlus hε)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hsq : Tendsto (fun z => √(Pquad p.β₀ p.κ z)) (𝓝[<] p.zPlus hε) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (tendsto_Pquad_zPlus p hε)
    simpa [Real.sqrt_zero] using this
  have hadd := hlin.add (hsq.const_mul (2 : ℝ))
  have hval : 2 + p.β₀ * p.zPlus hε + 2 * 0 = p.zPlus hε := by
    rw [mul_zero, add_zero, two_add_beta_zPlus p hε]
  have hfun : denF p.β₀ p.κ =
      fun z => (2 : ℝ) + p.β₀ * z + 2 * √(Pquad p.β₀ p.κ z) := rfl
  rw [hfun]
  convert hadd using 1
  · rw [hval]

theorem tendsto_denF_zMinus (p : RealNorm) :
    Tendsto (denF (-p.β₀) p.κ) (𝓝[<] p.zMinus) (𝓝 p.zMinus) := by
  have hlin : Tendsto (fun z : ℝ => (2 : ℝ) + (-p.β₀) * z) (𝓝[<] p.zMinus)
      (𝓝 (2 + (-p.β₀) * p.zMinus)) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hsq : Tendsto (fun z => √(Pquad (-p.β₀) p.κ z)) (𝓝[<] p.zMinus) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (tendsto_Pquad_zMinus p)
    simpa [Real.sqrt_zero] using this
  have hadd := hlin.add (hsq.const_mul (2 : ℝ))
  have hval : 2 + (-p.β₀) * p.zMinus + 2 * 0 = p.zMinus := by
    rw [mul_zero, add_zero, two_sub_beta_zMinus p]
  have hfun : denF (-p.β₀) p.κ =
      fun z => (2 : ℝ) + (-p.β₀) * z + 2 * √(Pquad (-p.β₀) p.κ z) := rfl
  rw [hfun]
  convert hadd using 1
  · rw [hval]

theorem tendsto_Fanti_zPlus (p : RealNorm) (hε : 0 < p.ε) :
    Tendsto (Fanti p.β₀ p.κ) (𝓝[<] p.zPlus hε) (𝓝 0) := by
  have hzp := zPlus_pos p hε
  have hlogz : Tendsto Real.log (𝓝[<] p.zPlus hε) (𝓝 (Real.log (p.zPlus hε))) :=
    (Real.continuousAt_log (ne_of_gt hzp)).tendsto.mono_left nhdsWithin_le_nhds
  have hden := tendsto_denF_zPlus p hε
  have hlogden : Tendsto (fun z => Real.log (denF p.β₀ p.κ z)) (𝓝[<] p.zPlus hε)
      (𝓝 (Real.log (p.zPlus hε))) :=
    (Real.continuousAt_log (ne_of_gt hzp)).tendsto.comp hden
  have hsub := hlogz.sub hlogden
  have hfun : Fanti p.β₀ p.κ = fun z => Real.log z - Real.log (denF p.β₀ p.κ z) := rfl
  have h0 : Real.log (p.zPlus hε) - Real.log (p.zPlus hε) = 0 := sub_self _
  rw [hfun, ← h0]
  exact hsub

theorem tendsto_Fanti_zMinus (p : RealNorm) :
    Tendsto (Fanti (-p.β₀) p.κ) (𝓝[<] p.zMinus) (𝓝 0) := by
  have hzp := zMinus_pos p
  have hlogz : Tendsto Real.log (𝓝[<] p.zMinus) (𝓝 (Real.log p.zMinus)) :=
    (Real.continuousAt_log (ne_of_gt hzp)).tendsto.mono_left nhdsWithin_le_nhds
  have hden := tendsto_denF_zMinus p
  have hlogden : Tendsto (fun z => Real.log (denF (-p.β₀) p.κ z)) (𝓝[<] p.zMinus)
      (𝓝 (Real.log p.zMinus)) :=
    (Real.continuousAt_log (ne_of_gt hzp)).tendsto.comp hden
  have hsub := hlogz.sub hlogden
  have hfun : Fanti (-p.β₀) p.κ = fun z => Real.log z - Real.log (denF (-p.β₀) p.κ z) := rfl
  have h0 : Real.log p.zMinus - Real.log p.zMinus = 0 := sub_self _
  rw [hfun, ← h0]
  exact hsub

theorem Fanti_endpoint_plus (p : RealNorm) :
    (0 : ℝ) - Fanti p.β₀ p.κ ((3 : ℝ) / 4) =
      Real.log (4 * SplusSq p.β₀ p.κ / 3) := by
  have hS := SplusSq_pos p
  rw [Fanti, denF_three_quarters_plus]
  have : (0 : ℝ) - (Real.log ((3 : ℝ) / 4) - Real.log (SplusSq p.β₀ p.κ)) =
      Real.log (SplusSq p.β₀ p.κ) - Real.log ((3 : ℝ) / 4) := by ring
  rw [this, ← Real.log_div (ne_of_gt hS) (by norm_num)]
  congr 1
  field_simp [ne_of_gt hS]
  ring

theorem Fanti_endpoint_minus (p : RealNorm) :
    (0 : ℝ) - Fanti (-p.β₀) p.κ ((3 : ℝ) / 4) =
      Real.log (4 * SminusSq p.β₀ p.κ / 3) := by
  have hS := SminusSq_pos p
  rw [Fanti, denF_three_quarters_minus]
  have : (0 : ℝ) - (Real.log ((3 : ℝ) / 4) - Real.log (SminusSq p.β₀ p.κ)) =
      Real.log (SminusSq p.β₀ p.κ) - Real.log ((3 : ℝ) / 4) := by ring
  rw [this, ← Real.log_div (ne_of_gt hS) (by norm_num)]
  congr 1
  field_simp [ne_of_gt hS]
  ring

/-- `∫_{3/4}^{z₊} dz/(z √P₊) = log(4 S₊² / 3)`. -/
theorem plus_quadrature (p : RealNorm) (hε : 0 < p.ε) :
    (∫ z in ((3 : ℝ) / 4)..(p.zPlus hε), intgPlus p hε z) =
      Real.log (4 * SplusSq p.β₀ p.κ / 3) := by
  have hab : (3 : ℝ) / 4 < p.zPlus hε := p.zPlus_gt_three_quarters
  have hderiv : ∀ z ∈ Ioo ((3 : ℝ) / 4) (p.zPlus hε),
      HasDerivAt (Fanti p.β₀ p.κ) (intgPlus p hε z) z := by
    intro z hz
    have hz0 : 0 < z := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hz.1
    have hP : 0 < Pquad p.β₀ p.κ z := by
      rw [Pquad_eq_Pplus]; exact Pplus_pos_lt_zPlus p hε hz0.le hz.2
    have hF := hasDerivAt_Fanti hz0 hP
    convert hF using 1
    exact (intgPlus_eq p hε hz0 hz.2).trans (by simp [invZsqrtP])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (intervalIntegrable_intgPlus p hε) (tendsto_Fanti_left_plus p) (tendsto_Fanti_zPlus p hε)
  rw [hFTC, Fanti_endpoint_plus]

/-- `∫_{3/4}^{z₋} dz/(z √P₋) = log(4 S₋² / 3)`. -/
theorem minus_quadrature (p : RealNorm) :
    (∫ z in ((3 : ℝ) / 4)..p.zMinus, intgMinus p z) =
      Real.log (4 * SminusSq p.β₀ p.κ / 3) := by
  have hab : (3 : ℝ) / 4 < p.zMinus := p.zMinus_gt_three_quarters
  have hderiv : ∀ z ∈ Ioo ((3 : ℝ) / 4) p.zMinus,
      HasDerivAt (Fanti (-p.β₀) p.κ) (intgMinus p z) z := by
    intro z hz
    have hz0 : 0 < z := lt_trans (by norm_num : (0 : ℝ) < 3 / 4) hz.1
    have hP : 0 < Pquad (-p.β₀) p.κ z := by
      rw [Pquad_eq_Pminus]; exact Pminus_pos_lt_zMinus p hz0.le hz.2
    have hF := hasDerivAt_Fanti hz0 hP
    convert hF using 1
    exact (intgMinus_eq p hz0 hz.2).trans (by simp [invZsqrtP])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (intervalIntegrable_intgMinus p) (tendsto_Fanti_left_minus p) (tendsto_Fanti_zMinus p)
  rw [hFTC, Fanti_endpoint_minus]

theorem LambdaLog_eq_sum (p : RealNorm) :
    LambdaLog p =
      Real.log (4 * SplusSq p.β₀ p.κ / 3) +
        Real.log (4 * SminusSq p.β₀ p.κ / 3) := by
  have hSp := SplusSq_pos p
  have hSm := SminusSq_pos p
  simp only [LambdaLog]
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp [ne_of_gt hSp, ne_of_gt hSm]
  ring

/-- **Closed form of the logarithmic quadrature** (Part VI Theorem Λ). -/
theorem Lambda_closed (p : RealNorm) (hε : 0 < p.ε) :
    LambdaLog p =
      (∫ z in ((3 : ℝ) / 4)..(p.zPlus hε), intgPlus p hε z) +
        ∫ z in ((3 : ℝ) / 4)..p.zMinus, intgMinus p z := by
  rw [LambdaLog_eq_sum, plus_quadrature p hε, minus_quadrature p]

end LeanEhpD3.LambdaQuad
