import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import LeanEhpD3.TheoremZ
import LeanEhpD3.Constants

/-!
# Theorem Λ — algebraic bounds (`proof_d3_en.md` Part VI §3)

Lemma S product bound and rational majorants for Corollary Λ₂ / Theorem U.
-/

namespace LeanEhpD3.TheoremLambda

open Real LeanEhpD3.TheoremZ LeanEhpD3.Constants

/-- `S₊² := 2 + (3/4)β₀ + 2 √P₊(3/4)`. -/
noncomputable def SplusSq (β₀ κ : ℝ) : ℝ :=
  2 + (3 / 4) * β₀ + 2 * √(Pplus β₀ κ ((3 : ℝ) / 4))

/-- `S₋² := 2 - (3/4)β₀ + 2 √P₋(3/4)`. -/
noncomputable def SminusSq (β₀ κ : ℝ) : ℝ :=
  2 - (3 / 4) * β₀ + 2 * √(Pminus β₀ κ ((3 : ℝ) / 4))

/-- `√(1+u) + √(1-u) ≤ 2` for `u ∈ [0,1]`. -/
theorem sqrt_sum_le_two {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    √(1 + u) + √(1 - u) ≤ 2 := by
  have h1 : 0 ≤ 1 + u := by linarith
  have h2 : 0 ≤ 1 - u := by linarith
  have hsq : (√(1 + u) + √(1 - u)) ^ 2 =
      2 + 2 * √(1 + u) * √(1 - u) := by
    ring_nf
    rw [sq_sqrt h1, sq_sqrt h2]
    ring
  have hprod_sq : (√(1 + u) * √(1 - u)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [mul_pow, sq_sqrt h1, sq_sqrt h2]
    nlinarith [sq_nonneg u, hu1]
  have hroot : √(1 + u) * √(1 - u) ≤ 1 :=
    (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by norm_num)).1 hprod_sq
  have : (√(1 + u) + √(1 - u)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [hsq]; nlinarith [hroot]
  exact (sq_le_sq₀ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by norm_num)).1 this

/-- Lemma S core: `(1+√(1+u))(1+√(1-u)) ≤ 4` for `u ∈ [0, 3/4]`. -/
theorem lemma_S_product {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (3 : ℝ) / 4) :
    (1 + √(1 + u)) * (1 + √(1 - u)) ≤ 4 := by
  have hu1' : u ≤ 1 := le_trans hu1 (by norm_num)
  have hsum := sqrt_sum_le_two hu0 hu1'
  have h1 : 0 ≤ 1 + u := by linarith
  have h2 : 0 ≤ 1 - u := by linarith
  have hprod_sq : (√(1 + u) * √(1 - u)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    rw [mul_pow, sq_sqrt h1, sq_sqrt h2]
    nlinarith [sq_nonneg u, hu1']
  have hprod : √(1 + u) * √(1 - u) ≤ 1 :=
    (sq_le_sq₀ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (by norm_num)).1 hprod_sq
  have hexp :
      (1 + √(1 + u)) * (1 + √(1 - u)) =
        1 + √(1 + u) + √(1 - u) + √(1 + u) * √(1 - u) := by ring
  rw [hexp]
  nlinarith [hsum, hprod]

/-- Squared form used for `S₊² S₋² ≤ 16`. -/
theorem S_product_le_sixteen {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (3 : ℝ) / 4) :
    ((1 + √(1 + u)) * (1 + √(1 - u))) ^ 2 ≤ 16 := by
  have h := lemma_S_product hu0 hu1
  nlinarith [h, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + √(1 + u))
    (by positivity : (0 : ℝ) ≤ 1 + √(1 - u))]

/-- Companion lower bound: `(1+√(1+u))(1+√(1-u)) ≥ 3` on `[0, 3/4]`,
since `√(1+u) ≥ 1` and `√(1-u) ≥ 1/2`. -/
theorem S_product_ge_nine {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (3 : ℝ) / 4) :
    (9 : ℝ) ≤ ((1 + √(1 + u)) * (1 + √(1 - u))) ^ 2 := by
  have hp : (1 : ℝ) ≤ √(1 + u) := by
    have h : √1 ≤ √(1 + u) := Real.sqrt_le_sqrt (by linarith)
    simpa using h
  have hm : (1 : ℝ) / 2 ≤ √(1 - u) := by
    have h : √((1 : ℝ) / 4) ≤ √(1 - u) := Real.sqrt_le_sqrt (by linarith)
    have e : √((1 : ℝ) / 4) = 1 / 2 := by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rwa [e] at h
  have hA : (2 : ℝ) ≤ 1 + √(1 + u) := by linarith
  have hB : (3 : ℝ) / 2 ≤ 1 + √(1 - u) := by linarith
  have hprod : (3 : ℝ) ≤ (1 + √(1 + u)) * (1 + √(1 - u)) := by nlinarith [hA, hB]
  nlinarith [hprod]

/-! ## Bracket for the logarithmic quadrature `Λ_log`

Part VI §3 evaluates the zone-`Ω ≥ 3` quadrature in closed form as
`Λ_log = log(16 S₊²S₋²/9)`.  *That identity* (an improper integral) is the single
analytic input still missing; **granted it**, the two numeric hypotheses used by
`TheoremW.UBof_le` are consequences of Lemma S, proved here. -/

/-- **Λ bracket from Lemma S.** If the logarithmic quadrature has the closed form
`Λ = log(16 S₊²S₋²/9)` with `S₊²S₋² = ((1+√(1+u))(1+√(1-u)))²`, `u ∈ [0,3/4]`,
then `0 ≤ Λ ≤ log(256/9)` — exactly the hypotheses of Theorem U's zone-B bound. -/
theorem Lambda_bracket_of_closed_form {u Λ : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (3 : ℝ) / 4)
    (hΛ : Λ = Real.log (16 * ((1 + √(1 + u)) * (1 + √(1 - u))) ^ 2 / 9)) :
    0 ≤ Λ ∧ Λ ≤ Real.log ((256 : ℝ) / 9) := by
  have hlo := S_product_ge_nine hu0 hu1
  have hhi := S_product_le_sixteen hu0 hu1
  constructor
  · rw [hΛ]
    exact Real.log_nonneg (by linarith)
  · rw [hΛ]
    exact Real.log_le_log (by linarith) (by linarith)

/-- `ln(256/9)` identity. -/
theorem Lambda_log_eq :
    Real.log ((256 : ℝ) / 9) = Real.log 256 - Real.log 9 :=
  log_div (by norm_num) (by norm_num)

/-- Using `3^{-1/3} < 3/4`: `(3 + 7·3^{-1/3})/16 < 33/64`. -/
theorem Lambda2_coeff_bound :
    (3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) / 16 < (33 : ℝ) / 64 := by
  have h := three_neg_third_lt_three_quarters
  have hlt : 3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3)) < 3 + 7 * ((3 : ℝ) / 4) := by
    nlinarith [h]
  have heq : 3 + 7 * ((3 : ℝ) / 4) = (33 : ℝ) / 4 := by norm_num
  have : (3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) / 16 < ((33 : ℝ) / 4) / 16 := by
    exact div_lt_div_of_pos_right (by rwa [heq] at hlt) (by norm_num)
  have : ((33 : ℝ) / 4) / 16 = (33 : ℝ) / 64 := by norm_num
  linarith

/-- Coarse UB skeleton: `33/64 · 4 = 33/16 < 2.1`. -/
theorem UB_coarse_eq : (33 : ℝ) / 64 * 4 = 33 / 16 := by
  norm_num

theorem UB_coarse_lt : (33 : ℝ) / 16 < 21 / 10 := by
  norm_num

/-- Paper numerical target for Theorem U. -/
theorem U_sum_lt_nineteen_fifths :
    (21536 : ℝ) / 10000 + 16434 / 10000 < 19 / 5 := by
  norm_num

/-- `UA < 2.1536`, `UB < 1.6434` as rationals. -/
def UA_rat : ℚ := 21536 / 10000
def UB_rat : ℚ := 16434 / 10000
def U_rat : ℚ := UA_rat + UB_rat

theorem U_rat_lt_nineteen_fifths : (U_rat : ℝ) < 19 / 5 := by
  simp only [U_rat, UA_rat, UB_rat]
  norm_num

/-- Endpoint identity used in Theorem Λ: `β₀ = 1 - 2ε ⇒ 2ε + β₀ = 1`. -/
theorem endpoint_plus {ε β₀ : ℝ} (h : β₀ = 1 - 2 * ε) :
    2 * ε + β₀ = 1 := by
  rw [h]; ring

theorem endpoint_minus {c β₀ : ℝ} (h : β₀ = 2 * c - 1) :
    2 * c - β₀ = 1 := by
  rw [h]; ring

end LeanEhpD3.TheoremLambda
