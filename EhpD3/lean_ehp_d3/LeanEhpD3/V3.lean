import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.IntegerBounds
import LeanEhpD3.CardanoBounds
import LeanEhpD3.Bounds

/-!
# Proposition V3 — polynomial majorant `Z` and integer certificate

From `proof_d3_en.md` Part VII §3:
* `v = 1 + (2/3)g`, `u = g² v`
* Lemma R ⇒ reduction of `Ξ` to `(3/8) Z(g) + (3/8) a_min^{-5/2}`
* `Z(g) = 2g + (2/3)g² − (43/36)g³ − (3/2)g⁴ − g⁵ − (2/9)g⁶`
* `Z ≤ 15/16` via `Z₅` + tangent certificate + `v3_int_lt`
* with `a_min ≥ 1`: `Ξ ≤ 93/128 < 3/4`
-/

namespace LeanEhpD3.V3

open Real LeanEhpD3.CardanoBounds LeanEhpD3.TheoremDBounds LeanEhpD3.IntegerBounds

noncomputable def v (g : ℝ) : ℝ := 1 + (2 / 3) * g

noncomputable def u (g : ℝ) : ℝ := g ^ 2 * v g

/-- Exact polynomial majorant after dropping the Lemma R denominator. -/
noncomputable def Z (g : ℝ) : ℝ :=
  2 * g + (2 / 3) * g ^ 2 - (43 / 36) * g ^ 3 - (3 / 2) * g ^ 4 - g ^ 5 - (2 / 9) * g ^ 6

/-- Truncation used for the concave bound (`Z ≤ Z₅`). -/
noncomputable def Z5 (g : ℝ) : ℝ :=
  2 * g + (2 / 3) * g ^ 2 - (43 / 36) * g ^ 3 - (3 / 2) * g ^ 4 - g ^ 5

/-- Formal derivative of `Z₅` (polynomial). -/
noncomputable def Z5' (g : ℝ) : ℝ :=
  2 + (4 / 3) * g - (43 / 12) * g ^ 2 - 6 * g ^ 3 - 5 * g ^ 4

/-- Second derivative of `Z₅`. -/
noncomputable def Z5'' (g : ℝ) : ℝ :=
  (4 / 3) - (43 / 6) * g - 18 * g ^ 2 - 20 * g ^ 3

/-- Third derivative (≤ 0 for `g ≥ 0`, so `Z₅''` is decreasing). -/
noncomputable def Z5''' (g : ℝ) : ℝ :=
  -(43 / 6) - 36 * g - 60 * g ^ 2

theorem Z_eq_Z5_sub {g : ℝ} : Z g = Z5 g - (2 / 9) * g ^ 6 := by
  unfold Z Z5
  ring

theorem Z_le_Z5 {g : ℝ} (_hg : 0 ≤ g) : Z g ≤ Z5 g := by
  rw [Z_eq_Z5_sub]
  have : 0 ≤ (2 / 9) * g ^ 6 := by positivity
  linarith

/-- Expansion identity: the dropped-denominator expression equals `Z`. -/
theorem Z_expansion (g : ℝ) :
    g * v g * (2 - (2 / 3) * g - (5 / 4) * g ^ 2 * (v g) ^ 2) + (1 / 2) * g ^ 3 * (v g) ^ 3
      = Z g := by
  simp only [v, Z]
  ring

/-- On `(0, 1/5]`, crude bound `Z₅ ≤ 2g + (2/3)g² ≤ 32/75 < 15/16`. -/
theorem Z5_bound_small {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 1 / 5) :
    Z5 g ≤ (32 : ℝ) / 75 := by
  have h1 : Z5 g ≤ 2 * g + (2 / 3) * g ^ 2 := by
    simp only [Z5]
    have hneg :
        0 ≤ (43 / 36) * g ^ 3 + (3 / 2) * g ^ 4 + g ^ 5 := by positivity
    linarith
  have h2 : 2 * g + (2 / 3) * g ^ 2 ≤ 2 * (1 / 5) + (2 / 3) * (1 / 5) ^ 2 := by
    have hg2 : g ^ 2 ≤ (1 / 5) ^ 2 := by
      have := mul_le_mul hg hg hg0 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      simpa [pow_two] using this
    nlinarith
  have h3 : 2 * (1 / 5 : ℝ) + (2 / 3) * (1 / 5) ^ 2 = 32 / 75 := by norm_num
  linarith [h1, h2, h3]

theorem thirtytwo_over_seventyfive_lt_fifteen_sixteenths :
    (32 : ℝ) / 75 < 15 / 16 := by norm_num

/-- Integer certificate of the tangent bound at `g₀ = 57/100` (Part VII §3.4(b)). -/
theorem Z5_tangent_int_lt :
    (9328657578 : ℝ) / (10 ^ 10) < (15 : ℝ) / 16 := by
  have hint : (9328657578 : Nat) < 9375000000 := v3_int_lt
  have : (9328657578 : ℝ) < 9375000000 := by exact_mod_cast hint
  have hden : (0 : ℝ) < 10 ^ 10 := by norm_num
  have : (9328657578 : ℝ) / (10 ^ 10) < 9375000000 / (10 ^ 10) :=
    (div_lt_div_iff_of_pos_right hden).mpr this
  have hrhs : (9375000000 : ℝ) / (10 ^ 10) = 15 / 16 := by norm_num
  rwa [hrhs] at this

/-- Exact values claimed in the paper (proved by `norm_num` on rationals). -/
theorem Z5_at_57_100 : Z5 (57 / 100) = (9168880293 : ℝ) / (10 ^ 10) := by
  simp only [Z5]
  norm_num

theorem Z5_deriv_at_57_100 :
    Z5' (57 / 100) = -((863661 : ℝ) / (2 * 10 ^ 7)) := by
  simp only [Z5']
  norm_num

/-- Paper identity: `Z₅''(1/5) = -49/50 < 0`. -/
theorem Z5''_at_one_fifth : Z5'' (1 / 5) = -((49 : ℝ) / 50) := by
  simp only [Z5'']
  norm_num

theorem Z5''_at_one_fifth_neg : Z5'' (1 / 5) < 0 := by
  rw [Z5''_at_one_fifth]
  norm_num

theorem Z5'''_nonpos {g : ℝ} (hg : 0 ≤ g) : Z5''' g ≤ 0 := by
  simp only [Z5''']
  nlinarith [sq_nonneg g, hg]

/-- `Z₅''` is antitone on `[0, ∞)`. -/
theorem Z5''_anti {g h : ℝ} (hg : 0 ≤ g) (gh : g ≤ h) : Z5'' h ≤ Z5'' g := by
  simp only [Z5'']
  have h1 : 0 ≤ h - g := by linarith
  have h2 : g ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hg gh 2
  have h3 : g ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ hg gh 3
  nlinarith

theorem Z5''_nonpos_of_ge_one_fifth {g : ℝ} (hg : (1 : ℝ) / 5 ≤ g) :
    Z5'' g ≤ 0 := by
  have hanti := Z5''_anti (by norm_num : (0 : ℝ) ≤ 1 / 5) hg
  linarith [Z5''_at_one_fifth, Z5''_at_one_fifth_neg]

/-! ## Taylor remainder of `Z₅` (algebraic, no calculus) -/

/-- Cleared numerator of the degree-5 Taylor remainder. -/
noncomputable def Z5remP (a g : ℝ) : ℝ :=
  144 * a ^ 3 + 108 * a ^ 2 * g + 162 * a ^ 2 + 72 * a * g ^ 2 + 108 * a * g
    + 86 * a + 36 * g ^ 3 + 54 * g ^ 2 + 43 * g - 24

/-- Exact identity: `Z₅(g) - Z₅(a) - Z₅'(a)(g-a) = -(g-a)² · P(a,g) / 36`. -/
theorem Z5_taylor_rem (a g : ℝ) :
    Z5 g - Z5 a - Z5' a * (g - a)
      = -((g - a) ^ 2 * Z5remP a g) / 36 := by
  simp only [Z5, Z5', Z5remP]
  ring

/-- On `[1/5, ∞)²`, the remainder numerator is positive. -/
theorem Z5remP_pos {a g : ℝ} (ha : (1 : ℝ) / 5 ≤ a) (hg : (1 : ℝ) / 5 ≤ g) :
    (0 : ℝ) < Z5remP a g := by
  have ha0 : (0 : ℝ) ≤ a := le_trans (by norm_num) ha
  have hg0 : (0 : ℝ) ≤ g := le_trans (by norm_num) hg
  have hdrop :
      162 * a ^ 2 + 86 * a + 54 * g ^ 2 + 43 * g - 24 ≤ Z5remP a g := by
    simp only [Z5remP]
    have : 0 ≤ 144 * a ^ 3 + 108 * a ^ 2 * g + 72 * a * g ^ 2 + 108 * a * g
        + 36 * g ^ 3 := by positivity
    linarith
  have hlow :
      (261 : ℝ) / 25 ≤ 162 * a ^ 2 + 86 * a + 54 * g ^ 2 + 43 * g - 24 := by
    have ha2 : ((1 : ℝ) / 5) ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ha 2
    have hg2 : ((1 : ℝ) / 5) ^ 2 ≤ g ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hg 2
    nlinarith
  have : (0 : ℝ) < 261 / 25 := by norm_num
  linarith

/-- Graph of `Z₅` lies below its tangents on `[1/5, ∞)`. -/
theorem Z5_le_tangent {a g : ℝ}
    (ha : (1 : ℝ) / 5 ≤ a) (hg : (1 : ℝ) / 5 ≤ g) :
    Z5 g ≤ Z5 a + Z5' a * (g - a) := by
  have hrem := Z5_taylor_rem a g
  have hP := Z5remP_pos ha hg
  have hsq : 0 ≤ (g - a) ^ 2 := sq_nonneg _
  have hnum : 0 ≤ (g - a) ^ 2 * Z5remP a g := mul_nonneg hsq (le_of_lt hP)
  have : -((g - a) ^ 2 * Z5remP a g) / 36 ≤ 0 := by
    have : 0 ≤ (g - a) ^ 2 * Z5remP a g / 36 := by positivity
    linarith
  linarith [hrem]

theorem Z5'_at_57_100_neg : Z5' (57 / 100) < 0 := by
  rw [Z5_deriv_at_57_100]
  norm_num

/-- Tangent value at the left endpoint `g = 1/5` equals the integer numerator. -/
theorem Z5_tangent_at_one_fifth :
    Z5 (57 / 100) + Z5' (57 / 100) * (1 / 5 - 57 / 100)
      = (9328657578 : ℝ) / (10 ^ 10) := by
  rw [Z5_at_57_100, Z5_deriv_at_57_100]
  norm_num

/-- Package: the paper's tangent upper bound is `< 15/16`. -/
theorem Z5_tangent_lt_fifteen_sixteenths :
    Z5 (57 / 100) + Z5' (57 / 100) * (1 / 5 - 57 / 100)
      < (15 : ℝ) / 16 := by
  rw [Z5_tangent_at_one_fifth]
  exact Z5_tangent_int_lt

/-- On `[1/5, ∞)`, `Z₅` is bounded by the certified tangent value at `1/5`. -/
theorem Z5_bound_large {g : ℝ} (hg1 : (1 : ℝ) / 5 ≤ g) :
    Z5 g ≤ (9328657578 : ℝ) / (10 ^ 10) := by
  have ha : (1 : ℝ) / 5 ≤ (57 : ℝ) / 100 := by norm_num
  have hmaj := Z5_le_tangent ha hg1
  -- T decreasing (`Z₅'(g₀)<0`): for `g ≥ 1/5`, `T(g) ≤ T(1/5)`
  have hT : Z5 (57 / 100) + Z5' (57 / 100) * (g - 57 / 100)
      ≤ Z5 (57 / 100) + Z5' (57 / 100) * (1 / 5 - 57 / 100) := by
    have hneg := Z5'_at_57_100_neg
    have hge : (1 : ℝ) / 5 - 57 / 100 ≤ g - 57 / 100 := by linarith
    nlinarith
  linarith [hmaj, hT, Z5_tangent_at_one_fifth]

/-- On the small interval, `Z ≤ 15/16`. -/
theorem Z_le_fifteen_sixteenths_small {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ 1 / 5) :
    Z g ≤ (15 : ℝ) / 16 := by
  have h1 := Z_le_Z5 hg0
  have h2 := Z5_bound_small hg0 hg
  have h3 := thirtytwo_over_seventyfive_lt_fifteen_sixteenths
  linarith

/-- On `(0, 3^{-1/3}]`, `Z ≤ 15/16`. -/
theorem Z_le_fifteen_sixteenths {g : ℝ} (hg0 : 0 ≤ g)
    (_hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    Z g ≤ (15 : ℝ) / 16 := by
  by_cases h : g ≤ 1 / 5
  · exact Z_le_fifteen_sixteenths_small hg0 h
  · have hg1 : (1 : ℝ) / 5 ≤ g := le_of_not_ge h
    have hZ5 := Z5_bound_large hg1
    have hZ := Z_le_Z5 hg0
    have hcert := Z5_tangent_int_lt
    linarith

/-- Final numerical closure used by Proposition V3 (assuming `a_min ≥ 1` and `Z ≤ 15/16`). -/
theorem Xi_bound_of_Z_and_amin
    {Ξ Zval amin : ℝ}
    (hZ : Zval ≤ (15 : ℝ) / 16)
    (hamin : (1 : ℝ) ≤ amin)
    (hΞ : Ξ ≤ (3 / 8) * Zval + (3 / 8) * amin ^ (-((5 : ℝ) / 2))) :
    Ξ ≤ (93 : ℝ) / 128 := by
  have hamin_pow : amin ^ (-((5 : ℝ) / 2)) ≤ 1 := by
    have hpos : 0 < amin := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hamin
    have hpow : (1 : ℝ) ^ ((5 : ℝ) / 2) ≤ amin ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hamin (by norm_num)
    have h1 : (1 : ℝ) ^ ((5 : ℝ) / 2) = 1 := by norm_num
    rw [h1] at hpow
    have ha : 0 < amin ^ ((5 : ℝ) / 2) := by positivity
    have hinv := (inv_anti₀ (by norm_num : (0 : ℝ) < 1) hpow)
    -- 1⁻¹ = 1, (amin^{5/2})⁻¹ = amin^{-5/2}
    have : (amin ^ ((5 : ℝ) / 2))⁻¹ = amin ^ (-((5 : ℝ) / 2)) := by
      rw [← Real.rpow_neg (le_of_lt hpos)]
    rwa [inv_one, this] at hinv
  have : Ξ ≤ (3 / 8) * ((15 : ℝ) / 16) + (3 / 8) * 1 := by
    have hz : (3 / 8) * Zval ≤ (3 / 8) * ((15 : ℝ) / 16) :=
      mul_le_mul_of_nonneg_left hZ (by norm_num)
    have ha : (3 / 8) * amin ^ (-((5 : ℝ) / 2)) ≤ (3 / 8) * 1 :=
      mul_le_mul_of_nonneg_left hamin_pow (by norm_num)
    linarith [hΞ]
  have hrhs : (3 / 8 : ℝ) * (15 / 16) + (3 / 8) * 1 = 93 / 128 := by norm_num
  rwa [hrhs] at this

theorem ninetythree_lt_three_quarters : (93 : ℝ) / 128 < 3 / 4 := by norm_num

/-- Conditional Proposition V3 closure (algebraic part after majorants). -/
theorem prop_V3_closure
    {Ξ Zval amin : ℝ}
    (hZ : Zval ≤ (15 : ℝ) / 16)
    (hamin : (1 : ℝ) ≤ amin)
    (hΞ : Ξ ≤ (3 / 8) * Zval + (3 / 8) * amin ^ (-((5 : ℝ) / 2))) :
    Ξ < (3 : ℝ) / 4 :=
  lt_of_le_of_lt (Xi_bound_of_Z_and_amin hZ hamin hΞ) ninetythree_lt_three_quarters

/-- `3^{-1/3} ≤ 1`. -/
theorem three_neg_third_le_one : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ 1 := by
  have h3 : (1 : ℝ) ≤ 3 := by norm_num
  have hpow : (1 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) := by
    have := Real.one_le_rpow h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    simpa using this
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
  exact inv_le_one_of_one_le₀ hpow

/-- Domain check: `u(g) ≤ 5/3 < 4` on `(0, 3^{-1/3}]`. -/
theorem u_le_five_thirds {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    u g ≤ (5 : ℝ) / 3 := by
  have hg1 : g ≤ 1 := le_trans hg three_neg_third_le_one
  have hv : v g ≤ 5 / 3 := by
    simp only [v]
    nlinarith [hg1]
  have hg2 : g ^ 2 ≤ (1 : ℝ) := by
    have := mul_le_mul hg1 hg1 hg0 (by norm_num)
    simpa [pow_two] using this
  have hv0 : 0 ≤ v g := by
    simp only [v]
    linarith [hg0]
  simp only [u]
  calc
    g ^ 2 * v g ≤ 1 * v g := mul_le_mul_of_nonneg_right hg2 hv0
    _ = v g := one_mul _
    _ ≤ 5 / 3 := hv

theorem u_lt_four {g : ℝ} (hg0 : 0 ≤ g) (hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    u g < 4 :=
  lt_of_le_of_lt (u_le_five_thirds hg0 hg) (by norm_num)

/-- Lemma R applies on the V3 domain. -/
theorem lemma_R_on_V3_domain {g : ℝ} (hg0 : 0 ≤ g)
    (hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    1 - (1 + u g) ^ (-((3 : ℝ) / 2))
      ≤ ((3 : ℝ) / 2 * u g) / (1 + (5 / 4) * u g) := by
  have hu0 : 0 ≤ u g := by
    simp only [u, v]
    positivity
  have hu4 : u g ≤ 4 := le_of_lt (u_lt_four hg0 hg)
  exact lemma_R hu0 hu4

/-- AM–GM case: when `σ ≥ 1/4`, `a_min = 2g`. -/
theorem a_min_of_AMGM {g : ℝ} (hg : 0 < g) :
    g + g ^ 2 / g = 2 * g := by
  field_simp [ne_of_gt hg]
  ring

/-- Rational lower bound: `4^{-1/3} > 5/8`. -/
theorem four_cbrt_gt_five_eighths :
    (5 : ℝ) / 8 < (4 : ℝ) ^ (-((1 : ℝ) / 3)) := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have hr : ((4 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 4 := by
    have hmul : (-((1 : ℝ) / 3)) * (3 : ℕ) = (-(1 : ℝ)) := by norm_num
    calc
      ((4 : ℝ) ^ (-((1 : ℝ) / 3))) ^ (3 : ℕ)
          = (4 : ℝ) ^ ((-((1 : ℝ) / 3)) * (3 : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h4]
      _ = (4 : ℝ) ^ (-(1 : ℝ)) := by rw [hmul]
      _ = (1 : ℝ) / 4 := by
        rw [Real.rpow_neg h4, Real.rpow_one]
        norm_num
  have hcube : ((5 : ℝ) / 8) ^ 3 < ((4 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 := by
    rw [hr]
    norm_num
  have hpos : 0 ≤ (4 : ℝ) ^ (-((1 : ℝ) / 3)) := by positivity
  exact lt_of_pow_lt_pow_left₀ 3 hpos hcube

/-- If `g ≥ 4^{-1/3}` then `2g > 1`. -/
theorem two_g_gt_one_of_ge_four_cbrt {g : ℝ}
    (hg : (4 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g) :
    (1 : ℝ) < 2 * g := by
  have h1 : (5 : ℝ) / 4 < 2 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) := by
    linarith [four_cbrt_gt_five_eighths]
  have h2 : (2 : ℝ) * (4 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ 2 * g :=
    mul_le_mul_of_nonneg_left hg (by norm_num)
  linarith

/-! ## `Ξ` and Lemma R reduction (algebraic identities) -/

/-- The V3 comparison function (depends on a choice of `a_min`). -/
noncomputable def Xi (g amin : ℝ) : ℝ :=
  (3 / (4 * g)) * (1 - (1 + u g) ^ (-((3 : ℝ) / 2)))
    - (3 / 8) * g * (v g) ^ 2
    + (3 / 16) * g ^ 3 * (v g) ^ 3
    + (3 / 8) * amin ^ (-((5 : ℝ) / 2))

/-- Algebraic identity: `(3/(4g)) · ((3/2)u)/(1+5u/4) = (9/8) · (gv)/(1+(5/4)u)`. -/
theorem lemma_R_scaled_id {g : ℝ} (hg : g ≠ 0) :
    (3 / (4 * g)) * (((3 : ℝ) / 2 * u g) / (1 + (5 / 4) * u g))
      = (9 / 8) * (g * v g) / (1 + (5 / 4) * u g) := by
  have key : (3 / (4 * g)) * ((3 : ℝ) / 2) * g ^ 2 = (9 / 8) * g := by
    field_simp [hg]
    ring
  simp only [u]
  -- (3/(4g)) * ((3/2) * g² v / den) = ((3/(4g))*(3/2)*g²) * (v/den)
  have hden : 1 + (5 / 4) * (g ^ 2 * v g) = 1 + (5 / 4) * u g := by
    simp only [u]
  -- rewrite as product
  calc
    (3 / (4 * g)) * ((3 / 2 * (g ^ 2 * v g)) / (1 + (5 / 4) * (g ^ 2 * v g)))
        = ((3 / (4 * g)) * (3 / 2) * g ^ 2) * (v g / (1 + (5 / 4) * (g ^ 2 * v g))) := by
          ring
    _ = ((9 / 8) * g) * (v g / (1 + (5 / 4) * (g ^ 2 * v g))) := by rw [key]
    _ = (9 / 8) * (g * v g) / (1 + (5 / 4) * (g ^ 2 * v g)) := by ring
    _ = (9 / 8) * (g * v g) / (1 + (5 / 4) * u g) := by simp only [u]

/-- With `3 - v = 2 - (2/3)g`. -/
theorem three_sub_v (g : ℝ) : (3 : ℝ) - v g = 2 - (2 / 3) * g := by
  simp only [v]
  ring

/-- Numerator factor after rewriting `3 - v`. -/
theorem num_factor_eq (g : ℝ) :
    3 - v g - (5 / 4) * g ^ 2 * (v g) ^ 2
      = 2 - (2 / 3) * g - (5 / 4) * g ^ 2 * (v g) ^ 2 := by
  rw [three_sub_v]

/-- Bracket appearing after Lemma R, before dropping the denominator. -/
noncomputable def V3bracket (g : ℝ) : ℝ :=
  (3 * g * v g) / (1 + (5 / 4) * u g) - g * (v g) ^ 2 + (1 / 2) * g ^ 3 * (v g) ^ 3

/-- Relation `(9/8)x - (3/8)y + (3/16)z = (3/8)(3x - y + (1/2)z)`. -/
theorem factor_three_eighths (x y z : ℝ) :
    (9 / 8) * x - (3 / 8) * y + (3 / 16) * z
      = (3 / 8) * (3 * x - y + (1 / 2) * z) := by
  ring

/-- The dropped-denominator majorant equals `(3/8) Z`. -/
theorem dropped_eq_three_eighths_Z (g : ℝ) :
    (3 / 8) *
        (g * v g * (2 - (2 / 3) * g - (5 / 4) * g ^ 2 * (v g) ^ 2)
          + (1 / 2) * g ^ 3 * (v g) ^ 3)
      = (3 / 8) * Z g := by
  rw [Z_expansion]

/-! ## Numerator positivity and drop-denominator -/

/-- `φ(g) = 2 - (2/3)g - (5/4)g² v(g)²`. -/
noncomputable def phi (g : ℝ) : ℝ :=
  2 - (2 / 3) * g - (5 / 4) * g ^ 2 * (v g) ^ 2

theorem phi_expanded (t : ℝ) :
    phi t = 2 - (2 / 3) * t - (5 / 4) * t ^ 2 - (5 / 3) * t ^ 3 - (5 / 9) * t ^ 4 := by
  simp only [phi, v]
  ring

/-- `3^{-1/3} < 7/10` because `(7/10)³ = 343/1000 > 1/3`. -/
theorem three_neg_third_lt_seven_tenths :
    (3 : ℝ) ^ (-((1 : ℝ) / 3)) < (7 : ℝ) / 10 := by
  have hcube : ((7 : ℝ) / 10) ^ 3 > (1 : ℝ) / 3 := by norm_num
  have hl : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 = (1 : ℝ) / 3 := by
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3]
    simp [Real.rpow_neg h3, Real.rpow_one]
  have : ((3 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 < ((7 : ℝ) / 10) ^ 3 := by
    rwa [hl]
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) this

/-- At `g = 7/10`, `φ > 1/5 > 0`. -/
theorem phi_at_seven_tenths_pos : (1 : ℝ) / 5 < phi (7 / 10) := by
  rw [phi_expanded]
  norm_num

/-- `φ` is antitone on `[0, ∞)`. -/
theorem phi_anti {g h : ℝ} (hg : 0 ≤ g) (gh : g ≤ h) : phi h ≤ phi g := by
  have h2 : g ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hg gh 2
  have h3 : g ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ hg gh 3
  have h4 : g ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ hg gh 4
  rw [phi_expanded g, phi_expanded h]
  nlinarith

theorem phi_pos_on_V3 {g : ℝ} (hg0 : 0 ≤ g)
    (hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    0 < phi g := by
  have hg' : g ≤ (7 : ℝ) / 10 :=
    le_trans hg (le_of_lt three_neg_third_lt_seven_tenths)
  have hanti := phi_anti hg0 hg'
  have hpos := phi_at_seven_tenths_pos
  linarith

/-- Polynomial identity behind the bracket rewrite. -/
theorem phi_clear (g : ℝ) :
    3 * g * v g - g * (v g) ^ 2 * (1 + (5 / 4) * u g) = g * v g * phi g := by
  simp only [phi, u, v]
  ring

/-- Rewrite of the bracket using `φ`. -/
theorem V3bracket_eq_phi {g : ℝ} (hden : 1 + (5 / 4) * u g ≠ 0) :
    V3bracket g
      = g * v g * phi g / (1 + (5 / 4) * u g) + (1 / 2) * g ^ 3 * (v g) ^ 3 := by
  set den := 1 + (5 / 4) * u g
  have hden' : den ≠ 0 := hden
  have hpoly := phi_clear g
  have hsub :
      (3 * g * v g) / den - g * (v g) ^ 2
        = g * v g * phi g / den := by
    have hb : g * (v g) ^ 2 = g * (v g) ^ 2 * den / den :=
      (mul_div_cancel_right₀ (g * (v g) ^ 2) hden').symm
    calc
      (3 * g * v g) / den - g * (v g) ^ 2
          = (3 * g * v g) / den - g * (v g) ^ 2 * den / den :=
            congrArg (fun t => (3 * g * v g) / den - t) hb
      _ = (3 * g * v g - g * (v g) ^ 2 * den) / den :=
          (sub_div (3 * g * v g) (g * (v g) ^ 2 * den) den).symm
      _ = (3 * g * v g - g * (v g) ^ 2 * (1 + (5 / 4) * u g)) / den := by
          simp only [den]
      _ = g * v g * phi g / den := by rw [hpoly]
  simp only [V3bracket]
  change (3 * g * v g) / den - g * (v g) ^ 2 + (1 / 2) * g ^ 3 * (v g) ^ 3
      = g * v g * phi g / den + (1 / 2) * g ^ 3 * (v g) ^ 3
  linarith [hsub]

theorem Z_eq_phi (g : ℝ) :
    Z g = g * v g * phi g + (1 / 2) * g ^ 3 * (v g) ^ 3 := by
  simpa [phi] using (Z_expansion g).symm

/-- Dropping the denominator: `V3bracket ≤ Z` on the V3 domain. -/
theorem V3bracket_le_Z {g : ℝ} (hg0 : 0 ≤ g) (_hgpos : 0 < g)
    (hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    V3bracket g ≤ Z g := by
  have hu0 : 0 ≤ u g := by simp only [u, v]; positivity
  have hden : 1 ≤ 1 + (5 / 4) * u g := by
    have : 0 ≤ (5 / 4) * u g := by positivity
    linarith
  have hdenpos : 0 < 1 + (5 / 4) * u g := lt_of_lt_of_le (by norm_num) hden
  have hphi := le_of_lt (phi_pos_on_V3 hg0 hg)
  have hv0 : 0 ≤ v g := by simp only [v]; linarith
  have hnum : 0 ≤ g * v g * phi g := mul_nonneg (mul_nonneg hg0 hv0) hphi
  have hquot :
      g * v g * phi g / (1 + (5 / 4) * u g) ≤ g * v g * phi g :=
    (div_le_iff₀ hdenpos).mpr (by nlinarith [hnum, hden])
  rw [V3bracket_eq_phi (ne_of_gt hdenpos), Z_eq_phi]
  linarith [hquot]

/-- After Lemma R: `Ξ - (3/8) a_min^{-5/2} ≤ (3/8) V3bracket`. -/
theorem Xi_le_three_eighths_bracket (g amin : ℝ) (hg : 0 < g)
    (hR : 1 - (1 + u g) ^ (-((3 : ℝ) / 2))
      ≤ ((3 : ℝ) / 2 * u g) / (1 + (5 / 4) * u g)) :
    Xi g amin - (3 / 8) * amin ^ (-((5 : ℝ) / 2)) ≤ (3 / 8) * V3bracket g := by
  have hne : g ≠ 0 := ne_of_gt hg
  have hscale : 0 ≤ 3 / (4 * g) := by positivity
  have h1 :
      (3 / (4 * g)) * (1 - (1 + u g) ^ (-((3 : ℝ) / 2)))
        ≤ (3 / (4 * g)) * (((3 : ℝ) / 2 * u g) / (1 + (5 / 4) * u g)) :=
    mul_le_mul_of_nonneg_left hR hscale
  have hid := lemma_R_scaled_id hne
  have h2 :
      (3 / (4 * g)) * (1 - (1 + u g) ^ (-((3 : ℝ) / 2)))
        ≤ (9 / 8) * (g * v g) / (1 + (5 / 4) * u g) := by
    linarith [h1, hid]
  simp only [Xi]
  have hbracket :
      (9 / 8) * (g * v g) / (1 + (5 / 4) * u g)
          - (3 / 8) * g * (v g) ^ 2 + (3 / 16) * g ^ 3 * (v g) ^ 3
        = (3 / 8) * V3bracket g := by
    simp only [V3bracket]
    ring
  linarith [h2, hbracket]

/-- Main algebraic reduction: `Ξ ≤ (3/8) Z + (3/8) a_min^{-5/2}` on the V3 domain. -/
theorem Xi_le_three_eighths_Z (g amin : ℝ) (hg : 0 < g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    Xi g amin ≤ (3 / 8) * Z g + (3 / 8) * amin ^ (-((5 : ℝ) / 2)) := by
  have hg0 : 0 ≤ g := le_of_lt hg
  have hR := lemma_R_on_V3_domain hg0 hgdom
  have h1 := Xi_le_three_eighths_bracket g amin hg hR
  have h2 := V3bracket_le_Z hg0 hg hgdom
  have : (3 / 8) * V3bracket g ≤ (3 / 8) * Z g :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith

/-- Proposition V3: `Ξ < 3/4` when `a_min ≥ 1`. -/
theorem prop_V3 (g amin : ℝ) (hg : 0 < g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)))
    (hamin : (1 : ℝ) ≤ amin) :
    Xi g amin < (3 : ℝ) / 4 := by
  have hg0 : 0 ≤ g := le_of_lt hg
  have hZ := Z_le_fifteen_sixteenths hg0 hgdom
  have hΞ := Xi_le_three_eighths_Z g amin hg hgdom
  exact prop_V3_closure hZ hamin hΞ

/-- `a_min = 2g ≥ 1` on the AM–GM zone `g ≥ 4^{-1/3}`. -/
theorem a_min_ge_one_AMGM {g : ℝ}
    (hg : (4 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g) :
    (1 : ℝ) ≤ 2 * g :=
  le_of_lt (two_g_gt_one_of_ge_four_cbrt hg)

/-- Proposition V3 on the AM–GM zone (exact `a_min = 2g`). -/
theorem prop_V3_AMGM (g : ℝ) (hg : 0 < g)
    (hge : (4 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    Xi g (2 * g) < (3 : ℝ) / 4 :=
  prop_V3 g (2 * g) hg hgdom (a_min_ge_one_AMGM hge)

end LeanEhpD3.V3
