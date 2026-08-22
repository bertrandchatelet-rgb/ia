import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# `𝒞(w)` for V2

From `proof_d3_en.md` Proposition V2:
on `[0,1/4]` one has `𝒞(w) ≥ q(√w)`, `q` decreases on `[0,1/2]`, and `q(1/2)>0`.
-/

namespace LeanEhpD3.Cw

open Real

noncomputable def C (w : ℝ) : ℝ :=
  1 + (3 / 8) * √w / (1 - w) ^ ((3 : ℝ) / 2)
    - √(w * (1 - w))
    - (2 / √3) * √((1 - w) / (2 + w))

noncomputable def q (W : ℝ) : ℝ :=
  (1 - √((2 : ℝ) / 3)) - (5 / 8) * W
    + (3 / 4) * √((2 : ℝ) / 3) * W ^ 2
    - (3 / 8) * √((2 : ℝ) / 3) * W ^ 4

noncomputable def f (w : ℝ) : ℝ := (1 - w) / (2 + w)

theorem sqrt_two_div_three : √((2 : ℝ) / 3) = √6 / 3 := by
  rw [sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (div_nonneg (sqrt_nonneg _) (by norm_num))]
  rw [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

theorem q_half_formula :
    q (1 / 2) = (11 : ℝ) / 16 - (107 : ℝ) / 384 * √6 := by
  unfold q; rw [sqrt_two_div_three]; ring

theorem q_half_pos_int : (264 : Nat) ^ 2 > 107 ^ 2 * 6 := by
  norm_num

theorem q_half_pos : 0 < q (1 / 2) := by
  rw [q_half_formula]
  have h6 : (0 : ℝ) ≤ 6 := by norm_num
  have key : ((107 : ℝ) * √6) ^ 2 < (264 : ℝ) ^ 2 := by
    have : (107 : ℝ) ^ 2 * 6 < 264 ^ 2 := by exact_mod_cast q_half_pos_int
    calc
      (107 * √6) ^ 2 = 107 ^ 2 * (√6) ^ 2 := by ring
      _ = 107 ^ 2 * 6 := by rw [sq_sqrt h6]
      _ < 264 ^ 2 := this
  have hlt : (107 : ℝ) * √6 < 264 := by
    nlinarith [key, sq_nonneg (264 - 107 * √6), Real.sqrt_nonneg 6]
  have : (107 : ℝ) / 384 * √6 < 11 / 16 := by
    have : (11 : ℝ) / 16 * 384 = 264 := by norm_num
    nlinarith
  linarith

/-! ## (i) Central terms -/

theorem rpow_le_one_on_unit {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (1 - w) ^ ((3 : ℝ) / 2) ≤ 1 :=
  Real.rpow_le_one (by linarith : 0 ≤ 1 - w) (by linarith) (by norm_num)

theorem central_lb {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    (3 / 8) * √w / (1 - w) ^ ((3 : ℝ) / 2) - √(w * (1 - w))
      ≥ - (5 / 8) * √w := by
  have hdenpos : 0 < (1 - w) ^ ((3 : ℝ) / 2) := by
    have : 0 < 1 - w := by linarith
    positivity
  have hA' : (3 / 8) * √w / (1 - w) ^ ((3 : ℝ) / 2) ≥ (3 / 8) * √w := by
    have hden_le := rpow_le_one_on_unit hw0 hw1
    have hw : 0 ≤ √w := sqrt_nonneg _
    have hdiv : √w ≤ √w / (1 - w) ^ ((3 : ℝ) / 2) :=
      (le_div_iff₀ hdenpos).mpr (by
        simpa using mul_le_mul_of_nonneg_left hden_le hw)
    have := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 3 / 8)
    -- 3/8 * √w ≤ 3/8 * (√w / den) which is (3/8 * √w) / den after assoc?
    -- Actually (3/8)*(√w/den) = (3/8*√w)/den
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hB : √(w * (1 - w)) ≤ √w := by
    apply sqrt_le_sqrt
    nlinarith [hw0, hw1]
  linarith

/-! ## (ii) Bound on `√f` -/

theorem f_taylor_clear (w : ℝ) :
    (2 + w) * (4 - 6 * w + 3 * w ^ 2) - 8 * (1 - w) = 3 * w ^ 3 := by
  ring

/-- `f(w) ≤ 1/2 − (3/4)w + (3/8)w²` for `w ≥ 0`. -/
theorem f_taylor_ub {w : ℝ} (hw0 : 0 ≤ w) :
    f w ≤ 1 / 2 - (3 / 4) * w + (3 / 8) * w ^ 2 := by
  have hden : 0 < 2 + w := by linarith
  simp only [f]
  rw [div_le_iff₀ hden]
  have hT : 1 / 2 - (3 / 4) * w + (3 / 8) * w ^ 2
      = (4 - 6 * w + 3 * w ^ 2) / 8 := by ring
  rw [hT]
  -- 1-w ≤ ((4-6w+3w²)/8)*(2+w) ↔ 8(1-w) ≤ (4-6w+3w²)(2+w)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
  have hclear := f_taylor_clear w
  have hw3 : 0 ≤ w ^ 3 := pow_nonneg hw0 3
  nlinarith

/-- `√(1−x) ≤ 1 − x/2` for `x ∈ [0,1]`. -/
theorem sqrt_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    √(1 - x) ≤ 1 - x / 2 := by
  have hrhs : 0 ≤ 1 - x / 2 := by linarith
  have harg : 0 ≤ 1 - x := by linarith
  rw [sqrt_le_left hrhs]
  nlinarith [sq_nonneg x]

noncomputable def xOf (w : ℝ) : ℝ := (3 / 2) * w - (3 / 4) * w ^ 2

theorem f_eq_half_one_sub_x (w : ℝ) :
    1 / 2 - (3 / 4) * w + (3 / 8) * w ^ 2 = (1 / 2) * (1 - xOf w) := by
  simp only [xOf]; ring

theorem xOf_nonneg {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    0 ≤ xOf w := by
  simp only [xOf]; nlinarith

theorem xOf_le_one {w : ℝ} (_hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    xOf w ≤ 1 := by
  simp only [xOf]; nlinarith

theorem sqrt_one_div_two : √(1 / 2 : ℝ) = 1 / √2 := by
  rw [sqrt_div (by norm_num : (0 : ℝ) ≤ (1 : ℝ)), sqrt_one]

/-- `√f(w) ≤ (1/√2)(1 − (3/4)w + (3/8)w²)` on `[0,1/4]`. -/
theorem sqrt_f_ub {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    √(f w) ≤ (1 / √2) * (1 - (3 / 4) * w + (3 / 8) * w ^ 2) := by
  have hfT := f_taylor_ub hw0
  have hsqrt_mono : √(f w) ≤ √(1 / 2 - (3 / 4) * w + (3 / 8) * w ^ 2) :=
    sqrt_le_sqrt hfT
  have hx0 := xOf_nonneg hw0 hw1
  have hx1 := xOf_le_one hw0 hw1
  have hhalf :
      √(1 / 2 - (3 / 4) * w + (3 / 8) * w ^ 2)
        = √(1 / 2) * √(1 - xOf w) := by
    rw [f_eq_half_one_sub_x, sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hxle := sqrt_one_sub_le hx0 hx1
  have hx_simp : 1 - xOf w / 2 = 1 - (3 / 4) * w + (3 / 8) * w ^ 2 := by
    simp only [xOf]; ring
  calc
    √(f w) ≤ √(1 / 2 - (3 / 4) * w + (3 / 8) * w ^ 2) := hsqrt_mono
    _ = √(1 / 2) * √(1 - xOf w) := hhalf
    _ = (1 / √2) * √(1 - xOf w) := by rw [sqrt_one_div_two]
    _ ≤ (1 / √2) * (1 - xOf w / 2) :=
        mul_le_mul_of_nonneg_left hxle (by positivity)
    _ = (1 / √2) * (1 - (3 / 4) * w + (3 / 8) * w ^ 2) := by rw [hx_simp]

/-- `(2/√3)·(1/√2) = √(2/3)`. -/
theorem two_div_sqrt3_div_sqrt2 : (2 : ℝ) / √3 * (1 / √2) = √((2 : ℝ) / 3) := by
  have h32 : √3 * √2 = √6 := by
    rw [mul_comm, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hL : (2 : ℝ) / √3 * (1 / √2) = 2 / √6 := by
    field_simp [h32]
  rw [hL, eq_comm]
  refine (sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (div_nonneg (by norm_num) (sqrt_nonneg _))).mpr ?_
  have h6 : √6 ≠ 0 := by positivity
  field_simp [h6]
  norm_num

theorem last_term_lb {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    - (2 / √3) * √(f w)
      ≥ - √((2 : ℝ) / 3) * (1 - (3 / 4) * w + (3 / 8) * w ^ 2) := by
  have hsf := sqrt_f_ub hw0 hw1
  have hcoeff : 0 ≤ (2 : ℝ) / √3 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsf hcoeff
  have hrew :
      (2 / √3) * ((1 / √2) * (1 - (3 / 4) * w + (3 / 8) * w ^ 2))
        = √((2 : ℝ) / 3) * (1 - (3 / 4) * w + (3 / 8) * w ^ 2) := by
    rw [← mul_assoc, two_div_sqrt3_div_sqrt2]
  linarith [hmul.trans_eq hrew]

/-! ## Assemble `𝒞 ≥ q` -/

theorem C_ge_q {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    C w ≥ q (√w) := by
  have hw1' : w < 1 := by linarith
  have hc := central_lb hw0 hw1'
  have hl := last_term_lb hw0 hw1
  have hwsq : (√w) ^ 2 = w := sq_sqrt hw0
  have hw4 : (√w) ^ 4 = w ^ 2 := by
    calc (√w) ^ 4 = ((√w) ^ 2) ^ 2 := by ring
      _ = w ^ 2 := by rw [hwsq]
  have hrhs :
      1 - (5 / 8) * √w
          - √((2 : ℝ) / 3) * (1 - (3 / 4) * w + (3 / 8) * w ^ 2)
        = q (√w) := by
    unfold q
    rw [← hwsq]
    ring_nf
    simp [hw4, hwsq]
    ring
  have hl' :
      - (2 / √3) * √((1 - w) / (2 + w))
        ≥ - √((2 : ℝ) / 3) * (1 - (3 / 4) * w + (3 / 8) * w ^ 2) := by
    simpa [f] using hl
  unfold C
  linarith [hc, hl', hrhs]

/-! ## (iii) Antitonicity of `q` on `[0,1/2]` -/

theorem three_four_sqrt_lt : (3 / 4 : ℝ) * √((2 : ℝ) / 3) < 5 / 8 := by
  have ha2 : (√((2 : ℝ) / 3)) ^ 2 = (2 : ℝ) / 3 := sq_sqrt (by norm_num)
  rw [← sq_lt_sq₀ (by positivity) (by positivity)]
  calc
    ((3 / 4) * √((2 : ℝ) / 3)) ^ 2 = (9 / 16) * (2 / 3) := by rw [mul_pow, ha2]; ring
    _ = 3 / 8 := by ring
    _ < 25 / 64 := by norm_num
    _ = (5 / 8) ^ 2 := by ring

theorem q_antitone_on_half {W₀ W₁ : ℝ}
    (h0 : 0 ≤ W₀) (h01 : W₀ ≤ W₁) (h1 : W₁ ≤ 1 / 2) :
    q W₁ ≤ q W₀ := by
  set a := √((2 : ℝ) / 3)
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have hdiff :
      q W₁ - q W₀
        = (W₁ - W₀) *
          (- (5 / 8)
            + (3 / 4) * a * (W₁ + W₀)
            - (3 / 8) * a * (W₁ + W₀) * (W₁ ^ 2 + W₀ ^ 2)) := by
    simp only [q, a]; ring
  have hsum : W₁ + W₀ ≤ 1 := by nlinarith
  have hconst : (3 / 4 : ℝ) * a < 5 / 8 := by
    simpa [a] using three_four_sqrt_lt
  have hbr :
      - (5 / 8)
          + (3 / 4) * a * (W₁ + W₀)
          - (3 / 8) * a * (W₁ + W₀) * (W₁ ^ 2 + W₀ ^ 2)
        ≤ 0 := by
    have hdrop :
        0 ≤ (3 / 8) * a * (W₁ + W₀) * (W₁ ^ 2 + W₀ ^ 2) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) (by linarith))
      positivity
    have hmain : - (5 / 8) + (3 / 4) * a * (W₁ + W₀) ≤ 0 := by
      nlinarith [ha0, hsum, hconst]
    linarith
  have hWdiff : 0 ≤ W₁ - W₀ := by linarith
  have : q W₁ - q W₀ ≤ 0 := by
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos hWdiff hbr
  linarith

/-! ## (iv) Positivity -/

theorem C_pos {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 4) :
    0 < C w := by
  have hCq := C_ge_q hw0 hw1
  have hW0 : 0 ≤ √w := sqrt_nonneg _
  have hW1 : √w ≤ 1 / 2 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, by nlinarith [hw1]⟩
  have hq : q (1 / 2) ≤ q (√w) := q_antitone_on_half hW0 hW1 (le_rfl)
  linarith [q_half_pos]

end LeanEhpD3.Cw
