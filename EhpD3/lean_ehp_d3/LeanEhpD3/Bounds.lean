import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.TheoremD

/-!
# Theorem D — radial bounds `a̲`, `ā` and `S♯`
-/

namespace LeanEhpD3.TheoremDBounds

open Real LeanEhpD3.TheoremD

noncomputable def p3 (g : ℝ) : ℝ := (1 + √(1 + 4 * g ^ 3)) / 2

noncomputable def aBar (g : ℝ) : ℝ :=
  let ξ := p3 g ^ ((2 : ℝ) / 3)
  ξ + g ^ 2 / ξ

noncomputable def aUnder (g : ℝ) : ℝ :=
  max ((2 : ℝ) ^ (-((2 : ℝ) / 3))) (2 * g)

noncomputable def head (g a : ℝ) : ℝ :=
  3 * √a - (3 * g ^ 2) / (4 * (a * √a))

noncomputable def tail (g a : ℝ) : ℝ :=
  (3 * g ^ 3) / (8 * (a ^ 2 * √a))

noncomputable def Ssharp (g : ℝ) : ℝ :=
  head g (aBar g) + tail g (aUnder g)

theorem p3_pos {g : ℝ} (hg : 0 ≤ g) : 0 < p3 g := by
  simp only [p3]
  have : 0 ≤ 1 + 4 * g ^ 3 := by positivity
  have : 1 ≤ 1 + √(1 + 4 * g ^ 3) := by
    have : 0 ≤ √(1 + 4 * g ^ 3) := sqrt_nonneg _
    linarith
  positivity

theorem aBar_pos {g : ℝ} (hg : 0 ≤ g) : 0 < aBar g := by
  simp only [aBar]
  have hp := p3_pos hg
  have hξ : 0 < p3 g ^ ((2 : ℝ) / 3) := by positivity
  have : 0 ≤ g ^ 2 / (p3 g ^ ((2 : ℝ) / 3)) := by positivity
  positivity

/-! ## `ξ + g²/ξ` -/

theorem xi_plus_ge_two_g {ξ g : ℝ} (hξ : 0 < ξ) (_hg : 0 ≤ g) :
    2 * g ≤ ξ + g ^ 2 / ξ := by
  have hξ0 : ξ ≠ 0 := ne_of_gt hξ
  have hid : ξ + g ^ 2 / ξ - 2 * g = (ξ - g) ^ 2 / ξ := by
    field_simp [hξ0]
    ring
  have hnn : 0 ≤ (ξ - g) ^ 2 / ξ :=
    div_nonneg (sq_nonneg _) (le_of_lt hξ)
  linarith [hid]

theorem xi_map_mono {g ξ₁ ξ₂ : ℝ} (hg : 0 ≤ g)
    (hξ1 : 0 < ξ₁) (h1 : g ≤ ξ₁) (h12 : ξ₁ ≤ ξ₂) :
    ξ₁ + g ^ 2 / ξ₁ ≤ ξ₂ + g ^ 2 / ξ₂ := by
  have hξ2 : 0 < ξ₂ := lt_of_lt_of_le hξ1 h12
  have hdiff :
      (ξ₂ + g ^ 2 / ξ₂) - (ξ₁ + g ^ 2 / ξ₁)
        = (ξ₂ - ξ₁) * (1 - g ^ 2 / (ξ₁ * ξ₂)) := by
    field_simp [ne_of_gt hξ1, ne_of_gt hξ2]
    ring
  have hfac : 0 ≤ ξ₂ - ξ₁ := by linarith
  have hprod : g ^ 2 ≤ ξ₁ * ξ₂ := by
    have : g * g ≤ ξ₁ * ξ₂ :=
      mul_le_mul h1 (le_trans h1 h12) hg (le_of_lt hξ1)
    simpa [pow_two] using this
  have hsec : 0 ≤ 1 - g ^ 2 / (ξ₁ * ξ₂) := by
    have hpos : 0 < ξ₁ * ξ₂ := mul_pos hξ1 hξ2
    exact sub_nonneg.mpr ((div_le_one hpos).mpr hprod)
  linarith [hdiff, mul_nonneg hfac hsec]

theorem a_bounds_of_xi {g ξ : ℝ} (hg : 0 ≤ g) (hξ : 0 < ξ)
    (hge : g ≤ ξ) (hle : ξ ≤ p3 g ^ ((2 : ℝ) / 3)) :
    2 * g ≤ ξ + g ^ 2 / ξ ∧ ξ + g ^ 2 / ξ ≤ aBar g :=
  ⟨xi_plus_ge_two_g hξ hg, by simpa [aBar] using xi_map_mono hg hξ hge hle⟩

theorem two_g_le_aUnder {g : ℝ} (_hg : 0 ≤ g) : 2 * g ≤ aUnder g :=
  le_max_right _ _

theorem two_pow_le_aUnder (g : ℝ) :
    (2 : ℝ) ^ (-((2 : ℝ) / 3)) ≤ aUnder g :=
  le_max_left _ _

theorem aUnder_pos {g : ℝ} (_hg : 0 ≤ g) : 0 < aUnder g := by
  have hpos : 0 < (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by positivity
  exact lt_of_lt_of_le hpos (two_pow_le_aUnder g)

/-! ## Monotonicity of `head` / anti of `tail` -/

theorem head_mono {g a b : ℝ} (_hg : 0 ≤ g) (ha : 0 < a) (hab : a ≤ b) :
    head g a ≤ head g b := by
  simp only [head]
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set u := √a
  set v := √b
  have hu0 : 0 < u := sqrt_pos.mpr ha
  have hv0 : 0 < v := sqrt_pos.mpr hb
  have huv : u ≤ v := sqrt_le_sqrt hab
  have hrew_a : a * √a = u ^ 3 := by
    have : a = u ^ 2 := by
      change a = √a ^ 2
      exact (sq_sqrt (le_of_lt ha)).symm
    rw [this]
    have : √(u ^ 2) = u := sqrt_sq (le_of_lt hu0)
    -- a * √a = u² * √(u²) = u² * u
    change u ^ 2 * √(u ^ 2) = u ^ 3
    rw [this]
    ring
  have hrew_b : b * √b = v ^ 3 := by
    have : b = v ^ 2 := by
      change b = √b ^ 2
      exact (sq_sqrt (le_of_lt hb)).symm
    rw [this]
    have : √(v ^ 2) = v := sqrt_sq (le_of_lt hv0)
    change v ^ 2 * √(v ^ 2) = v ^ 3
    rw [this]
    ring
  have hdiff :
      (3 * v - (3 * g ^ 2) / (4 * v ^ 3))
        - (3 * u - (3 * g ^ 2) / (4 * u ^ 3))
        = 3 * (v - u)
          + (3 * g ^ 2) / 4 * (1 / u ^ 3 - 1 / v ^ 3) := by
    ring
  have h1 : 0 ≤ 3 * (v - u) := by nlinarith
  have h2 : 0 ≤ (3 * g ^ 2) / 4 * (1 / u ^ 3 - 1 / v ^ 3) := by
    have : 0 ≤ 1 / u ^ 3 - 1 / v ^ 3 := by
      have hu3 : 0 < u ^ 3 := by positivity
      have hv3 : 0 < v ^ 3 := by positivity
      have hpow : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (le_of_lt hu0) huv 3
      have := (one_div_le_one_div hv3 hu3).mpr hpow
      linarith
    exact mul_nonneg (by positivity) this
  have hφ : 3 * u - (3 * g ^ 2) / (4 * u ^ 3)
      ≤ 3 * v - (3 * g ^ 2) / (4 * v ^ 3) := by
    linarith [hdiff, h1, h2]
  calc
    3 * √a - (3 * g ^ 2) / (4 * (a * √a))
        = 3 * u - (3 * g ^ 2) / (4 * u ^ 3) := by rw [hrew_a]
    _ ≤ 3 * v - (3 * g ^ 2) / (4 * v ^ 3) := hφ
    _ = 3 * √b - (3 * g ^ 2) / (4 * (b * √b)) := by rw [hrew_b]

theorem tail_anti_den {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    1 / (b ^ 2 * √b) ≤ 1 / (a ^ 2 * √a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine (one_div_le_one_div (by positivity) (by positivity)).mpr ?_
  have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (le_of_lt ha) hab 2
  have h2 : √a ≤ √b := sqrt_le_sqrt hab
  exact mul_le_mul h1 h2 (sqrt_nonneg _) (sq_nonneg b)

theorem tail_anti {g a b : ℝ} (_hg : 0 ≤ g) (ha : 0 < a) (hab : a ≤ b) :
    tail g b ≤ tail g a := by
  simp only [tail]
  have h := tail_anti_den ha hab
  have hc : 0 ≤ (3 : ℝ) * g ^ 3 / 8 := by positivity
  have := mul_le_mul_of_nonneg_left h hc
  convert this using 1 <;> ring

/-! ## `Σ ≤ S♯` -/

theorem theorem_D_le_head_tail {g a ψ : ℝ}
    (ha : 0 < a) (hg : 0 ≤ g) (hga : 2 * g ≤ a) :
    Sigma (2 * g) a ψ ≤ head g a + tail g a * cos (3 * ψ) := by
  have h := theorem_D (ψ := ψ) ha hg hga
  simp only [head, tail]
  convert h using 1
  ring

theorem Sigma_le_Ssharp {g a ψ : ℝ}
    (hg : 0 ≤ g) (ha : 0 < a)
    (hunder : aUnder g ≤ a) (hbar : a ≤ aBar g)
    (hc : cos (3 * ψ) ≤ 1) :
    Sigma (2 * g) a ψ ≤ Ssharp g := by
  have hga : 2 * g ≤ a := le_trans (two_g_le_aUnder hg) hunder
  have haUnder : 0 < aUnder g := by
    have hpos : 0 < (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by positivity
    exact lt_of_lt_of_le hpos (two_pow_le_aUnder g)
  have h0 := theorem_D_le_head_tail (ψ := ψ) ha hg hga
  have hhead := head_mono hg ha hbar
  have htail := tail_anti hg haUnder hunder
  have ht0 : 0 ≤ tail g a := by simp only [tail]; positivity
  have hcos : tail g a * cos (3 * ψ) ≤ tail g a := by nlinarith [hc]
  have h1 : Sigma (2 * g) a ψ ≤ head g a + tail g a := by linarith
  have h2 : head g a + tail g a ≤ head g (aBar g) + tail g (aUnder g) := by
    linarith
  simpa [Ssharp] using le_trans h1 h2

end LeanEhpD3.TheoremDBounds
