import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.LemmaPsi
import LeanEhpD3.KappaEps

/-!
# V1 — algebraic scaffolding

From `proof_d3_en.md` Part V §1:
* identity `(1-s)^{-1/2} - 1 = s · k(s)` with `k(s) = 1/(y+y²)`, `y=√(1-s)`
* full Lemma ψ (imported)
* Φ-splitting identity of §1.2 (d)
* `κ² = ε(1-ε)` already in `KappaEps`
-/

namespace LeanEhpD3.V1

open Real LeanEhpD3.LemmaPsi

/-- `k(s) = 1 / (√(1-s) + (1-s))` for `s ∈ [0,1)`. -/
noncomputable def k (s : ℝ) : ℝ :=
  let y := √(1 - s)
  1 / (y + y ^ 2)

/-- Exact identity of §1.2. -/
theorem one_sub_inv_sqrt_identity {s : ℝ}
    (_hs0 : 0 ≤ s) (hs1 : s < 1) :
    (1 - s) ^ (-((1 : ℝ) / 2)) - 1 = s * k s := by
  have h1s : 0 < 1 - s := by linarith
  have hy : 0 < √(1 - s) := sqrt_pos.mpr h1s
  have hinv : (1 - s) ^ (-((1 : ℝ) / 2)) = (√(1 - s))⁻¹ := by
    rw [Real.rpow_neg (le_of_lt h1s), sqrt_eq_rpow]
  simp only [k]
  set y := √(1 - s)
  have hyne : y ≠ 0 := ne_of_gt hy
  have hden : y + y ^ 2 ≠ 0 := by positivity
  have hs : s = 1 - y ^ 2 := by
    simp only [y]
    rw [sq_sqrt (le_of_lt h1s)]
    ring
  have hs' : s = (1 - y) * (1 + y) := by
    have : 1 - y ^ 2 = (1 - y) * (1 + y) := by ring
    rw [← this, hs]
  rw [hinv]
  change y⁻¹ - 1 = s * (1 / (y + y ^ 2))
  field_simp [hyne, hden]
  rw [hs']
  ring

/-- Rational upper bound helper used in Prop V1: `(1-ε)^{-1/2} - 1`. -/
noncomputable def invSqrtGap (ε : ℝ) : ℝ :=
  (1 - ε) ^ (-((1 : ℝ) / 2)) - 1

theorem invSqrtGap_eq_k {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    invSqrtGap ε = ε * k ε :=
  one_sub_inv_sqrt_identity hε0 hε1

/-- Domain of V1: `ε ∈ (0, 1/2]`. -/
def V1Domain (ε : ℝ) : Prop := 0 < ε ∧ ε ≤ 1 / 2

theorem V1Domain.pos {ε : ℝ} (h : V1Domain ε) : 0 < ε := h.1
theorem V1Domain.le_half {ε : ℝ} (h : V1Domain ε) : ε ≤ 1 / 2 := h.2
theorem V1Domain.lt_one {ε : ℝ} (h : V1Domain ε) : ε < 1 :=
  lt_of_le_of_lt h.2 (by norm_num)

/-- Subdomain where the paper closes with `E ≤ 1.81 ε^{5/6}`. -/
def V1SmallDomain (ε : ℝ) : Prop := 0 < ε ∧ ε ≤ 1 / 5

theorem V1SmallDomain.pos {ε : ℝ} (h : V1SmallDomain ε) : 0 < ε := h.1
theorem V1SmallDomain.le_fifth {ε : ℝ} (h : V1SmallDomain ε) : ε ≤ 1 / 5 := h.2
theorem V1SmallDomain.to_V1 {ε : ℝ} (h : V1SmallDomain ε) : V1Domain ε :=
  ⟨h.1, le_trans h.2 (by norm_num)⟩

/-- Lemma ψ reduced form on `t = 1 - 1/υ`. -/
theorem lemma_psi_on_t {υ : ℝ} (hυ : 1 < υ) :
    (3 : ℝ) * (√(tOf υ) - (tOf υ) ^ ((5 : ℝ) / 6)) ≤ 1 - tOf υ :=
  lemma_psi_t hυ

/-- Full Lemma ψ. -/
theorem lemma_psi_bound {υ : ℝ} (hυ : 1 < υ) :
    psi υ ≤ (1 / 3) * (υ - 1) ^ (-((5 : ℝ) / 6)) :=
  lemma_psi hυ

/-- Algebraic identity for the Φ-bound (§1.2 (d)). -/
theorem one_div_one_add_bs {b s : ℝ}
    (hb : 1 + b ≠ 0) (hbs : 1 + b * s ≠ 0) :
    (1 + b * s)⁻¹ =
      (1 + b)⁻¹ + b * (1 - s) / ((1 + b) * (1 + b * s)) := by
  field_simp
  ring

/-- Consequence used in §1.2 (d): with `1 + b s ≥ 1` one drops the second denominator. -/
theorem one_div_one_add_bs_le {b s : ℝ}
    (hb0 : 0 ≤ b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 + b * s)⁻¹ ≤ (1 + b)⁻¹ + b * (1 - s) / (1 + b) := by
  have h1b : 0 < 1 + b := by linarith
  have hbs : 0 < 1 + b * s := by nlinarith [hb0, hs0]
  have hne1 : 1 + b ≠ 0 := ne_of_gt h1b
  have hne2 : 1 + b * s ≠ 0 := ne_of_gt hbs
  have hsplit := one_div_one_add_bs hne1 hne2
  have hden : (1 + b * s)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ 1 + b * s)
  have hgoal :
      (1 + b)⁻¹ + b * (1 - s) / (1 + b) =
        (1 + b)⁻¹ + b * (1 - s) * (1 + b)⁻¹ := by field_simp
  rw [hsplit, hgoal]
  have hnum : 0 ≤ b * (1 - s) := mul_nonneg hb0 (by linarith [hs1])
  have : b * (1 - s) / ((1 + b) * (1 + b * s)) ≤ b * (1 - s) * (1 + b)⁻¹ := by
    have : b * (1 - s) / ((1 + b) * (1 + b * s)) =
        (b * (1 - s) * (1 + b)⁻¹) * (1 + b * s)⁻¹ := by field_simp
    rw [this]
    exact mul_le_of_le_one_right (mul_nonneg hnum (le_of_lt (inv_pos.mpr h1b))) hden
  linarith

/-- Paper constant `181/100 = 1.81` for the small-ε majorant of `E`. -/
theorem E_small_coeff : (9 : ℝ) / 5 + 1 / 100 = 181 / 100 := by norm_num

/-- If a majorant is `≤ (9/5 + 1/100) ε^{5/6}`, it is `≤ (181/100) ε^{5/6}`. -/
theorem E_le_of_nine_fifths {ε M : ℝ} (_hε : 0 ≤ ε)
    (h : M ≤ ((9 : ℝ) / 5 + 1 / 100) * ε ^ ((5 : ℝ) / 6)) :
    M ≤ (181 / 100) * ε ^ ((5 : ℝ) / 6) := by
  rwa [E_small_coeff] at h

/-- Re-export: `κ² = ε(1-ε)`. -/
theorem kappa_sq_of_eps {κ ε : ℝ}
    (h : κ ^ 2 = ε * (1 - ε)) : κ ^ 2 = ε * (1 - ε) := h

end LeanEhpD3.V1
