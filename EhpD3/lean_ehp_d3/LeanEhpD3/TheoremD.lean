import LeanEhpD3.Moments
import LeanEhpD3.LemmaE
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Theorem D — algebraic core + termwise bound

From `proof_d3_en.md` §5: after Theorem C (`Σ = √a ∑ √(1+sⱼ)`, `sⱼ = ρ mⱼ/a`,
`ρ ≤ a`) and Lemma E, the moments give

`Σ ≤ 3√a − 3ρ²/(16 a^{3/2}) + 3ρ³ cos(3ψ)/(64 a^{5/2})`,

and with `ρ = 2g`:

`Σ ≤ 3√a − 3g²/(4 a^{3/2}) + 3g³ cos(3ψ)/(8 a^{5/2})`.
-/

namespace LeanEhpD3.TheoremD

open Real LeanEhpD3.Moments LeanEhpD3.LemmaE

/-- Renormalized Cardano summands `sⱼ = ρ mⱼ / a`. -/
noncomputable def s0 (ρ a ψ : ℝ) : ℝ := ρ * m0 ψ / a
noncomputable def s1 (ρ a ψ : ℝ) : ℝ := ρ * m1 ψ / a
noncomputable def s2 (ρ a ψ : ℝ) : ℝ := ρ * m2 ψ / a

/-- `Σ = √a ∑ √(1 + sⱼ)` (Theorem C shape). -/
noncomputable def Sigma (ρ a ψ : ℝ) : ℝ :=
  √a * (√(1 + s0 ρ a ψ) + √(1 + s1 ρ a ψ) + √(1 + s2 ρ a ψ))

/-- The Taylor majorant evaluated on the Cardano triple. -/
noncomputable def taylorMajorant (ρ a ψ : ℝ) : ℝ :=
  3 + (s0 ρ a ψ + s1 ρ a ψ + s2 ρ a ψ) / 2
    - (s0 ρ a ψ ^ 2 + s1 ρ a ψ ^ 2 + s2 ρ a ψ ^ 2) / 8
    + (s0 ρ a ψ ^ 3 + s1 ρ a ψ ^ 3 + s2 ρ a ψ ^ 3) / 16

/-- Under `0 ≤ ρ ≤ a`, each `sⱼ ≥ -1` (since `mⱼ ≥ -1`). -/
theorem s_ge_neg_one {ρ a ψ : ℝ} (ha : 0 < a) (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ a) :
    -1 ≤ s0 ρ a ψ ∧ -1 ≤ s1 ρ a ψ ∧ -1 ≤ s2 ρ a ψ := by
  have hden : 0 < a := ha
  have hm (θ : ℝ) : -1 ≤ cos θ := neg_one_le_cos θ
  have hbound (m : ℝ) (hm : -1 ≤ m) : -1 ≤ ρ * m / a := by
    have h1 : -(ρ / a) ≤ ρ * m / a := by
      have : -(ρ) ≤ ρ * m := by nlinarith [hρ0, hm]
      exact (div_le_div_of_nonneg_right this (le_of_lt hden)).trans_eq'
        (by ring)
    have h2 : -1 ≤ -(ρ / a) := by
      rw [neg_le_neg_iff, div_le_one ha]
      exact hρa
    linarith
  refine ⟨hbound (m0 ψ) (by simpa [m0] using hm ψ),
    hbound (m1 ψ) (by simpa [m1] using hm (ψ + 2 * π / 3)),
    hbound (m2 ψ) (by simpa [m2] using hm (ψ + 4 * π / 3))⟩

private theorem sum_scaled (ρ a ψ : ℝ) (_ha : a ≠ 0) :
    s0 ρ a ψ + s1 ρ a ψ + s2 ρ a ψ = 0 := by
  have hm0 := sum_m ψ
  simp only [s0, s1, s2]
  calc
    ρ * m0 ψ / a + ρ * m1 ψ / a + ρ * m2 ψ / a
        = (ρ / a) * (m0 ψ + m1 ψ + m2 ψ) := by ring
    _ = (ρ / a) * 0 := by rw [hm0]
    _ = 0 := by ring

private theorem sum_sq_scaled (ρ a ψ : ℝ) (ha : a ≠ 0) :
    s0 ρ a ψ ^ 2 + s1 ρ a ψ ^ 2 + s2 ρ a ψ ^ 2
      = ρ ^ 2 / a ^ 2 * (3 / 2) := by
  have hm2 := sum_m_sq ψ
  simp only [s0, s1, s2]
  have hfactor (m : ℝ) : (ρ * m / a) ^ 2 = (ρ / a) ^ 2 * m ^ 2 := by
    field_simp [ha]; ring
  rw [hfactor, hfactor, hfactor, ← mul_add, ← mul_add, hm2]
  ring

private theorem sum_cu_scaled (ρ a ψ : ℝ) (ha : a ≠ 0) :
    s0 ρ a ψ ^ 3 + s1 ρ a ψ ^ 3 + s2 ρ a ψ ^ 3
      = ρ ^ 3 / a ^ 3 * ((3 / 4) * cos (3 * ψ)) := by
  have hm3 := sum_m_cube ψ
  simp only [s0, s1, s2]
  have hfactor (m : ℝ) : (ρ * m / a) ^ 3 = (ρ / a) ^ 3 * m ^ 3 := by
    field_simp [ha]; ring
  rw [hfactor, hfactor, hfactor, ← mul_add, ← mul_add, hm3]
  ring

/-- After injecting the three moments, the majorant collapses. -/
theorem moments_combination (ρ a ψ : ℝ) (ha : a ≠ 0) :
    taylorMajorant ρ a ψ
      = 3 - (3 * ρ ^ 2) / (16 * a ^ 2)
          + (3 * ρ ^ 3 * cos (3 * ψ)) / (64 * a ^ 3) := by
  simp only [taylorMajorant]
  rw [sum_scaled ρ a ψ ha, sum_sq_scaled ρ a ψ ha, sum_cu_scaled ρ a ψ ha]
  ring

/-- With `ρ = 2g`, coefficients match the statement of Theorem D. -/
theorem rho_two_g (g a c : ℝ) :
    3 - (3 * (2 * g) ^ 2) / (16 * a ^ 2)
        + (3 * (2 * g) ^ 3 * c) / (64 * a ^ 3)
      = 3 - (3 * g ^ 2) / (4 * a ^ 2) + (3 * g ^ 3 * c) / (8 * a ^ 3) := by
  ring

theorem combination_with_rho (g a ψ : ℝ) (ha : a ≠ 0) :
    taylorMajorant (2 * g) a ψ
      = 3 - (3 * g ^ 2) / (4 * a ^ 2)
          + (3 * g ^ 3 * cos (3 * ψ)) / (8 * a ^ 3) := by
  rw [moments_combination (2 * g) a ψ ha, rho_two_g]

/-- Convenience: `a · √a` is the real cube of the square root (`a^{3/2}`). -/
theorem a_mul_sqrt (a : ℝ) (ha : 0 ≤ a) : a * √a = √a ^ 3 := by
  have hsq : (√a) ^ 2 = a := sq_sqrt ha
  calc
    a * √a = (√a) ^ 2 * √a := by rw [hsq]
    _ = √a ^ 3 := by ring

/-- Termwise: Lemma E applied to one summand. -/
theorem lemma_E_on_s {s : ℝ} (hs : -1 ≤ s) :
    √(1 + s) ≤ 1 + s / 2 - s ^ 2 / 8 + s ^ 3 / 16 :=
  lemma_E hs

/-- Sum of three square roots ≤ Taylor majorant. -/
theorem sum_sqrt_le_majorant {ρ a ψ : ℝ}
    (h0 : -1 ≤ s0 ρ a ψ) (h1 : -1 ≤ s1 ρ a ψ) (h2 : -1 ≤ s2 ρ a ψ) :
    √(1 + s0 ρ a ψ) + √(1 + s1 ρ a ψ) + √(1 + s2 ρ a ψ)
      ≤ taylorMajorant ρ a ψ := by
  have e0 := lemma_E_on_s h0
  have e1 := lemma_E_on_s h1
  have e2 := lemma_E_on_s h2
  simp only [taylorMajorant]
  linarith

/-- Core inequality before collapsing moments. -/
theorem Sigma_le_sqrt_majorant {ρ a ψ : ℝ} (_ha : 0 < a)
    (h0 : -1 ≤ s0 ρ a ψ) (h1 : -1 ≤ s1 ρ a ψ) (h2 : -1 ≤ s2 ρ a ψ) :
    Sigma ρ a ψ ≤ √a * taylorMajorant ρ a ψ := by
  have hsum := sum_sqrt_le_majorant h0 h1 h2
  have hsa : 0 ≤ √a := sqrt_nonneg _
  simp only [Sigma]
  exact mul_le_mul_of_nonneg_left hsum hsa

/-- Theorem D (pre-`ρ = 2g`): moment collapse. -/
theorem Sigma_le_collapsed {ρ a ψ : ℝ} (ha : 0 < a)
    (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ a) :
    Sigma ρ a ψ
      ≤ √a *
          (3 - (3 * ρ ^ 2) / (16 * a ^ 2)
            + (3 * ρ ^ 3 * cos (3 * ψ)) / (64 * a ^ 3)) := by
  obtain ⟨hs0, hs1, hs2⟩ := s_ge_neg_one (ψ := ψ) ha hρ0 hρa
  have h1 := Sigma_le_sqrt_majorant ha hs0 hs1 hs2
  have h2 := moments_combination ρ a ψ ha.ne'
  calc
    Sigma ρ a ψ ≤ √a * taylorMajorant ρ a ψ := h1
    _ = √a *
          (3 - (3 * ρ ^ 2) / (16 * a ^ 2)
            + (3 * ρ ^ 3 * cos (3 * ψ)) / (64 * a ^ 3)) := by rw [h2]

/-- Rewrite `√a * (3 − A/a² + B/a³)` with denominators `a·√a` and `a²·√a`. -/
theorem mul_sqrt_expand (a A B : ℝ) (ha : 0 < a) :
    √a * (3 - A / a ^ 2 + B / a ^ 3)
      = 3 * √a - A / (a * √a) + B / (a ^ 2 * √a) := by
  have ha0 : a ≠ 0 := ha.ne'
  have hs : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
  have hsq : (√a) ^ 2 = a := sq_sqrt (le_of_lt ha)
  have h2 : √a * (A / a ^ 2) = A / (a * √a) := by
    apply Eq.symm
    field_simp [ha0, hs]
    calc
      A * a ^ 2 = A * a * a := by ring
      _ = A * a * (√a) ^ 2 := by rw [hsq]
      _ = √a * A * (a * √a) := by ring
  have h3 : √a * (B / a ^ 3) = B / (a ^ 2 * √a) := by
    apply Eq.symm
    field_simp [ha0, hs]
    calc
      B * a ^ 3 = B * a ^ 2 * a := by ring
      _ = B * a ^ 2 * (√a) ^ 2 := by rw [hsq]
      _ = √a * B * (a ^ 2 * √a) := by ring
  calc
    √a * (3 - A / a ^ 2 + B / a ^ 3)
        = 3 * √a - √a * (A / a ^ 2) + √a * (B / a ^ 3) := by ring
    _ = 3 * √a - A / (a * √a) + B / (a ^ 2 * √a) := by rw [h2, h3]

/-- Theorem D with general `ρ`, radial form. -/
theorem Sigma_le_radial {ρ a ψ : ℝ} (ha : 0 < a)
    (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ a) :
    Sigma ρ a ψ
      ≤ 3 * √a - (3 * ρ ^ 2) / (16 * (a * √a))
          + (3 * ρ ^ 3 * cos (3 * ψ)) / (64 * (a ^ 2 * √a)) := by
  have h := Sigma_le_collapsed (ψ := ψ) ha hρ0 hρa
  have hrew :
      √a *
          (3 - (3 * ρ ^ 2) / (16 * a ^ 2)
            + (3 * ρ ^ 3 * cos (3 * ψ)) / (64 * a ^ 3))
        = 3 * √a - (3 * ρ ^ 2) / (16 * (a * √a))
          + (3 * ρ ^ 3 * cos (3 * ψ)) / (64 * (a ^ 2 * √a)) := by
    have := mul_sqrt_expand a ((3 : ℝ) * ρ ^ 2 / 16)
      ((3 : ℝ) * ρ ^ 3 * cos (3 * ψ) / 64) ha
    convert this using 1 <;> ring
  exact h.trans_eq hrew

/-- Theorem D with `ρ = 2g` (paper statement; `a^{3/2}` written `a·√a`). -/
theorem theorem_D {g a ψ : ℝ} (ha : 0 < a)
    (hg0 : 0 ≤ g) (hga : 2 * g ≤ a) :
    Sigma (2 * g) a ψ
      ≤ 3 * √a - (3 * g ^ 2) / (4 * (a * √a))
          + (3 * g ^ 3 * cos (3 * ψ)) / (8 * (a ^ 2 * √a)) := by
  have hρ0 : 0 ≤ (2 : ℝ) * g := by linarith
  have h := Sigma_le_radial (ψ := ψ) ha hρ0 hga
  have h2 : (3 * (2 * g) ^ 2) / (16 * (a * √a)) = (3 * g ^ 2) / (4 * (a * √a)) := by
    ring
  have h3 :
      (3 * (2 * g) ^ 3 * cos (3 * ψ)) / (64 * (a ^ 2 * √a))
        = (3 * g ^ 3 * cos (3 * ψ)) / (8 * (a ^ 2 * √a)) := by
    ring
  calc
    Sigma (2 * g) a ψ
        ≤ 3 * √a - (3 * (2 * g) ^ 2) / (16 * (a * √a))
          + (3 * (2 * g) ^ 3 * cos (3 * ψ)) / (64 * (a ^ 2 * √a)) := h
    _ = 3 * √a - (3 * g ^ 2) / (4 * (a * √a))
          + (3 * g ^ 3 * cos (3 * ψ)) / (8 * (a ^ 2 * √a)) := by
        rw [h2, h3]

end LeanEhpD3.TheoremD
