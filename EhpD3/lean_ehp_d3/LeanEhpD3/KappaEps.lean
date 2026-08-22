import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic normalisation κ² = ε(1−ε)

From `proof_d3_en.md` Lemma 0 / normalisation:
with `β₀² = 1 − 4κ²` and `ε = (1−β₀)/2`, one has `κ² = ε(1−ε)`.
-/

namespace LeanEhpD3.KappaEps

structure NormParams where
  β : Int
  k : Int
  e : Int
  hβ : β ^ 2 + 4 * k = 1
  he : 2 * e = 1 - β

/-- From `2e = 1−β` one gets `β = 1−2e`. -/
theorem beta_eq (p : NormParams) : p.β = 1 - 2 * p.e := by
  linarith [p.he]

/-- Algebraic identity: `k = e(1-e)`. -/
theorem k_eq_e_mul_one_sub_e (p : NormParams) :
    p.k = p.e * (1 - p.e) := by
  have hβ' : p.β = 1 - 2 * p.e := beta_eq p
  have h := p.hβ
  rw [hβ'] at h
  have hexp : (1 - 2 * p.e) ^ 2 = 1 - 4 * p.e + 4 * p.e ^ 2 := by ring
  rw [hexp] at h
  linarith

end LeanEhpD3.KappaEps
