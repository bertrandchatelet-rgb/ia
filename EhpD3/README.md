# Erdős–Herzog–Piranian conjecture — degree 3

**Author of the analytic proof:** Bertrand Chatelet

This directory collects the retained demonstrative chain for the
**Erdős–Herzog–Piranian (EHP) lemniscate conjecture in degree $d=3$**,
together with a posteriori Python checks and a Lean 4 formalization.

**Repository path:**
[https://github.com/bertrandchatelet-rgb/ia/tree/main/EhpD3](https://github.com/bertrandchatelet-rgb/ia/tree/main/EhpD3)

## Contents

| Path | Description |
|------|-------------|
| [`proof_d3_en.md`](proof_d3_en.md) | Self-contained English write-up of the retained analytic chain |
| [`python/`](python/) | A posteriori numerical/symbolic scripts (not part of the logical proof) |
| [`lean_ehp_d3/`](lean_ehp_d3/) | Lean 4 / Mathlib formalization (`LeanEhpD3`, interface `Conjecture.lean`) |

## Statement (sketch)

For a monic polynomial $p\in\mathbb{C}[z]$ of degree $d$,

$$
E(p)=\{z\in\mathbb{C}:|p(z)|=1\},
$$

and $\ell(E(p))$ its Euclidean length. The EHP conjecture asserts

$$
\ell\bigl(E(p)\bigr)\le\ell\bigl(E(z^d-1)\bigr),
$$

with equality (up to rotation/translation) only for $p(z)=z^d-1$.

This project treats **$d=3$**. Write $L_0:=\ell(E(z^3-1))$.

## What is proved here

- **Analytic document** (`proof_d3_en.md`): the retained chain for the
  **critical-on-$E$ family**, modulo the **cited** domain reduction
  (Eremenko–Hayman; Tao, Prop. 1.2).
- **Lean formalization**: the Route-1 / family chart comparison and related
  integrals are machine-checked (`lake build LeanEhpD3`, no `sorry`).
  The global statement for *all* monic cubics remains conditional on the
  named hypothesis `DomainReductionD3` in Lean (same Part I citation).

See Appendix B of `proof_d3_en.md` for verification commands and precise
restrictions.

## Quick start

### Read the proof

Open [`proof_d3_en.md`](proof_d3_en.md).

### Python checks (optional, outside the logical chain)

```bash
cd python
python check_constantes.py
python check_quadratures.py
python check_V123.py
python lemniscates_d3_kappa_Qsup.py
python lemniscates_d3_kappa_master_check.py
```

Dependencies: `numpy`, `scipy`, `mpmath`, and (for `check_V123.py`) `sympy`.

### Lean verification

Requires [elan](https://github.com/leanprover/elan) / Lean 4:

```bash
cd lean_ehp_d3
export PATH="$HOME/.elan/bin:$PATH"
lake build LeanEhpD3
grep -RInE '\b(sorry|admit)\b' --include='*.lean' --exclude-dir=.lake .
# optional checklist:
bash scripts/verify_ehp_d3_lean.sh
```

Do **not** commit the Lean build cache `.lake/` (rebuildable locally).

## Correct claim after a green Lean build

> Lean 4 verifies the formalization of the critical-on-$E$ / Route-1 chain
> (`lake build LeanEhpD3` green, no `sorry`). The global EHP $d=3$ theorem
> for all monic cubics remains conditional on the cited axiom
> `DomainReductionD3`.

## License / citation

If you reuse this material, please cite the author **Bertrand Chatelet** and
this repository path.
