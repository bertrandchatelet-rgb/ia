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
| [`lean_ehp_d3/`](lean_ehp_d3/) | Lean 4 / Mathlib formalization (`LeanEhpD3`, modules `DeltaRoute2*`) |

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

- **Analytic document** (`proof_d3_en.md`): retained chain for the
  **critical-on-$E$ family** (Parts II–VII), **conditional** on the **cited**
  domain reduction (Eremenko–Hayman; Tao Prop. 1.2). Read the opening section
  “Status of this document” first.
- **Lean formalization** (updated 2026-08-24): the full chain is now
  machine-checked — Route 1 ($\varepsilon\in(0,1/5]$) **and** Route 2
  ($\varepsilon\in(1/5,1/2]$, chord) — via the EHP3 wrapper project
  (`lake build EHP3` green, **zero** `sorry`/`admit`), closing the bounds
  $I\le U$, $U<\Delta$ and the geometric bridge. The final theorem is
  `EHP3.ehp_degree_three`, for **all** monic cubics, with the single cited
  hypothesis `DomainReductionD3` (Eremenko–Hayman / Tao Prop. 1.2).

See Appendices A–C of `proof_d3_en.md` for scripts, Lean commands, and the
precise claim language. The session log is archived in the working directory
(`maths/logs-lean*.md`).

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
```

Full wrapper build (includes the library above plus `ehp_degree_three`):

```bash
cd lean_ehp_d3/../..  # maths/leminiscates/lean/EHP3 in the working copy
lake build EHP3
```

Do **not** commit the Lean build cache `.lake/` (rebuildable locally).

## Correct claim after a green Lean build

> Lean 4 verifies the Route-1 **and** Route-2 formalization, including
> `EHP3.ehp_degree_three` (`lake build EHP3` green, no `sorry`).
> The only remaining external hypothesis is the **cited** domain reduction
> `DomainReductionD3` (Eremenko–Hayman / Tao Prop. 1.2) — everything else
> in the retained chain is machine-checked.

## License / citation

If you reuse this material, please cite the author **Bertrand Chatelet** and
this repository path.
