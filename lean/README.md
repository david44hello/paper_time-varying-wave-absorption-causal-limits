# Exact broadband water-filling infimum, holomorphic outer Schur realization, and Poisson boundary attenuation convergence

The [single compared theorem](RegistryChallenge.lean) proves the exact variational water-filling minimum, uniqueness of the positive level `lam > 0`, holomorphy (`DifferentiableOn ℂ`), nonvanishing outerness (`r s ≠ 0`), contractivity (`‖r s‖ ≤ 1`) on `Re s > 0`, exact real-axis slope `2 * τ`, pointwise Poisson-kernel boundary attenuation realization `‖r(σ + iω)‖ → exp(-g(ω))` (and `W(ω) ‖r*(σ + iω)‖^2 → min(W(ω), lam / ω^2)`) at every continuity point `ω > 0`, and dominated-convergence attainment of the global variational reflected-energy infimum for every a.e.-continuous `W`, formalizing [Section 4, Theorem 4.1, Eqs. (4.1)–(4.3)](https://doi.org/10.5281/zenodo.25172408) ([Hexagon](https://hexagonmath.org/2612.01883)) in Lean `v4.35.0`.

The [statement](RegistryChallenge.lean) imports only Mathlib and uses zero custom definitions, zero custom interface structures, and zero custom axioms. The [proof](RegistrySolution.lean) imports Mathlib together with the unconditional modules `WaterFilling.Core` and `WaterFilling.HolomorphicBoundary` (with zero conditional interfaces). The [guide](WHAT_TO_READ.md) explains the proofs and kernel-replay checks, and lists the [7 mapped declarations](CLAIM_MAP.tsv). Identifying `W` with `(1/π)|f̂(u)|^2` for `f ∈ L^2(ℝ)`, Cayley/Herglotz positive-realness of `Y(s) - 1/(τ s)`, physical LTV-to-LTI unknown-arrival domination and shunt realization (Section 3), and Sections 2 and 5–7 remain outside the comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and component library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 7 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
