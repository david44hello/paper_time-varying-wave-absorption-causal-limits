# Exact variational water-filling minimum, unique positive level, and contraction and real-part slope of the explicit reflection formula

The [single compared theorem](RegistryChallenge.lean) proves the variational water-filling minimum, uniqueness of the positive level `λ > 0`, admissibility and exact attainment at `g* = waterFillAtten W λ`, and the right-half-plane magnitude bound `‖outerSchur g s‖ ≤ 1` (`Re s > 0`) and positive real-axis slope limit `((outerSchur g σ).re + 1) / σ → 2 τ` (`σ → 0⁺`) of the explicit reflection formula in [Section 4, Theorem 4.1](https://doi.org/10.5281/zenodo.25172408) (Eqs. (4.1)–(4.3)).

The [proof](RegistrySolution.lean) imports only Mathlib. The [guide](WHAT_TO_READ.md) explains the variational and complex-integral arguments and lists the [13 separate supporting declarations](CLAIM_MAP.tsv). The comparison excludes holomorphy and outerness of `outerSchur` on `Re s > 0`, almost-everywhere boundary modulus limits `|r(iu)| = e^{-g*(u)}`, identifying `W` with `(1/π)|f̂(u)|²`, positive-realness of `Y(s) - 1/(τ s)` via the Cayley transform and Herglotz atom decomposition, physical LTV-to-LTI unknown-arrival domination and shunt realization (Section 3), and Sections 2 and 5–7.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate placeholder warning; the solution and supporting library compile with zero warnings and zero open proofs. The command checks axiom dependencies for 14 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` here to compare the proof against the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
