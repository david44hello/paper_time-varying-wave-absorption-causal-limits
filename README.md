# Time-Varying Wave Absorption and Broadband Matching Obey Exact Universal Causal Limits

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.03` (December 13, 2026)

## Abstract

Classical broadband wave engineering rests on two linear time-invariant (LTI) causality bounds: Rozanov's absorber limit and the Bode–Fano matching limit. Recent demonstrations showed that temporal modulation surpasses both limits for synchronized pulses, leaving open what universal causal laws govern arbitrary linear time-varying (LTV) devices. Here we establish a unified operator-theoretic and physical-storage theory across electromagnetics, acoustics, and circuits. First, input-dependent spectral-ratio Rozanov metrics diverge arbitrarily above the static limit at *every* arrival phase even for passive cavities with vanishing reflected-energy difference. Second, universal periodic and aperiodic LTV-to-LTI domination follows from terminal storage alone, yielding the exact water-filling pulse-energy floor for unknown arrivals. Third, for any causal passive LTV two-port matching an $RC$ load on $[0,T]$, we characterize the exact $\ell^1$-closure of attainable squared singular values ($\sum_j -\ln(1-p_j) \le 2T/(RC)$) and prove finite-window Bode–Fano bounds; within the single-capacitor switched-transformer architecture, we solve the bounded-coupling bang-bang optimum and $K=1/(RC)$ transition, and we construct a pumped slab with contractive carrier reflection yet non-passive sideband power.

## Files

- `causal_limits_S018_v1.03_bfc8ab2e.pdf` — Preprint PDF (`26` pages, `v1.03`)
- `causal_limits_S018_v1.03.tex` — LaTeX source (`v1.03`)
- `temporal-wave-replay-v1.tar.gz` — Self-contained reproducibility archive for the 256-bit ball enclosures, phase-grid checks, singular-value bounds, and idealized circuit/slab benchmarks
- `temporal/` — Unpacked reproducibility suite (`replay.py`, `bounds.py`, `phase_grid.py`, `gram.py`, `active.py`, `numerical.py`, `models.py`, `crosscheck.py`, `SHA256SUMS`, and `reference/`)

## Reproducing the Numerical & Ball-Arithmetic Checks

```bash
cd temporal
sha256sum -c SHA256SUMS
python3 replay.py --test --out smoke
python3 replay.py --jobs 6 --out reproduced
```

See `temporal/README.md` for details on the six CPU reference checks and the optional PyTorch/CUDA cross-check. The analytical proofs in the paper do not depend on any finite calculation in this archive.

## Rights

All rights reserved.
