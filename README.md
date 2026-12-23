# Time-Varying Wave Absorption and Broadband Matching Obey Exact Universal Causal Limits

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/FEARA.UMNZL  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25551205  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25172408  
**Preprint (Hexagon):** https://hexagonmath.org/2612.01883

## Abstract

Classical broadband wave engineering rests on two linear time-invariant (LTI) causality bounds: Rozanov's absorber limit and the Bode–Fano matching limit. Recent demonstrations showed that temporal modulation surpasses both limits for synchronized pulses, leaving open what universal causal laws govern arbitrary linear time-varying (LTV) devices. Here we establish a unified operator-theoretic and physical-storage theory across electromagnetics, acoustics, and circuits. First, input-dependent spectral-ratio Rozanov metrics diverge arbitrarily above the static limit at *every* arrival phase even for passive cavities with vanishing reflected-energy difference. Second, universal periodic and aperiodic LTV-to-LTI domination follows from terminal storage alone, yielding the exact water-filling pulse-energy floor for unknown arrivals. Third, for any causal passive LTV two-port matching an RC load on [0, T], we characterize the exact l^1-closure of attainable squared singular values (sum_j -ln(1 - p_j) <= 2T/(RC)) and prove finite-window Bode–Fano bounds; within the single-capacitor switched-transformer architecture, we solve the bounded-coupling bang-bang optimum and K = 1/(RC) transition, and we construct a pumped slab with contractive carrier reflection yet non-passive sideband power.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_time-varying-wave-absorption-causal-limits/tree/v2.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000328&version=1 ). The one checked statement (the core of Theorem 4.1 for every measurable spectrum with finite positive integral: the unique level in Equation 4.2, the sharp bound in Equation 4.1 with its minimizer, and a holomorphic reflection function, Equation 4.3, without zeros and at most 1 in absolute value, with its slope at zero and, where the spectrum is continuous, the boundary limit of its absolute value) is proved unconditionally using only Lean's three standard axioms. The physical part of Theorem 4.1, the other theorems, and the propositions and corollaries are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in `lean/CLAIM_MAP.tsv` at tag `v2.02`.

## Files

- `time_varying_wave_absorption_causal_limits_v4.pdf` — preprint PDF (`v4`, 26 pages).
- `time_varying_wave_absorption_causal_limits_v4.tex` — LaTeX source (`v4`).
- `causal_limits_S018_v1.03_bfc8ab2e.pdf` — First-version preprint PDF (`26` pages, `v1.03`, also preserved at tag `v1.03`)
- `causal_limits_S018_v1.03.tex` — First-version LaTeX source (`v1.03`)
- `temporal-wave-replay-v1.tar.gz` — Self-contained reproducibility archive for the 256-bit ball enclosures, phase-grid checks, singular-value bounds, and idealized circuit/slab benchmarks
- `temporal/` — Unpacked reproducibility suite (`replay.py`, `bounds.py`, `phase_grid.py`, `gram.py`, `active.py`, `numerical.py`, `models.py`, `crosscheck.py`, `SHA256SUMS`, and `reference/`)
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files

## Reproducing the Numerical & Ball-Arithmetic Checks

```bash
cd temporal
sha256sum -c SHA256SUMS
python3 replay.py --test --out smoke
python3 replay.py --jobs 6 --out reproduced
```

See `temporal/README.md` for details on the six CPU reference checks and the optional PyTorch/CUDA cross-check. The analytical proofs in the paper do not depend on any finite calculation in this archive.

## Rights

© 2026 Dave Goel. All rights reserved for the paper, its LaTeX source, and the reproducibility suite on `main`. The Lean 4 code at tags `v2.01` and `v2.02` is licensed under the Apache License 2.0 (see `LICENSE` at those tags).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (21 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 14:06:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:11:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
