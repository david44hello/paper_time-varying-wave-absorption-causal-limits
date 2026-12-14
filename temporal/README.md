# Temporal wave and circuit bounds. Reproduction package
## version 1.00 - December 2026. Six CPU checks and optional accelerator cross-checks for the analytical results.

## Run from this directory

Tested on Linux with Python 3.14.4, NumPy 2.3.5, SciPy 1.16.3 and python-flint 0.9.0. No network or external data are needed after those dependencies are present. Leave assertions enabled. Use a fresh output directory for a new comparison.

```sh
sha256sum -c SHA256SUMS
python3 replay.py --test --out smoke
python3 replay.py --jobs 6 --out reproduced
```

With one worker the same checks run serially. The last command rebuilds and compares every record in the six JSON files under reference. A mismatch raises an exception. The program uses one BLAS thread per worker. Static models have a flat response across the phase grid, so no particular maximizing index is meaningful. Comparisons therefore omit those indices. Cross-platform floating-point comparisons allow absolute and relative differences of 2e-8. The tighter analytic ball checks in the code use 256 bits. Their saved enclosures include decimal rounding. The phase grid uses rounded quadrature inputs and allows 1e-8 differences across numerical library builds. A radius is an arithmetic enclosure for a specified expression. It does not account for frequency truncation, mesh error or differences from an experimental device.

## What each calculation tests

### bounds.py

The 35 optima use α=1 and T=3, seven coupling ceilings and the first five singular modes. In the notation of the paper, transforming w to 2w−(1+K) reduces each on-time integral to the primitive of 1/(y²+4K/p−(1+K)²). Two signs of the discriminant give an arctangent or a real logarithm. The bracket uses 145 bisections with verified signs. For K below one, the initial upper bracket is the mismatch ceiling. Each answer is compared with the unrestricted limit. The matched shunt control has rational outer reflection −1/(1+2τs), so its residual admittance is identically one. Two such channels give the polarization check. The shifted single-channel block with frequencies −1,0,1 demonstrates a determinant strictly smaller than one at the common origin.

The flat-pulse multiplier is computed for the theoretical parameters of [Ciabattoni et al.](https://doi.org/10.1126/sciadv.ads7407), Supplementary Table S1, with time in ns. With edge u₀ in the interior of the pulse band, the log budget up to the upper edge b is 1/u₀−(1+log(b/u₀))/b. The reflected-energy fraction for lower edge a is (2u₀−a−u₀²/b)/(b−a). This is the flat-spectrum special case of their variational problem. For the Gaussian passive comparison in numerical.py, frequency is in GHz and the equivalent budget is 2π²τ in those units. Numerical Gaussian integrals are cut off at 3 GHz.

### phase_grid.py

This evaluates the *filled-band* example at δ=.001 and .0003, using 512 equally spaced phases, both quadrature orders 48 and 96, and the exact harmonic row of the passive sheet. The mesh splits at all changes of the pulse prescription and grades the interior geometrically. The input nodes and weights of each Gauss–Legendre rule are binary64 values converted to balls. The reported scores are normalized by π²/2. The label static_carrier denotes the phase-independent carrier of the modulated device. Minimum and maximum are sampled values. Only the analytical inequality gives an all-phase guarantee. No numerical maximization establishes a continuous optimum.

### Explicit estimates for the separate full-spectrum example in bounds.py

The following conservative constants specify how the big-O proof translates to the reported full-spectrum bounds. Use 0<δ≤10⁻⁴, g=.02, b=.01, a=.8, B(u)=1/(1+u²) and k=bπ/(2a(1+g)). Choose smooth transitions with total width at most 8δ² as measured in the low band. Choose the finite time cutoff so the Fourier error and first two derivatives are bounded by δ³B. Use the translated reference when translating the test pulse.

The non-mirror path sum relative to B is at most 2Σ(n+1)²(.03)^n for n≥1, below .27. For u<1/4 an extra factor |E|≤πu/2 applies to that bound. For u≤2δ all paths of positive order containing two even sites contribute at most 4(.03/.97)(π/2)²u² < .306u². The single-even term has coefficient −bEO/(1+gO), differing from −ibπu/[2(1+g)] by at most .051u², using |EO−iπu/2|≤π²u²/2. On the low band outside transitions, replacing the shifted pair by its cosine costs at most .04u² in the output by |B'|≤1. The cutoff error in the shifted values is at most 2δ³. Dividing by |X|≥ku−δ³ and accounting for the mirror phase and low-input cutoff gives a quotient within 50u of −(1+a cos). The same estimates on the transition strips bound the quotient modulus between 1−a−50u and 1+a+50u. Thus the upper log error outside strips is at most 250u, and on strips the log cost relative to the comparison is at most 3. For u<δ the bracket is real at zero with derivative of modulus at most 2.01 and the linear perturbation of the mirror is imaginary, giving log modulus ≤3u². On (2δ,1/4) use log modulus ≤u and above 1/4 use log modulus ≤log(1.3). These give the integrated error subtracted in all_phase. The two-sided squared distance from B before cutoff is ≤18δ, versus reference energy π/2 in frequency units. For relative input distance r the reflected-energy change in reference energy units is ≤2r+r² by contraction. This certifies bounds for pulses whose cutoff satisfies the stated accuracy. It does not specify a universal duration.

### gram.py

The exact total log budget is evaluated using the rank-one determinant identity. Its zone value uses Ω=2π/T, for which the full modulated Fourier basis is complete. Rectangular pulse tests use the exact integral of the scalar propagator on each cell and orthonormal input and output bins. Columns of unexcited inputs are removed before the eigenvalue calculation. The reported compressed powers are lower bounds for the corresponding continuous powers. The switched witness uses three orthogonal normalized rising input exponentials and three disjoint release exponentials. The excess total log budget over the compressed list bounds the unaccounted sum of squared singular values, because the derivative of −log(1−p) is at least one. For a constant real input on [0,3], the regularized trajectory in the prescribed-pulse proof has squared-state deficit at most 2ε²exp(−2t). The reported relative energy bound uses the tighter direct formula z=(1−exp(−2t))/(2Z), which gives output power deficit at most 2ε²exp(−2t), with ε=10⁻⁴.

### active.py and numerical.py

The circuit uses charge and flux, C=1+.6 cos(2t), L=1, G=.01. With order N the projected capacitance is inverted on 2N+1 harmonics. The voltage output matrix and charge input matrix in the reflected transfer −1+Cₒ(sI−A)⁻¹Bᵢ give the zero matrix A+BᵢCₒ. Complex ball eigenvalue enclosures check stability and the number of open-right-half-plane zeros for each rational section. The full signed integral divided by π follows from the paired-root expression (Σ_poles |Re(1/p)|−Σ_zeros |Re(1/z)|)/2. The saved residual is the algebraic difference from the DC-slope formula including zeros. Separately, numerical.py integrates the positive and negative parts by floating-point quadrature. The latter residual can vary across library builds. Neither calculation certifies an infinite sideband limit. The physical-time slab calculation differentiates the transfer exponential with a Fréchet derivative. Exact carrier and sideband controls apply to the matched time warp. The permeability-only sweep is numerical.

### models.py

These are idealized model calculations. They use no measured waveforms, unknown parasitics or inferred switch response. Frequencies are in GHz, time in ns, c=.299792458 m/ns and vacuum impedance 376.730313668 ohm. In each frequency ladder the dimensionless voltage matrix is I+G+i diag(ω)C−i Y cot(ωnd/c), with normalized G and C, relative line admittance Y and refractive index n. The reflected field is the solved sheet voltage minus the excitation. All signed frequencies in the truncation count towards power. An arrival multiplies input k by exp(2πikj/128). Net removal equals one minus the reflected fraction. The reported pump variable is ohmic fraction minus net removal. Its sign matters for time-varying capacitance.

1. Ciabattoni et al. use a genuine energy metric in their Eq. 5. The theoretical square wave here takes .0556 and .0003 S with 50% duty, high for positive cosine, at 40 MHz, capacitance 47 pF, d=.6 m and both media εᵣ=9.2678, μᵣ=.1632. The magnitude is flat from 8 to 80 MHz. The default positive-frequency phase is zero. A separate control uses π/2. For a free constant phase θ on positive frequencies, the negative phase is −θ. Exact minimization of the sinusoidal cross term gives the best θ for each sampled arrival. Quadrature splits at the band jumps. Depth zero is the mean conductance.
2. [Wang et al.](https://arxiv.org/html/2611.38686v1) supply Fig. 2(c) parameters and the Eq. 10 pulse. We use 4 mm, εᵣ=4.4, R=300 ohm, C₀=8 pF, modulation at 146 MHz and a 1 GHz carrier with width .85 ns and delay 30 ns. The reported score is the signed log integral over .5–1.5 GHz divided by thickness, with wavelength weighting. The efficiency at its largest sampled value can be lower than for a static device. Net removal in this modulated circuit includes energy exchange with the drive.

## Optional accelerator check

With PyTorch and a CUDA device, a separate cross-check uses the same model specification, a direct characteristic time simulation of the weakly modulated passive example and a seeded projected search. It is independent of the CPU reference comparison and writes its own JSON. A CPU smoke run with PyTorch is available using the second command. Check the success field before relying on a result.

```sh
python3 crosscheck.py --device cuda --out accelerated
python3 crosscheck.py --device cpu --test --out quick
```

The Courant-one vacuum update eliminates the interior grid by a half-period shift, imposes a zero history and iterates the passive entrance condition through twelve round trips. The delayed coefficient is ≤.015. It checks incident, reflected, dissipated and remaining line energy on the same grid. The full-spectrum pulse is represented by a discrete Fourier grid without smoothing the quadrature transitions, so this diagnostic is separate from the continuous full-spectrum proof. The projected search uses exact rectangular cell averages and maximizes the third squared singular value of that compression. It need not attain the continuous optimum. The discrete Fourier diagonal and full matrix in this cross-check use finite bins. Only the analytic identity yields the full continuous zone integral.
