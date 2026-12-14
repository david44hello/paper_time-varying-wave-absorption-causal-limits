-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace CausalLimits

/-!
# Core Definitions for Universal Causal Limits of Time-Varying Wave Absorption and Matching

Shared mathematical definitions, exact closed-form kernels, spectral quantities, and
structured data records used across the twelve formal theorems on time-varying wave
absorption, terminal-storage LTI domination, water-filling pulse-energy floors,
finite-horizon passive LTV broadband matching, bounded-coupling bang-bang control,
finite-time Fredholm determinants, rational carrier waterbed identities, and
exactly solvable pumped Maxwell media.
-/

/-! ## Section 2: Passive Delay-Cavity Floquet Model & Spectral-Ratio Constructions -/

/-- Principal square root of a complex number with nonnegative real part, given by the
explicit real-and-imaginary formula `Re = sqrt((‖z‖ + z.re)/2)`. -/
noncomputable def principalSqrt (z : ℂ) : ℂ :=
  ⟨Real.sqrt ((‖z‖ + z.re) / 2),
    (if 0 ≤ z.im then 1 else -1) * Real.sqrt ((‖z‖ - z.re) / 2)⟩

/-- Even-parity cavity delay multiplier `E(u) = (1 - exp(-i π u)) / 2`. -/
noncomputable def cavityE (u : ℝ) : ℂ :=
  (1 - Complex.exp (-(Complex.I * ↑(Real.pi * u)))) / 2

/-- Odd-parity cavity delay multiplier `O(u) = (1 + exp(-i π u)) / 2`. -/
noncomputable def cavityO (u : ℝ) : ℂ :=
  (1 + Complex.exp (-(Complex.I * ↑(Real.pi * u)))) / 2

/-- Auxiliary quadratic coefficient `P(u) = 2 + E(u) O(u)` for the `g = 1` cavity. -/
noncomputable def floquetP (u : ℝ) : ℂ :=
  2 + cavityE u * cavityO u

/-- Auxiliary modulation coefficient `Q(b, u) = b^2 E(u) O(u)`. -/
noncomputable def floquetQ (b u : ℝ) : ℂ :=
  (b : ℂ) ^ 2 * (cavityE u * cavityO u)

/-- Principal square root `A(u) = sqrt(P(u))`. -/
noncomputable def floquetA (u : ℝ) : ℂ :=
  principalSqrt (floquetP u)

/-- Principal square root `B(b, u) = sqrt(P(u) - Q(b, u))`. -/
noncomputable def floquetB (b u : ℝ) : ℂ :=
  principalSqrt (floquetP u - floquetQ b u)

/-- Closed-form carrier Floquet reflection coefficient `H_0(u)` for the `g = 1` cavity. -/
noncomputable def floquetH0 (b u : ℝ) : ℂ :=
  2 * cavityE u * (1 + cavityO u) / (floquetA u * floquetB b u) - 1

/-- Closed-form first-sideband Floquet reflection coefficient `H_{±1}(u)`. -/
noncomputable def floquetH1 (b u : ℝ) : ℂ :=
  -(2 * (b : ℂ) * cavityE u * cavityO u) / (floquetB b u * (floquetA u + floquetB b u))

/-- Closed-form second-sideband Floquet reflection coefficient `H_{±2}(u)`. -/
noncomputable def floquetH2 (b u : ℝ) : ℂ :=
  (floquetH0 b u + 1) * (floquetA u - floquetB b u) / (floquetA u + floquetB b u)

/-- Indexed Floquet reflection transfer coefficient `H_j(u)` for `j ∈ {-2, -1, 0, 1, 2}`. -/
noncomputable def floquetH (b : ℝ) (j : ℤ) (u : ℝ) : ℂ :=
  if j = 0 then floquetH0 b u
  else if j = 1 ∨ j = -1 then floquetH1 b u
  else if j = 2 ∨ j = -2 then floquetH2 b u
  else 0

/-- Four-quadrature discrete phase step `β_δ(u) = ⌊8(1 - δ/u)⌋ * (π / 2)` on `(δ, 2δ)`. -/
noncomputable def filledBandBeta (δ u : ℝ) : ℝ :=
  ((Int.floor (8 * (1 - δ / u)) : ℤ) : ℝ) * (Real.pi / 2)

/-- Positive-frequency filled-band pulse spectrum on `[δ, 1 + 2δ]` for `g = 1, b = a = 4/5`. -/
noncomputable def filledBandXPos (δ u : ℝ) : ℂ :=
  if δ < u ∧ u < 2 * δ then
    2 * floquetH1 (4 / 5) u / ((4 / 5 : ℂ) * floquetH0 (4 / 5) u)
  else if 1 - 2 * δ < u ∧ u < 1 - δ then
    Complex.exp (Complex.I * ↑(filledBandBeta δ (1 - u)))
  else if 1 + δ < u ∧ u < 1 + 2 * δ then
    Complex.exp (Complex.I * ↑(filledBandBeta δ (u - 1)))
  else if δ ≤ u ∧ u ≤ 1 + 2 * δ then
    1
  else
    0

/-- Real-symmetric (Hermitian) filled-band pulse spectrum `X_δ(-u) = conj(X_δ(u))`. -/
noncomputable def filledBandX (δ u : ℝ) : ℂ :=
  if 0 ≤ u then filledBandXPos δ u else starRingEnd ℂ (filledBandXPos δ (-u))

/-- Input-dependent effective reflection ratio `Γ_eff(u; φ) = Y_φ(u) / X_φ(u)` for the
filled-band spectrum (summing all occupied ladder shifts `j ∈ {-2, -1, 0, 1}`). -/
noncomputable def filledBandGammaEff (δ φ u : ℝ) : ℂ :=
  (∑ j ∈ ({-2, -1, 0, 1} : Finset ℤ),
    floquetH (4 / 5) j u * Complex.exp (Complex.I * ↑((j : ℝ) * φ)) *
      filledBandX δ (u + (j : ℝ))) / filledBandX δ u

/-- Lorentzian reference envelope `B(u) = (1 + u^2)⁻¹`. -/
noncomputable def lorentzianB (u : ℝ) : ℝ :=
  (1 + u ^ 2)⁻¹

/-- Explicit conservative lower-bound functional for the full-wavelength divergence
construction (`a = 4/5`, `0 < δ ≤ 10⁻⁴`). -/
noncomputable def appendixALowerBound (δ : ℝ) : ℝ :=
  -Real.log (1 - (4 / 5 : ℝ) ^ 2 / 2) / (4 * δ) -
    (250 * Real.log 2 + 24 + 3 * δ + Real.log (1 / (8 * δ)) + 4 * Real.log (13 / 10))

/-- Typed record capturing the four-region conservative pointwise and integrability
properties of a nowhere-zero full-wavelength effective reflection ratio `Γ_eff(u; φ)`
at scale `δ ∈ (0, 10⁻⁴]` with transition strips `strips ⊆ [δ, 2δ]`. -/
structure FullWavelengthPulseData (δ : ℝ) where
  gammaEff : ℝ → ℝ → ℂ
  strips : Set ℝ
  strips_measurable : MeasurableSet strips
  strips_subset : strips ⊆ Set.Icc δ (2 * δ)
  strips_measure : ∫ u in strips, (1 : ℝ) / u ^ 2 ≤ 8
  gamma_ne_zero : ∀ φ u, 0 < u → gammaEff φ u ≠ 0
  gamma_integrable : ∀ φ,
    MeasureTheory.IntegrableOn
      (fun u => Real.log (1 / ‖gammaEff φ u‖) / u ^ 2) (Set.Ioi 0)
  subband_bound : ∀ φ u, u ∈ Set.Ioo 0 δ →
    Real.log ‖gammaEff φ u‖ ≤ 3 * u ^ 2
  mainband_outside_strips : ∀ φ u, u ∈ Set.Ioo δ (2 * δ) → u ∉ strips →
    Real.log ‖gammaEff φ u‖ -
      Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| ≤ 250 * u
  mainband_on_strips : ∀ φ u, u ∈ Set.Ioo δ (2 * δ) → u ∈ strips →
    Real.log ‖gammaEff φ u‖ -
      Real.log |1 + (4 / 5 : ℝ) * Real.cos (φ + filledBandBeta δ u)| ≤ 3
  midband_bound : ∀ φ u, u ∈ Set.Ioo (2 * δ) (1 / 4) →
    Real.log ‖gammaEff φ u‖ ≤ u
  highband_bound : ∀ φ u, (1 / 4 : ℝ) ≤ u →
    Real.log ‖gammaEff φ u‖ ≤ Real.log (13 / 10)

/-! ## Section 4: Water-Filling Allocation & Outer Schur Function -/

/-- Optimal water-filling log-attenuation `g*(u) = max(0, ln(u^2 W(u) / λ)) / 2`. -/
noncomputable def waterFillAtten (W : ℝ → ℝ) (lam u : ℝ) : ℝ :=
  max 0 (Real.log (u ^ 2 * W u / lam)) / 2

/-- Water-filling Rozanov budget functional `Φ_W(λ) = ∫_0^∞ g*(u) / u^2 du`. -/
noncomputable def waterFillBudget (W : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), waterFillAtten W lam u / u ^ 2

/-- Explicit outer Schur reflection function `r(s) = -exp(-(2/π) ∫_0^∞ s g(u)/(s^2+u^2) du)`
on the open right half-plane `Re s > 0`. -/
noncomputable def outerSchur (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  -Complex.exp (-(2 / (Real.pi : ℂ)) *
    ∫ u in Set.Ioi (0 : ℝ), (s * (g u : ℂ)) / (s ^ 2 + (u : ℂ) ^ 2))

/-! ## Section 6: Bounded-Coupling Prüfer Quadratic, Transit Times, & Fredholm Determinant -/

/-- Projective Prüfer quadratic `D(w) = α w^2 - (α + K) w + K / p`. -/
noncomputable def pruferQuad (α K p w : ℝ) : ℝ :=
  α * w ^ 2 - (α + K) * w + K / p

/-- Critical attainable squared-singular-value ceiling: `4 α K / (α + K)^2` for
weak coupling `K < α`, and `1` for strong coupling `K ≥ α`. -/
noncomputable def pCrit (α K : ℝ) : ℝ :=
  if K < α then 4 * α * K / (α + K) ^ 2 else 1

/-- Positive ON-leg transit time `t_+(p) = ∫_0^{1/p} dw / (2 D(w))`. -/
noncomputable def transitPlus (α K p : ℝ) : ℝ :=
  ∫ w in (0 : ℝ)..(1 / p), 1 / (2 * pruferQuad α K p w)

/-- Negative ON-leg transit time `t_-(p) = ∫_{-∞}^0 dw / (2 D(w))`. -/
noncomputable def transitMinus (α K p : ℝ) : ℝ :=
  ∫ w in Set.Iic (0 : ℝ), 1 / (2 * pruferQuad α K p w)

/-- Isolated OFF-leg release time `t_0(p) = -ln(1 - p) / (2 α)`. -/
noncomputable def transitZero (α p : ℝ) : ℝ :=
  -Real.log (1 - p) / (2 * α)

/-- Total bang-bang horizon function `T_n(p) = n (t_+(p) + t_0(p)) + (n - 1) t_-(p)`. -/
noncomputable def bangBangTime (α K : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * (transitPlus α K p + transitZero α p) + ((n : ℝ) - 1) * transitMinus α K p

/-- Exact finite-time Fredholm determinant functional
`det(I - F F^*) = exp(-2 α T) (1 + 2 α ∫_0^T exp(2 ∫_0^t (α - κ(u)) du) dt)`. -/
noncomputable def fredholmDet (α T : ℝ) (κ : ℝ → ℝ) : ℝ :=
  Real.exp (-(2 * α * T)) *
    (1 + 2 * α * ∫ t in (0 : ℝ)..T, Real.exp (2 * ∫ u in (0 : ℝ)..t, (α - κ u)))

/-- Total logarithmic matching budget `-ln det(I - F F^*)`. -/
noncomputable def fredholmLogBudget (α T : ℝ) (κ : ℝ → ℝ) : ℝ :=
  -Real.log (fredholmDet α T κ)

/-! ## Section 7: Active Rational Carrier Waterbed & Solvable Pumped Maxwell Medium -/

/-- Real-symmetric rational carrier reflection function factored into real zeros `zr`,
conjugate-pair zeros `zc`, real poles `pr`, and conjugate-pair poles `pc`, normalized by
`r(0) = -1`. -/
noncomputable def rationalCarrier
    (zr : List ℝ) (zc : List ℂ) (pr : List ℝ) (pc : List ℂ) (s : ℂ) : ℂ :=
  -((zr.map (fun z => (1 : ℂ) - s / (z : ℂ))).prod *
    (zc.map (fun z => ((1 : ℂ) - s / z) * ((1 : ℂ) - s / starRingEnd ℂ z))).prod) /
   ((pr.map (fun p => (1 : ℂ) - s / (p : ℂ))).prod *
    (pc.map (fun p => ((1 : ℂ) - s / p) * ((1 : ℂ) - s / starRingEnd ℂ p))).prod)

/-- Carrier DC half-slope `τ_eff = r'(0) / 2` of the factored real-symmetric rational
reflection function. -/
noncomputable def rationalTauEff
    (zr : List ℝ) (zc : List ℂ) (pr : List ℝ) (pc : List ℂ) : ℝ :=
  (1 / 2 : ℝ) *
    ((zr.map (fun z => z⁻¹)).sum + 2 * (zc.map (fun z => (z⁻¹).re)).sum -
     (pr.map (fun p => p⁻¹)).sum - 2 * (pc.map (fun p => (p⁻¹).re)).sum)

/-- Optical-time coordinate map `t(u) = u + b sin u` for the impedance-matched pumped
Maxwell slab `ε(t) = μ(t) = n(t)`. -/
noncomputable def opticalTime (b u : ℝ) : ℝ :=
  u + b * Real.sin u

/-- Period-averaged carrier reflection function `r(s) = -⟨exp(-s(t - ψ(t)))⟩_t` of the
impedance-matched pumped Maxwell slab, evaluated in optical time `u`. -/
noncomputable def pumpedCarrier (b d : ℝ) (s : ℂ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ))) *
    ∫ u in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(s * ((opticalTime b u - opticalTime b (u - 2 * d) : ℝ) : ℂ))) *
        ((1 + b * Real.cos u : ℝ) : ℂ)

end CausalLimits
