import ConformalRecoveryAssembly
import HolomorphicTraceBridge

/-!
# Premise (T) from the chart-level claim of Lemma 9

`HolomorphicTransferPremise` (premise (T) of `conformalRecoveryPremiseDN_of_transfer`) is the
conclusion of Lemma 9. Its proof in `inverse-uniqueness.tex` has two global steps, both
formalized: the energy identity (`holomorphicTrace_energy`) and its consequence that
`h + i l` is holomorphic (`holomorphicTrace_mdifferentiable_of_strip`, with the strip/face
convention bridge). This file discharges (T) from these, leaving two inputs:

* **(D) `HarmonicTraceExtensionPremise`.** The real and imaginary parts of the boundary trace of
  a germ `u` have smooth `N₂`-harmonic extensions `h`, `l` (the granted smooth Dirichlet problem
  of the paper; `N₂` and `C₂` have the same harmonic functions up to the conductivity factor, and
  the paper uses the `N₂`-harmonic extension).
* **(C) `HolomorphicTraceClaimPremise`.** The claim `(⋆₂dh)|∂ = dw|∂` of Lemma 9 for `F = u`
  and for `-iF`, in the strip parametrization `x ↦ stripToFace (x, 0)` of every chart face (the
  hypotheses `hdh`, `hdl` of `holomorphicTrace_mdifferentiable_of_strip`). On a segment of one
  face this is the conclusion of `holomorphicTrace_boundary_claim_chart_of_cgo`
  (`HolomorphicTraceSignBoundary`), whose remaining inputs are chart-level: the exponential
  solutions with their remainder bounds (Lemma 6, `exponentialSolutions_smooth`), the measured
  restrictions from equal currents (`hmeas_of_trace_current`, `HolomorphicTraceBridgeMeasured`)
  and the uniform bounds on `B_t` (Lemma 7, `WeightedGradientBound*`).

* `holomorphicTransferPremise_of_claim` : (D) and (C) give (T).
* `conformalRecoveryPremiseDN_of_claim` : B5a from (R), (D), (C) and (S).
-/

open Set Filter Function TopologicalSpace Metric Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- `h` is `N`-harmonic in every chart: `div (N ∇h) = 0` on the interior chart domains. -/
def IsChartHarmonic (c : ι → RelativelyCompactSurfaceChart M) (C : SurfaceConductivityDensity c)
    (h : M → ℝ) : Prop :=
  ∀ k, ∀ q ∈ (c k).domain, chartDivergence
    (fun x => normalizedDensity (C.coeff k x) *ᵥ surfaceChartCovector h (c k) x) q = 0

/-- **(D) Harmonic extension of the trace.** For each germ `u` holomorphic near `M` for
structure `1`, the real and imaginary parts of its boundary trace have smooth `N₂`-harmonic
extensions. -/
def HarmonicTraceExtensionPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c), C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img),
        ∃ h l : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l ∧
          IsChartHarmonic c C₂ h ∧ IsChartHarmonic c C₂ l ∧
          ∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
            (u : R₁.img → ℂ) (R₁.homeo b)

/-- **(C) The claim of Lemma 9 in the chart faces.** For harmonic extensions `h`, `l` of the
real and imaginary parts of the trace of `u`, in the strip parameter of every chart face:
`d(l|∂) = (⋆₂dh)|∂` (claim for `F`) and `d(-h|∂) = (⋆₂dl)|∂` (claim for `-iF`). -/
def HolomorphicTraceClaimPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c), C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
        IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
        (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
            (u : R₁.img → ℂ) (R₁.homeo b)) →
        (∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
          deriv (fun x' => l ((c k).coordinates.symm (stripToFace (x', 0)))) x =
            faceTangentPairing (chartHodgeStar
              (normalizedDensity (C₂.coeff k (stripToFace (x, 0))))
              (surfaceChartCovector h (c k) (stripToFace (x, 0))))) ∧
        (∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
          deriv (fun x' => -h ((c k).coordinates.symm (stripToFace (x', 0)))) x =
            faceTangentPairing (chartHodgeStar
              (normalizedDensity (C₂.coeff k (stripToFace (x, 0))))
              (surfaceChartCovector l (c k) (stripToFace (x, 0)))))

variable {c : ι → RelativelyCompactSurfaceChart M}

/-- **(T) from (D) and (C)**, through the energy identity of Lemma 9. -/
theorem holomorphicTransferPremise_of_claim [CompactSpace M] [ConnectedSpace M]
    (hD : HarmonicTraceExtensionPremise c) (hC : HolomorphicTraceClaimPremise c) :
    HolomorphicTransferPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
  obtain ⟨h, l, hh, hl, hhh, hlh, htr⟩ := hD hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
  obtain ⟨hdh, hdl⟩ := hC hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
      exact mem_iUnion.2 ⟨i, (c i).innerSource_subset_source hi⟩)
  refine ⟨fun x => (h x : ℂ) + (l x : ℂ) * Complex.I, ?_, ?_, htr⟩
  · exact (Complex.continuous_ofReal.comp hh.continuous).add
      ((Complex.continuous_ofReal.comp hl.continuous).mul continuous_const)
  · intro x hx
    exact holomorphicTrace_mdifferentiable_of_strip hA.mem_atlas hA.orient C₂ h₂ hA ρ hρ hh hl
      hhh hlh (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hdh hdl (ConformalInterior.mk x hx)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **B5a from (R), (D), (C), (S).** -/
theorem conformalRecoveryPremiseDN_of_claim [CompactSpace M] [ConnectedSpace M]
    (hR : EnlargedRealizationPremise c) (hD : HarmonicTraceExtensionPremise c)
    (hC : HolomorphicTraceClaimPremise c) (hS : ConformalMapSmoothnessPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_transfer hc horient hR (holomorphicTransferPremise_of_claim hD hC) hS

end PLaplaceGenus

#print axioms PLaplaceGenus.holomorphicTransferPremise_of_claim
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_claim
