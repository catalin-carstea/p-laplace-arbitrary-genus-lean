import ConformalRecoveryAssemblyLemma9
import HarmonicTraceExtensionDirichlet

/-!
# Premise (D) from the smooth Dirichlet problem

`HarmonicTraceExtensionPremise c` (premise (D) of `conformalRecoveryPremiseDN_of_claim`) asks for
smooth `N₂`-harmonic `h`, `l` with `h + i l = u ∘ R₁.homeo` on `∂M`. The Dirichlet problem for
`N₂ = normalizedDensity C₂` with smooth data is `exists_normalizedDensity_harmonic_extension`.

Two inputs are not supplied by the present structures and are stated as hypotheses:

* `SmoothBoundaryTracePremise c` : the boundary datum `b ↦ u (R₁.homeo b)` is the boundary
  restriction of a function `M → ℂ` smooth up to the boundary. `EnlargedConformalRealization`
  only records a topological embedding holomorphic on the interior (`holAt_iff`), so smoothness
  of `u ∘ R₁.emb` up to `∂M` is not derivable from it.
* a chart of the family centered on the boundary (`root`, `hroot`), required by the weak
  Dirichlet existence theory (`exists_surfaceDensity_linearBoundaryResponse`).

* `harmonicTraceExtensionPremise_of_smoothTrace` : these give (D).
* `conformalRecoveryPremiseDN_of_claim_of_smoothTrace` : B5a from (R), the smooth-trace
  premise, (C) and (S), with the root chart.
-/

open Set Filter Function TopologicalSpace Metric Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- **Smoothness of the boundary datum.** For each germ `u` holomorphic near `M` for structure
`1`, the boundary datum `b ↦ u (R₁.homeo b)` is the boundary restriction of a function
`M → ℂ` smooth up to the boundary. -/
def SmoothBoundaryTracePremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c), C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img),
        ∃ φ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ ∧
          ∀ b ∈ (𝓡∂ 2).boundary M, φ b = (u : R₁.img → ℂ) (R₁.homeo b)

variable {c : ι → RelativelyCompactSurfaceChart M}

/-- **(D) from the smooth Dirichlet problem.** With a chart centered on the boundary and smooth
boundary data, the real and imaginary parts of the datum have smooth `N₂`-harmonic
extensions. -/
theorem harmonicTraceExtensionPremise_of_smoothTrace [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0) (hS : SmoothBoundaryTracePremise c) :
    HarmonicTraceExtensionPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
  obtain ⟨φ, hφ, hφb⟩ := hS hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
  have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (φ x).re) :=
    Complex.reCLM.contDiff.comp_contMDiff hφ
  have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (φ x).im) :=
    Complex.imCLM.contDiff.comp_contMDiff hφ
  obtain ⟨h, hh, hhh, hhb⟩ := exists_normalizedDensity_harmonic_extension hA.mem_atlas
    hA.orient hcover root hroot C₂ h₂ hre
  obtain ⟨l, hl, hlh, hlb⟩ := exists_normalizedDensity_harmonic_extension hA.mem_atlas
    hA.orient hcover root hroot C₂ h₂ him
  refine ⟨h, l, hh, hl, hhh, hlh, fun b hb => ?_⟩
  rw [hhb b hb, hlb b hb, ← hφb b hb]
  exact Complex.re_add_im (φ b)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **B5a from (R), smooth boundary data, (C), (S)**, for a chart family with a chart centered
on the boundary. -/
theorem conformalRecoveryPremiseDN_of_claim_of_smoothTrace [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (hR : EnlargedRealizationPremise c) (hD : SmoothBoundaryTracePremise c)
    (hC : HolomorphicTraceClaimPremise c) (hS : ConformalMapSmoothnessPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_claim hc horient hR
    (harmonicTraceExtensionPremise_of_smoothTrace root hroot hD) hC hS

end PLaplaceGenus

#print axioms PLaplaceGenus.harmonicTraceExtensionPremise_of_smoothTrace
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_claim_of_smoothTrace
