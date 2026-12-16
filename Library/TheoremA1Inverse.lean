import TheoremA1InverseAssembly
import SecondLemma7ExtendFunction
import SecondLemma7ComparePremise

/-!
# Theorem A.1, inverse direction

Equal weak Dirichlet-to-Neumann maps of two smooth conductivity densities on a compact connected
bordered surface give a smooth boundary-fixing diffeomorphism pulling one density back to the
other. Assembled from B5a and B5b (`theorem_A1_inverse_of_immersionTransfer`), with the last
geometric input `SecondLemma7ImmersionTransfer` discharged by
`secondLemma7ImmersionTransfer_of_comparison` and `secondLemma7ComparisonPremise`.
-/

open Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

universe u

namespace PLaplaceGenus

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- **Theorem A.1, inverse direction**, with no premise: the statement of `theorem_A1_inverse`
(`SurfaceInverseUniquenessCaller.lean`) without `HenkinSantacesariaCorePremise`. -/
theorem theorem_A1_inverse_unconditional [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact theorem_A1_inverse_of_immersionTransfer hc horient hcover root hroot hbd
    (secondLemma7ImmersionTransfer_of_comparison (secondLemma7ComparisonPremise c))
    C₁ C₂ h₁ h₂ hDN

/-- **Theorem A.1.** For smooth conductivity densities on a compact connected bordered surface
with nonempty boundary, the weak linear Dirichlet-to-Neumann maps coincide if and only if one
density is the pullback of the other by a smooth diffeomorphism fixing the boundary pointwise. -/
theorem theorem_A1 [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c) :
    SameWeakLinearDN hc horient C₁ C₂ ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  ⟨theorem_A1_inverse_unconditional hc horient hcover root hroot hbd C₁ C₂ h₁ h₂,
    fun ⟨Φ, hfix, hpull⟩ => theorem_A1_converse hc horient hcover root hroot C₁ C₂ Φ hfix hpull⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.theorem_A1_inverse_unconditional
#print axioms PLaplaceGenus.theorem_A1
