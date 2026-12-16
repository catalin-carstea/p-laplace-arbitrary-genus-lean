import HolomorphicTraceGlobalAssembly
import ScalarRecoveryFinal
import SecondLemma7BridgeImmersion
import SecondLemma7Reduction

/-!
# Theorem A.1, inverse direction: assembly of B5a and B5b

`theorem_A1_inverse_of_immersionTransfer` combines
* B5a: `conformalRecoveryPremiseDN_of_secondLemma7` with Lemma 7 for surface 2 from
  `secondLemma7RealChartBound_of_immersionTransfer`;
* B5b: `fixedConformalFactorPremiseDN_unconditional`;
* `theorem_A1_inverse_of_conformal_split_DN`.
The only remaining hypothesis is `SecondLemma7ImmersionTransfer c` (fixed geometric data).
-/

open Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

universe u

namespace PLaplaceGenus

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

theorem theorem_A1_inverse_of_immersionTransfer [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT : SecondLemma7ImmersionTransfer c)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  theorem_A1_inverse_of_conformal_split_DN hc horient hcover root hroot hbd
    (conformalRecoveryPremiseDN_of_secondLemma7 hc horient root hroot
      (secondLemma7ChartPremise_of_realChartBound
        (secondLemma7RealChartBound_of_immersionTransfer hT)))
    (fixedConformalFactorPremiseDN_unconditional hc horient root hroot)
    C₁ C₂ h₁ h₂ hDN

end PLaplaceGenus

#print axioms PLaplaceGenus.theorem_A1_inverse_of_immersionTransfer
