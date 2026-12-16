import SurfacePulledCoeffRegular

/-!
# Theorem A.1, inverse direction, from the corrected split premises

`theorem_A1_inverse_of_split` uses `PulledBackDensityPremise`, which fails for
orientation-reversing diffeomorphisms (`not_pulledBackDensityPremise_halfSpace`).
Here the same composition (B1, B5a, the converse direction, transitivity of weak DN
equality, B1, B5b) uses the corrected premise `OrientedPulledBackDensityPremise`.
The orientation hypothesis comes from the conformal recovery premise
(`ConformalPullbackEq.orientationPreserving`).

* `theorem_A1_inverse_of_split_oriented` : with `OrientedPulledBackDensityPremise c`.
* `theorem_A1_inverse_of_split_regular` : with `PulledCoeffRegular c`.
* `theorem_A1_inverse_of_conformal_split` : with B5a and B5b only.
-/

open Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

variable {c : ι → RelativelyCompactSurfaceChart M}

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

section WeakDN

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable [CompactSpace M] [ConnectedSpace M]

/-- **Theorem A.1, inverse direction, from the corrected split premises.** As
`theorem_A1_inverse_of_split`, with the oriented bridge premise; conformal recovery
supplies the orientation of `Φ`. -/
theorem theorem_A1_inverse_of_split_oriented
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (hpb : OrientedPulledBackDensityPremise c)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ := by
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  have hcur := sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂ hDN
  obtain ⟨Φ, hfix, hconf⟩ := ha hcover hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨C₂', h₂', hpull'⟩ := hpb hc horient hcover Φ hconf.orientationPreserving C₂ h₂
  have hDN' := theorem_A1_converse hc horient hcover root hroot C₂' C₂ Φ hfix hpull'
  have hDN'' := sameWeakLinearDN_trans_symm hc horient g hcover root hroot hDN hDN'
  have hcur' := sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂' hDN''
  exact ⟨Φ, hfix,
    pullbackEq_of_conformal_of_currents hc horient hb hcover hbd h₁ h₂' hconf hpull' hcur'⟩

/-- **Theorem A.1, inverse direction, from the split premises and coefficient
regularity.** The oriented bridge premise is replaced by `PulledCoeffRegular`. -/
theorem theorem_A1_inverse_of_split_regular
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (hreg : PulledCoeffRegular c)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  theorem_A1_inverse_of_split_oriented hc horient hcover root hroot hbd ha hb
    (orientedPulledBackDensityPremise_of_regular hreg) C₁ C₂ h₁ h₂ hDN

/-- **Theorem A.1, inverse direction, from B5a and B5b.** The bridge premise is
discharged by `orientedPulledBackDensityPremise` (from `pulledCoeffRegular`). -/
theorem theorem_A1_inverse_of_conformal_split
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  theorem_A1_inverse_of_split_oriented hc horient hcover root hroot hbd ha hb
    orientedPulledBackDensityPremise C₁ C₂ h₁ h₂ hDN

end WeakDN

end PLaplaceGenus

#print axioms PLaplaceGenus.theorem_A1_inverse_of_split_oriented
#print axioms PLaplaceGenus.theorem_A1_inverse_of_split_regular
#print axioms PLaplaceGenus.theorem_A1_inverse_of_conformal_split
