import SurfaceSmoothUpgradeGlobal

/-!
# Theorem A.1, inverse direction, from a `C¹` core premise

Henkin–Santacesaria recover a `C³` diffeomorphism. The global smooth upgrade
(`exists_smooth_diffeomorph_of_pullbackEq`, step B7) shows that a `C¹`
boundary-fixing diffeomorphism pulling one smooth density back to another is
smooth. The core premise can therefore ask only for a `C¹` diffeomorphism.
-/

open Set
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **Weakened core premise.** Henkin–Santacesaria Corollary 1.2 on the fixed bordered
surface, asking only for a `C¹` boundary-fixing diffeomorphism. -/
def HenkinSantacesariaC1CorePremise [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameBoundaryCurrents hc horient C₁ C₂ →
    ∃ Φ : M ≃ₘ^1⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂

/-- The `C¹` core premise implies the smooth core premise. -/
theorem henkinSantacesariaCorePremise_of_C1 [CompactSpace M] [ConnectedSpace M]
    (core : HenkinSantacesariaC1CorePremise hc horient) :
    HenkinSantacesariaCorePremise hc horient := by
  intro hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨Φ, hfix, hpull⟩ := core hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨Ψ, hΨ⟩ := exists_smooth_diffeomorph_of_pullbackEq hc hinner h₁ h₂ Φ hfix hpull
  refine ⟨Ψ, fun x hx => ?_, ?_⟩
  · rw [hΨ]
    exact hfix x hx
  · rw [hΨ]
    exact hpull

/-- **Theorem A.1, inverse direction**, conditional only on the `C¹`
Henkin–Santacesaria core premise. -/
theorem theorem_A1_inverse_of_C1_core [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (core : HenkinSantacesariaC1CorePremise hc horient)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  theorem_A1_inverse hc horient hcover root hroot hbd
    (henkinSantacesariaCorePremise_of_C1 hc horient core) C₁ C₂ h₁ h₂ hDN

end PLaplaceGenus

#print axioms PLaplaceGenus.henkinSantacesariaCorePremise_of_C1
#print axioms PLaplaceGenus.theorem_A1_inverse_of_C1_core
