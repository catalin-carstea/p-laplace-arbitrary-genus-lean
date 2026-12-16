import SurfaceInverseSplitOriented

/-!
# B5 split premises with equal weak DN maps as hypothesis

The written proof of B5 (`inverse-uniqueness.tex`, 13 December 2026) assumes equality of the
weak Dirichlet-to-Neumann maps. These premises take `SameWeakLinearDN` instead of
`SameBoundaryCurrents`. Equal weak DN maps give equal currents
(`sameBoundaryCurrents_of_weakDN`), so each premise here is implied by its current form.

* `ConformalRecoveryPremiseDN` (B5a) and `FixedConformalFactorPremiseDN` (B5b).
* `theorem_A1_inverse_of_conformal_split_DN` : the A.1 inverse direction from these two.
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

/-- **Premise B5a, DN form.** Equal weak DN maps of two smooth densities give a smooth
boundary-fixing diffeomorphism `Φ` with `Φ^* N₂ = N₁`. -/
def ConformalRecoveryPremiseDN [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameWeakLinearDN hc horient C₁ C₂ →
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂

/-- **Premise B5b, DN form.** Equal weak DN maps and equal conformal structures give equal
densities, read at interior chart points. -/
def FixedConformalFactorPremiseDN [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameWeakLinearDN hc horient C₁ C₂ →
    (∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) →
    ∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      C₁.coeff i ((c i).coordinates x) = C₂.coeff i ((c i).coordinates x)

section WeakDN

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable [CompactSpace M] [ConnectedSpace M]

/-- The current form of B5a implies its DN form. -/
theorem conformalRecoveryPremiseDN_of_currents
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ha : ConformalRecoveryPremise hc horient) : ConformalRecoveryPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  exact ha hcover hbd C₁ C₂ h₁ h₂ (sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂ hDN)

/-- The current form of B5b implies its DN form. -/
theorem fixedConformalFactorPremiseDN_of_currents
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (hb : FixedConformalFactorPremise hc horient) : FixedConformalFactorPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  exact hb hcover hbd C₁ C₂ h₁ h₂ (sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂ hDN)

/-- **Theorem A.1, inverse direction, from the DN forms of B5a and B5b.** -/
theorem theorem_A1_inverse_of_conformal_split_DN
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (ha : ConformalRecoveryPremiseDN hc horient) (hb : FixedConformalFactorPremiseDN hc horient)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ := by
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  obtain ⟨Φ, hfix, hconf⟩ := ha hcover hbd C₁ C₂ h₁ h₂ hDN
  obtain ⟨C₂', h₂', hpull'⟩ :=
    orientedPulledBackDensityPremise hc horient hcover Φ hconf.orientationPreserving C₂ h₂
  have hDN' := theorem_A1_converse hc horient hcover root hroot C₂' C₂ Φ hfix hpull'
  have hDN'' := sameWeakLinearDN_trans_symm hc horient g hcover root hroot hDN hDN'
  have hN : ∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂'.coeff i ((c i).coordinates x)) := by
    intro i x hx hint
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover ▸ mem_univ (Φ x))
    have hΦx : Φ x ∈ (c j).source := (c j).innerSource_subset_source hj
    obtain ⟨hJ, e₁⟩ := hconf i j x hx hΦx hint
    obtain ⟨-, e₂⟩ := hpull'.conformal i j x hx hΦx hint
    exact density_congr_cancel hJ (e₁.symm.trans e₂)
  have hEq := hb hcover hbd C₁ C₂' h₁ h₂' hDN'' hN
  refine ⟨Φ, hfix, fun i j x hx hΦx hint => ?_⟩
  rw [hEq i x hx hint]
  exact hpull' i j x hx hΦx hint

end WeakDN

end PLaplaceGenus

#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_currents
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_currents
#print axioms PLaplaceGenus.theorem_A1_inverse_of_conformal_split_DN
