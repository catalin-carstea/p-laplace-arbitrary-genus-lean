import WeightRecoveryQuadraticReadings
import TheoremA1Inverse
import ConformalRigidity
import SurfaceCorePremiseAudit

/-!
# Theorem 1.3 (`th:weight`), `p = 2` with a known metric

For a fixed smooth chart metric `g` and smooth positive weights `σ₁, σ₂`, equality of the
weak linear Dirichlet-to-Neumann maps of `σ₁ g⁻¹ dV_g` and `σ₂ g⁻¹ dV_g` forces `σ₁ = σ₂`.

Proof (paper, after `lem:conf`). Theorem A.1 gives a smooth boundary-fixing `Φ` with
`Φ^* (σ₂ g⁻¹ dV_g) = σ₁ g⁻¹ dV_g`. The conformal parts give that `Φ` is conformal for `g`
(`wr_unit_conformal_of_pullbackEq`), so `Φ = id` by `conformalRigidity_eq_id`. The
determinants give `σ₂ ∘ Φ = σ₁` at interior points (`wr_weight_comp_of_pullbackEq`), hence
`σ₂ = σ₁` on the dense interior and everywhere by continuity.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [Fintype ι] in
/-- Two continuous functions agreeing at interior points agree. -/
theorem wr_eq_of_eqOn_interior {σ₁ σ₂ : M → ℝ} (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (h : ∀ x ∈ (𝓡∂ 2).interior M, σ₁ x = σ₂ x) : σ₁ = σ₂ :=
  Continuous.ext_on dense_surfaceInterior hσ₁ hσ₂ h

/-- **Theorem 1.3, `p = 2`, known metric.** On a compact connected bordered surface with
nonempty boundary, for a smooth chart metric `g` and smooth positive weights `σ₁, σ₂`,
equal weak linear DN maps of `σ₁ g⁻¹ dV_g` and `σ₂ g⁻¹ dV_g` give `σ₁ = σ₂`. -/
theorem weight_eq_of_sameWeakLinearDN_quadratic [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : SurfaceMetricInCharts c) (hg : g.IsSmooth)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hDN : SameWeakLinearDN hc horient
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ₁ hσ₁.continuous hσ₁pos)
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ₂ hσ₂.continuous hσ₂pos)) :
    σ₁ = σ₂ := by
  obtain ⟨Φ, hfix, hpull⟩ := theorem_A1_inverse_unconditional hc horient hcover root hroot hbd
    _ _ (wr_ofQuadraticMetric_isSmooth_of_contMDiff hc horient g hg σ₁ hσ₁ hσ₁pos)
    (wr_ofQuadraticMetric_isSmooth_of_contMDiff hc horient g hg σ₂ hσ₂ hσ₂pos) hDN
  have hid : (Φ : M → M) = id :=
    conformalRigidity_eq_id hc horient hcover hbd _ (wr_unitQuadratic_isSmooth hc horient g hg)
      Φ hfix (wr_unit_conformal_of_pullbackEq hc horient g g σ₁ σ₂ _ _ hσ₁pos hσ₂pos hpull)
  refine wr_eq_of_eqOn_interior hσ₁.continuous hσ₂.continuous fun x hint => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  have hx := (c i).innerSource_subset_source hi
  have hΦx : Φ x = x := congrFun hid x
  have h := wr_weight_comp_of_pullbackEq hc horient g g σ₁ σ₂ _ _ hσ₁pos hσ₂pos hpull hx
    (hΦx ▸ hx) hint
  rw [hΦx] at h
  exact h.symm

/-- **Theorem 1.3, `p = 2`, known metric, as an equivalence.** -/
theorem weight_eq_iff_sameWeakLinearDN_quadratic [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : SurfaceMetricInCharts c) (hg : g.IsSmooth)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    SameWeakLinearDN hc horient
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ₁ hσ₁.continuous hσ₁pos)
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ₂ hσ₂.continuous hσ₂pos) ↔
    σ₁ = σ₂ := by
  refine ⟨weight_eq_of_sameWeakLinearDN_quadratic hc horient hcover root hroot hbd g hg σ₁ σ₂
    hσ₁ hσ₂ hσ₁pos hσ₂pos, ?_⟩
  rintro rfl
  exact theorem_A1_converse hc horient hcover root hroot _ _ (Diffeomorph.refl (𝓡∂ 2) M ∞)
    (fun _ _ => rfl) (pullbackEq_id hc horient _)

end PLaplaceGenus

#print axioms PLaplaceGenus.weight_eq_of_sameWeakLinearDN_quadratic
#print axioms PLaplaceGenus.weight_eq_iff_sameWeakLinearDN_quadratic
