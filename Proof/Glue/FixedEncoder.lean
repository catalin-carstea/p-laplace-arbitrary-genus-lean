import Proof.Glue.FixedSolution

/-!
# Theorem 1.4 glue: coefficient fields of `C¹` metrics at finite `C^{1,α}` distance

* `contDiffOn_intrinsicChartPlaneMetric_entry_of_C1`: the chart coefficients of a `C¹` metric
  are `C¹` on the extended chart target.
* `differentiableOn_intrinsicChartPlaneMetric_entry_of_smooth`: the same within the closed cores
  for a smooth metric.
* `exists_metricCoefficient_of_holderDist`: if the chart coefficients of a metric `g` are
  differentiable within the closed cores and have finite reference `C^{1,α}` atlas distance to
  those of a metric `g₀` encoded by a coefficient field `A₀`, then `g` is encoded by the
  coefficient field `A₀ + D`, where `D` collects the jets of the coefficient differences.
-/

noncomputable section

open Set Filter Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology NNReal

set_option autoImplicit false

namespace PLaplaceGenus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-! ## Chart coefficients of a `C¹` metric -/

/-- The derivative of the inverse chart applied to a fixed vector is a `C¹` section of the
tangent bundle over the chart target. -/
theorem contMDiffOn_inverseChart_section (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (w : SurfacePlane) :
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2).tangent 1
      (fun y => (⟨c.chart.symm y, intrinsicInverseChartDeriv c y w⟩ : TangentBundle (𝓡∂ 2) M))
      c.chart.target := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have hsymm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) 2 c.chart.symm c.chart.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas hc)).of_le h2
  have hT := hsymm.contMDiffOn_tangentMapWithin (m := 1) (by norm_num)
    (c.chart.open_target.uniqueMDiffOn)
  have hconst := (contMDiff_tangent_halfSpace_const w).contMDiffOn (s := c.chart.target)
  refine (hT.comp (hconst.of_le (by exact_mod_cast le_top)) fun y hy => hy).congr fun y hy => ?_
  simp only [Function.comp_apply, tangentMapWithin, intrinsicInverseChartDeriv,
    mfderivWithin_of_isOpen c.chart.open_target hy]
  rfl

/-- The chart coefficients of a `C¹` metric are `C¹` on the chart target. -/
theorem contMDiffOn_intrinsicChartMetric_entry_of_C1
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (i j : Fin 2) :
    ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 1
      (fun y => intrinsicChartMetric g.toContinuousRiemannianMetric c y i j) c.chart.target := by
  have hsymm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) 1 c.chart.symm c.chart.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas hc)).of_le
      (by exact_mod_cast le_top)
  intro y hy
  have hψ := (g.contMDiff (c.chart.symm y)).comp_contMDiffWithinAt y (hsymm y hy)
  have h := ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := SurfacePlane) (F₂ := SurfacePlane)
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    hψ (contMDiffOn_inverseChart_section c hc (EuclideanSpace.basisFun (Fin 2) ℝ i) y hy)
    (contMDiffOn_inverseChart_section c hc (EuclideanSpace.basisFun (Fin 2) ℝ j) y hy)
  simp only [contMDiffWithinAt_totalSpace_iff] at h
  exact h.2

/-- **`C¹` chart read.** The chart-plane coefficients of a `C¹` metric are `C¹` on the extended
chart target. -/
theorem contDiffOn_intrinsicChartPlaneMetric_entry_of_C1
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun x => intrinsicChartPlaneMetric g.toContinuousRiemannianMetric c x i j)
      c.coordinates.target := by
  have hF := contMDiffOn_intrinsicChartMetric_entry_of_C1 g c hc i j
  have hI : ContMDiffOn 𝓘(ℝ, SurfacePlane) (𝓡∂ 2) 1 (𝓡∂ 2).symm (range (𝓡∂ 2)) :=
    (𝓡∂ 2).contMDiffOn_symm
  have hmaps : MapsTo (𝓡∂ 2).symm c.coordinates.target c.chart.target := fun x hx => by
    rw [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_target] at hx
    exact hx.1
  have hsub : c.coordinates.target ⊆ range (𝓡∂ 2) := fun x hx => by
    rw [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_target] at hx
    exact hx.2
  have h := hF.comp (hI.mono hsub) hmaps
  refine (contMDiffOn_iff_contDiffOn.mp h).congr fun x _ => ?_
  rw [intrinsicChartPlaneMetric]
  rfl

open scoped Matrix.Norms.Elementwise in
/-- The chart-plane coefficients of a smooth metric are differentiable within the closed core. -/
theorem differentiableOn_intrinsicChartPlaneMetric_entry_of_smooth [T2Space M]
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (i j : Fin 2) :
    DifferentiableOn ℝ (fun x => intrinsicChartPlaneMetric g.toContinuousRiemannianMetric c x i j)
      c.coordinateClosure := by
  have hSmooth := (contDiffOn_intrinsicChartPlaneMetric_of_smooth g c hc).mono
    c.coordinateClosure_subset_extendedTarget
  exact (ContDiffOn.of_le (m := 1) (contDiffOn_pi.mp (contDiffOn_pi.mp hSmooth i) j)
    (by simp)).differentiableOn one_ne_zero

namespace DirichletHolder

open RelativelyCompactSurfaceChart

variable {ι : Type} [T2Space M] [Fintype ι]

/-- **Coefficient field of a metric at finite `C^{1,α}` distance.** -/
theorem exists_metricCoefficient_of_holderDist (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {α : ℝ≥0} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (g g₀ : SurfaceMetricInCharts c)
    (hg : ∀ i a b, DifferentiableOn ℝ (fun q => g.coeff i q a b) (c i).coordinateClosure)
    (hg₀ : ∀ i a b, DifferentiableOn ℝ (fun q => g₀.coeff i q a b) (c i).coordinateClosure)
    (A₀ : surfaceMetricCoefficientSpace c α)
    (hA₀ : ∀ i (x : (c i).coordinateClosure), metricCoefficientAtL c α i x A₀.val = g₀.coeff i x)
    (hδ : atlasMetricHolderDist c 1 (α : ℝ) g.coeff g₀.coeff ≠ ⊤) :
    ∃ A : surfaceMetricCoefficientSpace c α, ∀ i (x : (c i).coordinateClosure),
      metricCoefficientAtL c α i x A.val = g.coeff i x := by
  -- the closed cores
  have hKc : ∀ i, IsCompact (c i).coordinateClosure := fun i => (c i).isCompact_coordinateClosure
  have hKcl : ∀ i, closure (interior (c i).coordinateClosure) = (c i).coordinateClosure :=
    fun i => by
      rw [(c i).interior_coordinateClosure_eq_domain (hc i)]
      exact ((c i).coordinateClosure_eq_closure_domain (hc i)).symm
  have hKconv : ∀ i, Convex ℝ (c i).coordinateClosure := fun i => by
    rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
    exact (c i).convex_domain.closure
  have hKi : ∀ i, (interior (c i).coordinateClosure).Nonempty := fun i => by
    rw [(c i).interior_coordinateClosure_eq_domain (hc i)]
    exact (c i).domain_nonempty
  -- the jets of the coefficient differences
  have hN : ∀ i a b, holderNormWithin 1 (α : ℝ) (c i).coordinateClosure
      (fun q => g.coeff i q a b - g₀.coeff i q a b) ≠ ⊤ := fun i a b => by
    refine ne_top_of_le_ne_top hδ ?_
    refine ((Finset.single_le_sum (f := fun b => holderNormWithin 1 (α : ℝ)
        (c i).coordinateClosure (fun q => g.coeff i q a b - g₀.coeff i q a b))
        (fun _ _ => bot_le) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b : Fin 2, holderNormWithin 1 (α : ℝ)
        (c i).coordinateClosure (fun q => g.coeff i q a b - g₀.coeff i q a b))
        (fun _ _ => bot_le) (Finset.mem_univ a))).trans ?_
    exact le_iSup (fun i => ∑ a : Fin 2, ∑ b : Fin 2, holderNormWithin 1 (α : ℝ)
      (c i).coordinateClosure (fun q => g.coeff i q a b - g₀.coeff i q a b)) i
  have hJ : ∀ i a b, ∃ J : chartCoefficientJets α (c i).coordinateClosure,
      ∀ x (hx : x ∈ (c i).coordinateClosure),
        (J : ChartCoefficientFields α (c i).coordinateClosure).1 ⟨x, hx⟩ =
          g.coeff i x a b - g₀.coeff i x a b := fun i a b =>
    exists_chartCoefficientJet_of_holderNormWithin (hKc i) (hKconv i) (hKi i) hα₀ hα₁
      ((hg i a b).sub (hg₀ i a b)) (hN i a b)
  choose J hJ using hJ
  -- symmetry of the jets
  have hsymm : ∀ i a b, J i a b = J i b a := fun i a b => by
    refine chartCoefficient_eq_of_coreValues (hKcl i) fun x => ?_
    have h1 := hJ i a b x x.2
    have h2 := hJ i b a x x.2
    change (J i a b : ChartCoefficientFields α _).1 x = (J i b a : ChartCoefficientFields α _).1 x
    rw [h1, h2]
    have e1 := (g.posDef i x x.2).isHermitian.apply a b
    have e2 := (g₀.posDef i x x.2).isHermitian.apply a b
    simp only [star_trivial] at e1 e2
    rw [e1, e2]
  -- reading the difference field
  let D : type_of% A₀.val := fun i a b => J i a b
  have hread : ∀ i x (hx : x ∈ (c i).coordinateClosure),
      metricCoefficientAtL c α i x D = g.coeff i x - g₀.coeff i x := fun i x hx => by
    ext a b
    rw [metricCoefficientAtL_apply]
    simp only [chartMetricCoefficientRead, Matrix.of_apply, chartCoefficientRead_of_mem _ hx,
      Matrix.sub_apply]
    exact hJ i a b x hx
  have hD : D ∈ surfaceMetricCoefficientSpace c α := by
    refine ⟨fun i x => ?_, fun i j x hx => ?_⟩
    · refine Matrix.IsSymm.ext fun a b => ?_
      rw [metricCoefficientAtL_apply]
      simp only [chartMetricCoefficientRead, Matrix.of_apply]
      change chartCoefficientRead (J i b a) x = chartCoefficientRead (J i a b) x
      rw [hsymm i b a]
    · have hxi : x ∈ (c i).coordinateClosure :=
        (c i).domain_subset_coordinateClosure (hc i)
          ((c i).overlapInterior_subset_domain (c j) (hc i) hx)
      have hyj : (c i).coordinateChange (c j) x ∈ (c j).coordinateClosure := by
        have hy : (c i).coordinateChange (c j) x ∈ (c j).overlapInterior (c i) := by
          rw [← (c i).coordinateChange_image_overlapInterior (c j)]
          exact mem_image_of_mem _ hx
        exact (c j).domain_subset_coordinateClosure (hc j)
          ((c j).overlapInterior_subset_domain (c i) (hc j) hy)
      show metricCoefficientAtL c α j ((c i).coordinateChange (c j) x) D =
        ((euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) x))⁻¹)ᵀ *
          metricCoefficientAtL c α i x D *
          (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) x))⁻¹
      rw [hread j _ hyj, hread i x hxi, g.change_coordinates i j x hx,
        g₀.change_coordinates i j x hx, Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨⟨A₀.val + D, add_mem A₀.2 hD⟩, fun i x => ?_⟩
  change metricCoefficientAtL c α i x (A₀.val + D) = _
  rw [map_add, hA₀ i x, hread i x x.2]
  abel

end DirichletHolder

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_intrinsicChartPlaneMetric_entry_of_C1
#print axioms PLaplaceGenus.differentiableOn_intrinsicChartPlaneMetric_entry_of_smooth
#print axioms PLaplaceGenus.DirichletHolder.exists_metricCoefficient_of_holderDist
