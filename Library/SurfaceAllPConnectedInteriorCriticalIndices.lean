import SurfaceAllPChartInteriorCriticalIndices
import NegativeChartCriticalIndexNonflat
import SurfaceInteriorRegularityCoordinate
import SurfaceInteriorRegularityGluing
import SurfaceInteriorConnected

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Elementwise Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup
variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

private theorem one_lt_connected_index_exponent {p : ℝ} (hp : 1 < p) : 1 < ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp

local notation "a" => toSobolevChartFamily c hc horient
local notation "E" => ChartPlane
local notation "Vol" => (volume : Measure E)

include hc horient in
set_option maxHeartbeats 9400000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- The flat-versus-isolated choice is common to every chart of the
connected manifold interior. All chart representatives read the same
intrinsic regular potential and the original weak gradient. -/
theorem surfaceWeakPChart_exists_connected_interior_regular_and_critical_indices
    (hinner : (⋃ j, (c j).innerSource) = univ)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      let T := surfaceBoundaryTraceL c hc horient (one_lt_connected_index_exponent hp) ENNReal.ofReal_ne_top
      ∀ w : (a).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (hA : ∀ j, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain) :
    let I := (𝓡∂ 2).interior M
    ∃ (F : M → ℝ) (v : ι → E → ℝ),
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F I ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) 3 F {x | x ∈ I ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0} ∧
      (∀ j, EqOn F (v j ∘ (c j).coordinates) ((c j).source ∩ I)) ∧
      (∀ j, ContDiffOn ℝ 1 (v j) (c j).domain ∧
        (W1p.value (u.val j) : E → ℝ) =ᵐ[(Vol).restrict ((c j).domain : Set E)] v j ∧
        (W1p.gradient (u.val j) : E → E) =ᵐ[(Vol).restrict ((c j).domain : Set E)] ∇ (v j) ∧
        ContDiffOn ℝ 3 (v j) (((c j).domain : Set E) ∩ {x | ∇ (v j) x ≠ 0})) ∧
      ((∀ j x, x ∈ (c j).domain → chartDifferential (v j) x = 0) ∨
        ∀ j x, x ∈ (c j).domain → chartDifferential (v j) x = 0 →
          HasNegativeChartCriticalIndex ((c j).domain : Set E) (v j) x) := by
  classical
  intro I
  choose v h₁ hAE hGrad h₃ hIndex using fun j =>
    surfacePChart_exists_chart_interior_regular_and_critical_indices hc horient
      hp g σ hσ hσpos ρ hρ u hweak j (hA j)
  let W j := (((c j).source ∩ (c j).coordinates ⁻¹' ((c j).domain : Set E)) ∩ I)
  let vM j := v j ∘ (c j).coordinates
  have hLocal (j : ι) := DirichletHolder.surfaceInterior_regularCoordinatePatch c hc horient
    ENNReal.ofReal_ne_top u j (c j).domain.isOpen (show ((c j).domain : Set E) ⊆ (c j).domain from Subset.rfl)
    (v j) (h₁ j) (hAE j) (h₃ j)
  have hW (j : ι) : IsOpen (W j) := (hLocal j).1
  have hWsrc (j : ι) : W j ⊆ (c j).source := (hLocal j).2.1
  have hWfull (j : ι) : W j = (c j).source ∩ I := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨hx.1.1, hx.2⟩
    · intro x hx
      refine ⟨⟨hx.1, ?_⟩, hx.2⟩
      change (c j).coordinates x ∈ ((c j).domain : Set E)
      rw [← (c j).coordinates_image_source_interior (hc j)]
      exact ⟨x, hx, rfl⟩
  have hcover : (⋃ j, W j) = I := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact hj.2
    · intro x hx
      have hAll : x ∈ ⋃ j, (c j).innerSource := by rw [hinner]; exact mem_univ _
      obtain ⟨j, hj⟩ := mem_iUnion.1 hAll
      exact mem_iUnion.2 ⟨j, show x ∈ W j by
        rw [hWfull]
        exact ⟨(c j).innerSource_subset_source hj, hx⟩⟩
  obtain ⟨F, hF₁, hF₃, hF⟩ :=
    DirichletHolder.exists_surfaceInterior_regular_of_localRepresentatives c hc horient
      ENNReal.ofReal_ne_top u id W vM hW hWsrc hcover
      (fun j => (hLocal j).2.2.2.1)
      (fun j => (hLocal j).2.2.2.2.1)
      (fun j => (hLocal j).2.2.2.2.2)
  refine ⟨F, v, hF₁, hF₃, (fun j => (hWfull j) ▸ hF j),
    (fun j => ⟨h₁ j, hAE j, hGrad j, h₃ j⟩), ?_⟩
  let flat j := ∀ q ∈ (c j).domain, chartDifferential (v j) q = 0
  have hFlatVal (j : ι) (hj : flat j) {q₀ q : E}
      (hq₀ : q₀ ∈ (c j).domain) (hq : q ∈ (c j).domain) : v j q = v j q₀ := by
    have hDer (y : E) (hy : y ∈ (c j).domain) : fderiv ℝ (v j) y = 0 := by
      rw [← toDual_gradient, (chartDifferential_zero_iff_gradient_zero (v j) y).1 (hj y hy), map_zero]
    have h := (c j).convex_domain.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => ((h₁ j).differentiableOn one_ne_zero y hy).differentiableAt ((c j).domain.isOpen.mem_nhds hy))
      (fun y hy => show ‖fderiv ℝ (v j) y‖ ≤ 0 by rw [hDer y hy, norm_zero]) hq₀ hq
    rw [zero_mul] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hFlatOverlap {i j : ι} {x : M} (hi : flat i) (hxi : x ∈ W i) (hxj : x ∈ W j) : flat j := by
    rcases hIndex j with h | hj
    · exact h
    let q := (c j).coordinates x
    have hq : q ∈ (c j).domain := hxj.1.2
    have hTarget : ((c j).domain : Set E) ⊆ (c j).coordinates.target :=
      ((c j).domain_subset_coordinateClosure (hc j)).trans (c j).coordinateClosure_subset_extendedTarget
    have hCont := (c j).chart.continuousOn_extend_symm.mono hTarget
    have hAt : ContinuousAt (c j).coordinates.symm q :=
      hCont.continuousAt ((c j).domain.isOpen.mem_nhds hq)
    have hSource : x ∈ (c j).coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c j).source_subset hxj.1.1
    have hBack : (c j).coordinates.symm q = x := (c j).coordinates.left_inv hSource
    have hWn : W i ∩ W j ∈ 𝓝 ((c j).coordinates.symm q) := by
      rw [hBack]
      exact ((hW i).inter (hW j)).mem_nhds ⟨hxi, hxj⟩
    have hGerm : v j =ᶠ[𝓝 q] fun _ => v i ((c i).coordinates x) := by
      filter_upwards [hAt.preimage_mem_nhds hWn, (c j).domain.isOpen.mem_nhds hq] with y hy hyD
      let x' := (c j).coordinates.symm y
      have hEq : vM j x' = vM i x' := ((hF j) hy.2).symm.trans ((hF i) hy.1)
      change v j ((c j).coordinates x') = v i ((c i).coordinates x') at hEq
      rw [(c j).coordinates.right_inv (hTarget hyD)] at hEq
      exact hEq.trans (hFlatVal i hi hxi.1.2 hy.1.1.2)
    have hZero' : ∀ᶠ y in 𝓝 q, chartDifferential (v j) y = 0 := by
      filter_upwards [eventually_eventually_nhds.2 hGerm] with y hy
      have hy' : v j =ᶠ[𝓝 y] fun _ => v i ((c i).coordinates x) := hy
      have h := hy'.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_const_apply] at h
      funext k
      simp only [chartDifferential, h, zero_apply, Pi.zero_apply]
    exact False.elim ((hj q hq hZero'.self_of_nhds).not_eventually_zero hZero')
  let U₀ := ⋃ j : {j // flat j}, W j.val
  let U₁ := ⋃ j : {j // ¬ flat j}, W j.val
  have hu₀ : IsOpen U₀ := isOpen_iUnion (fun j => hW j.val)
  have hu₁ : IsOpen U₁ := isOpen_iUnion (fun j => hW j.val)
  have hDis : Disjoint U₀ U₁ := by
    apply Set.disjoint_left.2
    intro x hx₀ hx₁
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx₀
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx₁
    exact j.property (hFlatOverlap i.property hi hj)
  have hCover : I ⊆ U₀ ∪ U₁ := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ hx)
    by_cases h : flat j
    · exact Or.inl (mem_iUnion.2 ⟨⟨j,h⟩,hj⟩)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j,h⟩,hj⟩)
  have hConn : IsPreconnected I := isPreconnected_manifoldInterior
  have hNonempty (j : ι) : (W j).Nonempty := by
    obtain ⟨q, hq⟩ := (c j).domain_nonempty
    change q ∈ ((c j).domain : Set E) at hq
    rw [← (c j).coordinates_image_source_interior (hc j)] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    exact ⟨x, (hWfull j) ▸ hx⟩
  rcases hConn.subset_or_subset hu₀ hu₁ hDis hCover with h | h
  · refine Or.inl ?_
    intro j
    obtain ⟨x, hx⟩ := hNonempty j
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx.2)
    exact hFlatOverlap i.property hi hx
  · refine Or.inr ?_
    intro j
    rcases hIndex j with hflat | hidx
    · obtain ⟨x, hx⟩ := hNonempty j
      exact False.elim (Set.disjoint_left.1 hDis (mem_iUnion.2 ⟨⟨j,hflat⟩,hx⟩) (h hx.2))
    · exact hidx

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceWeakPChart_exists_connected_interior_regular_and_critical_indices
