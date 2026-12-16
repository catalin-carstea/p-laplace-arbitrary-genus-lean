import WeightRecoveryEffective
import SurfaceInverseUniquenessConverse

/-!
# Theorem 11.5: chart algebra for the gauge identity `Φ^* h₂ = h₁`

The gauge identity of `eq:mixgauge` is stated chartwise (`MetricPullbackInCharts`: positive
Jacobian and `Jᵀ h₂(Φ x) J = h₁(x)` at interior points). This file shows that, for covariant
chart metrics, the matrix identity does not depend on the charts used at `x` and at `Φ x`
(`mg_metricPullback_change`), that the chart reading of `Φ` from the pulled-back chart
`(c i).pullbackChart Φ` to `c i` is the identity (`mg_pulledJacobian_eq_one`), and that positive
Jacobians of `Φ` make the combined atlas `c ⊔ Φ^* c` oriented (`mg_pulledAtlas_orientation`,
adapting `pulled_det_pos` of `SurfaceInverseUniquenessConverse.lean`, which only used the
Jacobian sign).
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-- Matrix algebra of a change of charts on both sides of a pullback identity. -/
theorem mg_pullback_change_algebra {T J S H₂ H₁ H₁' : Mat₂} (hT : IsUnit T.det)
    (hS : IsUnit S.det) (h : Jᵀ * H₂ * J = H₁) (hH₁ : H₁ = S⁻¹ᵀ * H₁' * S⁻¹) :
    (T * (J * S))ᵀ * (T⁻¹ᵀ * H₂ * T⁻¹) * (T * (J * S)) = H₁' := by
  have hTT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hT
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hTT' : Tᵀ * T⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hTT, Matrix.transpose_one]
  have hSS' : Sᵀ * S⁻¹ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul S hS, Matrix.transpose_one]
  calc (T * (J * S))ᵀ * (T⁻¹ᵀ * H₂ * T⁻¹) * (T * (J * S))
      = Sᵀ * (Jᵀ * ((Tᵀ * T⁻¹ᵀ) * H₂ * (T⁻¹ * T)) * J) * S := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Sᵀ * H₁ * S := by rw [hTT, hTT', Matrix.one_mul, Matrix.mul_one, h]
    _ = (Sᵀ * S⁻¹ᵀ) * H₁' * (S⁻¹ * S) := by rw [hH₁]; simp only [Matrix.mul_assoc]
    _ = H₁' := by rw [hSS', Matrix.nonsing_inv_mul S hS, Matrix.one_mul, Matrix.mul_one]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M]

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem mg_coordinateChange_coordinates (a b : RelativelyCompactSurfaceChart M) {y : M}
    (hy : y ∈ a.chart.source) :
    a.coordinateChange b (a.coordinates y) = b.coordinates y := by
  change b.coordinates (a.coordinates.symm (a.coordinates y)) = b.coordinates y
  have hy' : y ∈ a.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hy
  rw [a.coordinates.left_inv hy']

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem mg_coordinates_mem_overlapInterior (a b : RelativelyCompactSurfaceChart M) {y : M}
    (ha : y ∈ a.source) (hb : y ∈ b.source) (hint : y ∈ (𝓡∂ 2).interior M) :
    a.coordinates y ∈ a.overlapInterior b :=
  ⟨y, ⟨⟨ha, hb⟩, hint⟩, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem mg_map_interior (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {x : M} (hint : x ∈ (𝓡∂ 2).interior M) :
    Φ x ∈ (𝓡∂ 2).interior M := by
  have hI : Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M = (𝓡∂ 2).interior M :=
    Φ.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
  change x ∈ Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M
  rw [hI]; exact hint

variable {κ : Type*} {C : κ → RelativelyCompactSurfaceChart M}

set_option backward.isDefEq.respectTransparency false in
/-- The chart Jacobian of the identity between two charts is invertible at interior points. -/
theorem mg_surfaceMapJacobian_id_isUnit (hC : ∀ a, (C a).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {a b : κ} {y : M} (ha : y ∈ (C a).chart.source) (hb : y ∈ (C b).chart.source)
    (hint : y ∈ (𝓡∂ 2).interior M) :
    IsUnit (surfaceMapJacobian C (id : M → M) a b y).det := by
  have hid : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 (id : M → M) := contMDiff_id
  have h := wr_surfaceMapJacobian_comp hC hid hid (i := a) (j := b) (k := a) ha hb ha hint hint
  have h1 : surfaceMapJacobian C ((id : M → M) ∘ id) a a y = 1 :=
    wr_surfaceMapJacobian_id hC ha hint
  rw [h1] at h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_one, Matrix.det_mul] at hd
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hd.symm)

set_option backward.isDefEq.respectTransparency false in
/-- **Chart independence of the gauge identity.** For covariant chart metrics `h₁, h₂`, if
`Jᵀ h₂(Φ x) J = h₁(x)` holds in charts `a` at `x` and `b` at `Φ x`, it holds in any other charts
`a'` at `x` and `b'` at `Φ x` (interior `x`). -/
theorem mg_metricPullback_change (hC : ∀ a, (C a).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (h₁ h₂ : SurfaceMetricInCharts C) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    {a a' b b' : κ} {x : M} (ha : x ∈ (C a).source) (ha' : x ∈ (C a').source)
    (hb : Φ x ∈ (C b).source) (hb' : Φ x ∈ (C b').source) (hint : x ∈ (𝓡∂ 2).interior M)
    (h : (surfaceMapJacobian C Φ a b x)ᵀ * h₂.coeff b ((C b).coordinates (Φ x)) *
      surfaceMapJacobian C Φ a b x = h₁.coeff a ((C a).coordinates x)) :
    (surfaceMapJacobian C Φ a' b' x)ᵀ * h₂.coeff b' ((C b').coordinates (Φ x)) *
      surfaceMapJacobian C Φ a' b' x = h₁.coeff a' ((C a').coordinates x) := by
  have hΦ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hid : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 (id : M → M) := contMDiff_id
  have hΦint := mg_map_interior Φ hint
  have hac := (C a).source_subset ha
  have hac' := (C a').source_subset ha'
  have hbc := (C b).source_subset hb
  have hbc' := (C b').source_subset hb'
  -- `J' = T * (J * S)`
  have h1 : surfaceMapJacobian C (Φ ∘ id) a' b x =
      surfaceMapJacobian C Φ a b x * surfaceMapJacobian C id a' a x :=
    wr_surfaceMapJacobian_comp hC hid hΦ1 hac' hac hbc hint hint
  have h2 : surfaceMapJacobian C (id ∘ Φ) a' b' x =
      surfaceMapJacobian C id b b' (Φ x) * surfaceMapJacobian C Φ a' b x :=
    wr_surfaceMapJacobian_comp hC hΦ1 hid hac' hbc hbc' hint hΦint
  have hJ' : surfaceMapJacobian C Φ a' b' x = surfaceMapJacobian C id b b' (Φ x) *
      (surfaceMapJacobian C Φ a b x * surfaceMapJacobian C id a' a x) := by
    rw [← h1]; exact h2
  -- metric changes
  have hT := h₂.change_coordinates b b' _
    (mg_coordinates_mem_overlapInterior (C b) (C b') hb hb' hΦint)
  have hS := h₁.change_coordinates a' a _
    (mg_coordinates_mem_overlapInterior (C a') (C a) ha' ha hint)
  simp only at hT hS
  rw [mg_coordinateChange_coordinates (C b) (C b') hbc] at hT
  rw [mg_coordinateChange_coordinates (C a') (C a) hac'] at hS
  change h₂.coeff b' ((C b').coordinates (Φ x)) =
    (surfaceMapJacobian C id b b' (Φ x))⁻¹ᵀ * h₂.coeff b ((C b).coordinates (Φ x)) *
      (surfaceMapJacobian C id b b' (Φ x))⁻¹ at hT
  change h₁.coeff a ((C a).coordinates x) =
    (surfaceMapJacobian C id a' a x)⁻¹ᵀ * h₁.coeff a' ((C a').coordinates x) *
      (surfaceMapJacobian C id a' a x)⁻¹ at hS
  rw [hJ', hT]
  exact mg_pullback_change_algebra (mg_surfaceMapJacobian_id_isUnit hC hbc hbc' hΦint)
    (mg_surfaceMapJacobian_id_isUnit hC hac' hac hint) h hS

set_option backward.isDefEq.respectTransparency false in
/-- The chart reading of `Φ` from the pulled-back chart `Φ^* c_i` to `c_i` is the identity. -/
theorem mg_pulledJacobian_eq_one {ι : Type*} (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hC : ∀ a, (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph) a).chart ∈
      atlas (EuclideanHalfSpace 2) M)
    {i : ι} {y : M} (hy : Φ y ∈ (c i).chart.source) (hint : Φ y ∈ (𝓡∂ 2).interior M) :
    surfaceMapJacobian (Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)) Φ
      (Sum.inr i) (Sum.inl i) y = 1 := by
  have h1 := wr_surfaceMapJacobian_id hC (i := Sum.inl i) hy hint
  have hfun : ((c i).coordinates ∘ Φ ∘ ((c i).pullbackChart Φ.toHomeomorph).coordinates.symm) =
      ((c i).coordinates ∘ (id : M → M) ∘ (c i).coordinates.symm) := by
    funext z
    simp only [Function.comp_apply, pullbackChart_coordinates_symm_apply, id]
    rw [show Φ (Φ.toHomeomorph.symm ((c i).coordinates.symm z)) = (c i).coordinates.symm z from
      Φ.toHomeomorph.apply_symm_apply _]
  unfold surfaceMapJacobian at h1 ⊢
  change euclideanJacobian (fderiv ℝ ((c i).coordinates ∘ Φ ∘
      ((c i).pullbackChart Φ.toHomeomorph).coordinates.symm) ((c i).coordinates (Φ y))) = 1
  rw [hfun]
  exact h1

section PulledOrientation

variable {ι : Type*} {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)

set_option backward.isDefEq.respectTransparency false in
include hc horient in
/-- At interior points, positive chart Jacobians of `Φ` force the mixed transitions
`c i → Φ^* c j` to preserve orientation (as `pulled_det_pos_of_interior`, from the Jacobian
sign alone). -/
theorem mg_pulled_det_pos_of_interior (hcover : (⋃ i, (c i).innerSource) = univ)
    (hdet : ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
      0 < (surfaceMapJacobian c Φ i j x).det) (i j : ι) {q : ChartPlane}
    (hq : q ∈ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source)
    (hint : q ∈ interior (range (𝓡∂ 2))) :
    0 < (fderivWithin ℝ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph))
      ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source q).det := by
  have hmax : ∀ k, (c k).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun k => IsManifold.subset_maximalAtlas (hc k)
  have hdmax : ∀ k, ((c k).pullbackChart Φ.toHomeomorph).chart ∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun k => (c k).pullbackChart_mem_maximalAtlas Φ (hmax k)
  have hq1 : q ∈ (c i).coordinates.target := hq.1
  have hq2 : (c i).coordinates.symm q ∈
      ((c j).pullbackChart Φ.toHomeomorph).coordinates.source := hq.2
  set x := (c i).coordinates.symm q with hx
  have hxi : x ∈ (c i).chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
      (c i).coordinates.map_target hq1
  have hxj : Φ x ∈ (c j).chart.source := by
    have h : x ∈ ((c j).pullbackChart Φ.toHomeomorph).chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hq2
    rw [pullbackChart_chart_source] at h
    exact h
  have hqx : (c i).coordinates x = q := (c i).coordinates.right_inv hq1
  have hxint : x ∈ (𝓡∂ 2).interior M := by
    change (𝓡∂ 2).IsInteriorPoint x
    rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (hc i) hxi]
    change (c i).coordinates x ∈ interior (c i).coordinates.target
    have hq1' : q ∈ (𝓡∂ 2).symm ⁻¹' (c i).chart.target ∩ range (𝓡∂ 2) := by
      rw [← OpenPartialHomeomorph.extend_target]
      exact hq1
    rw [hqx, OpenPartialHomeomorph.extend_target, interior_inter,
      ((c i).chart.open_target.preimage (𝓡∂ 2).continuous_symm).interior_eq]
    exact ⟨hq1'.1, hint⟩
  have hΦint : Φ x ∈ (𝓡∂ 2).interior M := mg_map_interior Φ hxint
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ▸ mem_univ x : x ∈ ⋃ k, (c k).innerSource)
  obtain ⟨l, hl⟩ := mem_iUnion.mp (hcover ▸ mem_univ (Φ x) : Φ x ∈ ⋃ l, (c l).innerSource)
  have hk' := (c k).innerSource_subset_source hk
  have hl' := (c l).innerSource_subset_source hl
  have hkc : x ∈ (c k).chart.source := (c k).source_subset hk'
  have hlc : Φ x ∈ (c l).chart.source := (c l).source_subset hl'
  set f₁ := (c i).coordinateChange (c k) with hf₁
  set f₂ := (c k).coordinateChange ((c l).pullbackChart Φ.toHomeomorph) with hf₂
  set f₃ := (c l).coordinateChange (c j) with hf₃
  set φ := (c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph) with hφ
  set q₂ := (c k).coordinates x with hq₂
  set q₃ := (c l).coordinates (Φ x) with hq₃
  have hq₁s : q ∈ f₁.source := by
    rw [← hqx, hf₁, ← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hxi, hkc⟩
  have hq₂s : q₂ ∈ f₂.source := by
    rw [hf₂, ← OpenPartialHomeomorph.extend_image_source_inter]
    refine mem_image_of_mem _ ⟨hkc, ?_⟩
    rw [pullbackChart_chart_source]
    exact hlc
  have hq₃s : q₃ ∈ f₃.source := by
    rw [hf₃, ← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hlc, hxj⟩
  have hxi' : x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hxi
  have hxk' : x ∈ (c k).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hkc
  have hf₁q : f₁ q = q₂ := by
    rw [← hqx]
    change (c k).coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
    rw [(c i).coordinates.left_inv hxi']
  have hf₂q : f₂ q₂ = q₃ := by
    change ((c l).pullbackChart Φ.toHomeomorph).coordinates
      ((c k).coordinates.symm ((c k).coordinates x)) = _
    rw [(c k).coordinates.left_inv hxk']
    rfl
  have hq₂int : q₂ ∈ interior (range (𝓡∂ 2)) :=
    (c k).chart.interior_extend_target_subset_interior_range
      (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (hc k) hkc).mp hxint)
  have hq₃int : q₃ ∈ interior (range (𝓡∂ 2)) :=
    (c l).chart.interior_extend_target_subset_interior_range
      (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (hc l) hlc).mp hΦint)
  obtain ⟨hs₁, hd₁, he₁⟩ :=
    coordinateChange_differentiableAt_of_interior (c i) (c k) (hmax i) (hmax k) hq₁s hint
  obtain ⟨hs₂, hd₂, he₂⟩ :=
    coordinateChange_differentiableAt_of_interior (c k) _ (hmax k) (hdmax l) hq₂s hq₂int
  obtain ⟨-, hd₃, he₃⟩ :=
    coordinateChange_differentiableAt_of_interior (c l) (c j) (hmax l) (hmax j) hq₃s hq₃int
  obtain ⟨-, -, heφ⟩ :=
    coordinateChange_differentiableAt_of_interior (c i) _ (hmax i) (hdmax j) hq hint
  have hev : (φ : ChartPlane → ChartPlane) =ᶠ[𝓝 q] f₃ ∘ f₂ ∘ f₁ := by
    have h2 : ∀ᶠ y in 𝓝 q, f₁ y ∈ f₂.source :=
      hd₁.continuousAt.preimage_mem_nhds (by rw [hf₁q]; exact hs₂)
    filter_upwards [hs₁, h2] with y hy1 hy2
    have hy1' : (c i).coordinates.symm y ∈ (c k).coordinates.source := hy1.2
    have h3 : (c i).coordinates.symm y ∈
        ((c l).pullbackChart Φ.toHomeomorph).coordinates.source := by
      have h : (c k).coordinates.symm (f₁ y) ∈
          ((c l).pullbackChart Φ.toHomeomorph).coordinates.source := hy2.2
      have hfy : f₁ y = (c k).coordinates ((c i).coordinates.symm y) := rfl
      rwa [hfy, (c k).coordinates.left_inv hy1'] at h
    have h4 : Φ ((c i).coordinates.symm y) ∈ (c l).coordinates.source := by
      simp only [coordinates, OpenPartialHomeomorph.extend_source, pullbackChart_chart_source]
        at h3 ⊢
      exact h3
    change (c j).coordinates (Φ ((c i).coordinates.symm y)) =
      (c j).coordinates ((c l).coordinates.symm (((c l).pullbackChart Φ.toHomeomorph).coordinates
        ((c k).coordinates.symm ((c k).coordinates ((c i).coordinates.symm y)))))
    rw [(c k).coordinates.left_inv hy1']
    change _ = (c j).coordinates ((c l).coordinates.symm ((c l).coordinates
      (Φ ((c i).coordinates.symm y))))
    rw [(c l).coordinates.left_inv h4]
  have hd₂' : DifferentiableAt ℝ f₂ (f₁ q) := hf₁q ▸ hd₂
  have hd₃' : DifferentiableAt ℝ f₃ (f₂ (f₁ q)) := by rw [hf₁q, hf₂q]; exact hd₃
  have hderiv : fderiv ℝ φ q =
      (fderiv ℝ f₃ q₃).comp ((fderiv ℝ f₂ q₂).comp (fderiv ℝ f₁ q)) := by
    rw [hev.fderiv_eq, fderiv_comp q hd₃' (hd₂'.comp q hd₁), fderiv_comp q hd₂' hd₁,
      Function.comp_apply, hf₁q, hf₂q]
  have hpos₁ : 0 < (fderiv ℝ f₁ q).det := he₁ ▸ horient i k q hq₁s
  have hpos₃ : 0 < (fderiv ℝ f₃ q₃).det := he₃ ▸ horient l j q₃ hq₃s
  have hpos₂ : 0 < (fderiv ℝ f₂ q₂).det := by
    have h := hdet k l x hk' hl' hxint
    change 0 < (euclideanJacobian (fderiv ℝ f₂ q₂)).det at h
    rwa [euclideanJacobian, LinearMap.det_toMatrix] at h
  rw [heφ, hderiv]
  change 0 < LinearMap.det ((fderiv ℝ f₃ q₃).comp ((fderiv ℝ f₂ q₂).comp
    (fderiv ℝ f₁ q))).toLinearMap
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos hpos₃ (mul_pos hpos₂ hpos₁)

include hc horient in
/-- Positive chart Jacobians of `Φ` make every mixed transition `c i → Φ^* c j` orientation
preserving, up to the boundary of the model half-plane. -/
theorem mg_pulled_det_pos (hcover : (⋃ i, (c i).innerSource) = univ)
    (hdet : ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
      0 < (surfaceMapJacobian c Φ i j x).det) (i j : ι) :
    ∀ q ∈ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph))
        ((c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph)).source q).det := by
  intro q hq
  have hmi : (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    IsManifold.subset_maximalAtlas (hc i)
  have hmj := (c j).pullbackChart_mem_maximalAtlas Φ (IsManifold.subset_maximalAtlas (hc j))
  set φ := (c i).coordinateChange ((c j).pullbackChart Φ.toHomeomorph) with hφ
  let F : ChartPlane → ℝ := fun y => (fderivWithin ℝ φ φ.source y).det
  have hFc : ContinuousWithinAt F φ.source q :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (((𝓡∂ 2).contDiffOn_extendCoordChange hmi hmj).continuousOn_fderivWithin
        (𝓡∂ 2).uniqueDiffOn_extendCoordChange_source (by simp))) q hq
  have hne : F q ≠ 0 := by
    have h := coordinateChange_det_mul_symm (c i) _ hmi hmj (φ.map_source hq)
    rw [φ.left_inv hq] at h
    exact left_ne_zero_of_mul_eq_one h
  have hqr : q ∈ range (𝓡∂ 2) := by
    have h : q ∈ (c i).coordinates.target := hq.1
    exact (c i).chart.extend_target_subset_range h
  have hq0 : 0 ≤ q 0 := by
    rw [range_modelWithCornersEuclideanHalfSpace] at hqr
    exact hqr
  let e₀ : ChartPlane := EuclideanSpace.single 0 1
  let g : ℝ → ChartPlane := fun t => q + t • e₀
  have hgint : ∀ t, 0 < t → g t ∈ interior (range (𝓡∂ 2)) := by
    intro t ht
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0 < (q + t • e₀) 0
    simp [e₀]
    linarith
  have hcont : Tendsto g (𝓝 0) (𝓝 q) := by
    have hc' : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa [g] using hc'.tendsto 0
  have hrange : Tendsto g (𝓝[>] 0) (𝓝[range (𝓡∂ 2)] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => interior_subset (hgint t ht)⟩
  have hgt : Tendsto g (𝓝[>] 0) (𝓝[φ.source] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hrange.mono_right nhdsWithin_le_nhds,
      hrange.eventually ((𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin hq)⟩
  have hlim : Tendsto (F ∘ g) (𝓝[>] 0) (𝓝 (F q)) := hFc.tendsto.comp hgt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (F ∘ g) t := by
    filter_upwards [hgt.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with t hts ht
    exact (mg_pulled_det_pos_of_interior hc horient Φ hcover hdet i j hts (hgint t ht)).le
  exact lt_of_le_of_ne (ge_of_tendsto hlim hev) (Ne.symm hne)

include hc horient in
/-- Positive chart Jacobians of `Φ` orient the combined atlas `c ⊔ Φ^* c`. -/
theorem mg_pulledAtlas_orientation (hcover : (⋃ i, (c i).innerSource) = univ)
    (hdet : ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
      0 < (surfaceMapJacobian c Φ i j x).det) :
    ∀ i j, ∀ q ∈ (((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)) i).coordinateChange
        ((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)) j)).source,
      0 < (fderivWithin ℝ (((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)) i).coordinateChange
        ((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)) j))
        (((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)) i).coordinateChange
          ((Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)) j)).source q).det := by
  have hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun i => IsManifold.subset_maximalAtlas (hc i)
  have hd' := fun i => (c i).pullbackChart_mem_maximalAtlas Φ (hc' i)
  have hcross := fun i j => mg_pulled_det_pos hc horient Φ hcover hdet i j
  exact pulledAtlas_orientation Φ horient hcross
    (fun i j => coordinateChange_det_pos_symm (c j) _ (hc' j) (hd' i) (hcross j i))

end PulledOrientation

end PLaplaceGenus

#print axioms PLaplaceGenus.mg_pullback_change_algebra
#print axioms PLaplaceGenus.mg_metricPullback_change
#print axioms PLaplaceGenus.mg_pulledJacobian_eq_one
#print axioms PLaplaceGenus.mg_pulled_det_pos
#print axioms PLaplaceGenus.mg_pulledAtlas_orientation
