import HolomorphicTraceSecondSolution
import BoundaryMeasureIdentityGreen
import SurfaceInverseBoundaryWeight
import SmoothSurfaceMetricExistence

/-!
# Lemma 9: equal face currents and weights on the whole chart face

`exists_secondSolution_sameFaceCurrent` and `boundary_det_eq_of_sameWeakLinearDN` give the face
identities only on the *inner* boundary windows (radius `r/2`). The claim (C) is needed on the
whole face of the chart ball. Both identities are chart-invariant at boundary points: on the open
overlaps the densities and covectors transform with the Jacobian `J` of the coordinate change,
and at a face point `J₀₁ = 0` (faces go to faces), `J₀₀ ≠ 0`. A limit from the interior overlap
transports them from a chart in whose inner window the point lies.

* `eq_zero_at_overlap_point` : the limit step.
* `faceCoordinateChange_deriv_zero` : `(J e₁)₀ = 0` at face points.
* `faceCurrent_eq_on_ball` / `faceDet_eq_on_ball` : the transported identities.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology
open TauCeti

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

omit [T2Space M] in
/-- Points of a chart overlap are limits of interior overlap points. -/
theorem coordinates_mem_closure_overlapInterior {k j : ι} {p : M} (hpk : p ∈ (c k).source)
    (hpj : p ∈ (c j).source) :
    (c k).coordinates p ∈ closure ((c k).overlapInterior (c j)) := by
  have hopen : IsOpen ((c k).source ∩ (c j).source) :=
    (c k).isOpen_source.inter (c j).isOpen_source
  have hpcl : p ∈ closure (((c k).source ∩ (c j).source) ∩ (𝓡∂ 2).interior M) :=
    dense_surfaceInterior.open_subset_closure_inter hopen ⟨hpk, hpj⟩
  have hcont : ContinuousWithinAt (c k).coordinates
      (((c k).source ∩ (c j).source) ∩ (𝓡∂ 2).interior M) p :=
    ((c k).chart.continuousAt_extend ((c k).source_subset hpk)).continuousWithinAt
  exact hcont.mem_closure_image hpcl

omit [T2Space M] in
/-- **Limit step.** A function continuous within the interior overlap at an overlap point and
vanishing on the interior overlap vanishes at the point. -/
theorem eq_zero_at_overlap_point {k j : ι} {p : M} (hpk : p ∈ (c k).source)
    (hpj : p ∈ (c j).source) {G : E → ℝ}
    (hG : ContinuousWithinAt G ((c k).overlapInterior (c j)) ((c k).coordinates p))
    (h0 : ∀ x ∈ (c k).overlapInterior (c j), G x = 0) : G ((c k).coordinates p) = 0 := by
  have hne : (𝓝[(c k).overlapInterior (c j)] ((c k).coordinates p)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (coordinates_mem_closure_overlapInterior hpk hpj)
  have hlim : Tendsto G (𝓝[(c k).overlapInterior (c j)] ((c k).coordinates p)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (h0 x hx).symm)
  exact tendsto_nhds_unique hG hlim

omit [T2Space M] in
include hc in
/-- The coordinate change maps face points to face points. -/
theorem coordinateChange_face_zero (k j : ι) {q : E}
    (hq : q ∈ ((c k).coordinateChange (c j)).source) (h0 : q 0 = 0) :
    ((c k).coordinateChange (c j) q) 0 = 0 := by
  rw [← OpenPartialHomeomorph.extend_image_source_inter] at hq
  obtain ⟨p, ⟨hpk, hpj⟩, rfl⟩ := hq
  have hb : (𝓡∂ 2).IsBoundaryPoint p :=
    (surfaceBoundaryPoint_iff_chart_zero (hc k) hpk).2 h0
  have hj := (surfaceBoundaryPoint_iff_chart_zero (hc j) hpj).1 hb
  have hl : ((c k).chart.extend (𝓡∂ 2)).symm ((c k).chart.extend (𝓡∂ 2) p) = p :=
    ((c k).chart.extend (𝓡∂ 2)).left_inv (by simpa [OpenPartialHomeomorph.extend_source] using hpk)
  change ((c j).chart.extend (𝓡∂ 2) (((c k).chart.extend (𝓡∂ 2)).symm
    ((c k).chart.extend (𝓡∂ 2) p))) 0 = 0
  rw [hl]
  exact hj

omit [T2Space M] in
include hc in
/-- **Faces go to faces:** `(J e₁)₀ = 0` at face points, `J` the one-sided Jacobian. -/
theorem coordinateChange_fderivWithin_face (k j : ι) {q₀ : E}
    (hq₀ : q₀ ∈ ((c k).coordinateChange (c j)).source) (h0 : q₀ 0 = 0) :
    (fderivWithin ℝ ((c k).coordinateChange (c j)) ((c k).coordinateChange (c j)).source q₀
      (EuclideanSpace.single 1 1)) 0 = 0 := by
  set φ := (c k).coordinateChange (c j)
  have hφ : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc k))
      (IsManifold.subset_maximalAtlas (hc j))
  set D := fderivWithin ℝ φ φ.source q₀
  have hD : HasFDerivWithinAt φ D φ.source q₀ :=
    ((hφ.differentiableOn (by simp)) q₀ hq₀).hasFDerivWithinAt
  let l : ℝ → E := fun y => q₀ + y • EuclideanSpace.single 1 1
  have hl0 : l 0 = q₀ := by simp [l]
  have hl : HasDerivAt l (EuclideanSpace.single 1 1) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add q₀
    simpa [l] using this
  have hrange : ∀ y, l y ∈ range (𝓡∂ 2) := by
    intro y
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [l, h0]
  have hT : Tendsto l (𝓝 0) (𝓝[range (𝓡∂ 2)] q₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hrange⟩
    rw [← hl0]
    exact hl.continuousAt.tendsto
  have hs : l ⁻¹' φ.source ∈ 𝓝 (0 : ℝ) :=
    hT ((𝓡∂ 2).extendCoordChange_source_mem_nhdsWithin hq₀)
  rw [← hl0] at hD
  have hcomp : HasDerivWithinAt (φ ∘ l) (D (EuclideanSpace.single 1 1)) (l ⁻¹' φ.source) 0 :=
    hD.comp_hasDerivWithinAt (0 : ℝ) hl.hasDerivWithinAt (fun y hy => hy)
  have hcomp' := ((EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt
    (0 : ℝ) (hcomp.hasDerivAt hs)
  have hzero : (fun y => (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) ((φ ∘ l) y)) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ) := by
    filter_upwards [hs] with y hy
    exact coordinateChange_face_zero hc k j hy (by simp [l, h0])
  have hconst : HasDerivAt (fun y => (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ) ((φ ∘ l) y))
      0 0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  have := hcomp'.unique hconst
  simpa using this

theorem continuousWithinAt_mulVec' {f : E → Mat₂} {g : E → Covector} {S : Set E} {x : E}
    (hf : ContinuousWithinAt f S x) (hg : ContinuousWithinAt g S x) :
    ContinuousWithinAt (fun y => f y *ᵥ g y) S x :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.comp_continuousWithinAt
    (hf.prodMk hg)

theorem continuousOn_mulVec' {f : E → Mat₂} {g : E → Covector} {S : Set E}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun y => f y *ᵥ g y) S :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hf.prodMk hg)

variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
theorem overlap_jacobian_det_pos' [Fintype ι] (i j : ι) {q : E}
    (hq : q ∈ (c i).overlapInterior (c j)) :
    0 < (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)).det := by
  let a := RelativelyCompactSurfaceChart.toSobolevChartFamily c hc horient
  change 0 < ((a.transition i j).jacobianMatrix q).det
  rw [(a.transition i j).jacobianMatrix_det]
  exact (a.transition i j).jacobianLower_pos.trans_le ((a.transition i j).jacobian_bound q hq)

include hc horient in
/-- **Face transport of a covector density.** If `Δ_j (φ x) = (det J)⁻¹ J Δ_k x` on the
interior overlap (`φ` the coordinate change, `J` its Jacobian), both continuous on the closed
cores, then at a boundary point `p` of the overlap the normal components vanish together. -/
theorem face_component_transport [Fintype ι] {k j : ι} {p : M} (hpk : p ∈ (c k).source)
    (hpj : p ∈ (c j).source) (hpB : p ∈ (𝓡∂ 2).boundary M) {Δk Δj : E → Covector}
    (hΔk : ContinuousOn Δk (c k).coordinateClosure)
    (hΔj : ContinuousOn Δj (c j).coordinateClosure)
    (htrans : ∀ x ∈ (c k).overlapInterior (c j),
      Δj ((c k).coordinateChange (c j) x) =
        (euclideanJacobian (fderiv ℝ ((c k).coordinateChange (c j)) x)).det⁻¹ •
          (euclideanJacobian (fderiv ℝ ((c k).coordinateChange (c j)) x) *ᵥ Δk x))
    (hj : Δj ((c j).coordinates p) 0 = 0) : Δk ((c k).coordinates p) 0 = 0 := by
  set φ := (c k).coordinateChange (c j)
  set S := (c k).overlapInterior (c j)
  set q₀ := (c k).coordinates p
  have hq₀src : q₀ ∈ φ.source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨(c k).source_subset hpk, (c j).source_subset hpj⟩, rfl⟩
  have hφq₀ : φ q₀ = (c j).coordinates p := by
    change (c j).coordinates ((c k).coordinates.symm ((c k).coordinates p)) = _
    rw [coordinates_symm_coordinates hpk]
  have hq₀0 : q₀ 0 = 0 :=
    (surfaceBoundaryPoint_iff_chart_zero (hc k) ((c k).source_subset hpk)).1 hpB
  have hφ : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc k))
      (IsManifold.subset_maximalAtlas (hc j))
  have hDc : ContinuousOn (fderivWithin ℝ φ φ.source) φ.source :=
    hφ.continuousOn_fderivWithin (𝓡∂ 2).uniqueDiffOn_extendCoordChange_source (by simp)
  have hSsrc : S ⊆ φ.source := (c k).overlapInterior_subset_changeSource (c j)
  have hSk : S ⊆ (c k).coordinateClosure :=
    ((c k).overlapInterior_subset_domain (c j) (hc k)).trans
      ((c k).domain_subset_coordinateClosure (hc k))
  have hSj : MapsTo φ S (c j).coordinateClosure := by
    intro x hx
    have hx' : φ x ∈ (c j).overlapInterior (c k) := by
      rw [← (c k).coordinateChange_image_overlapInterior (c j)]
      exact mem_image_of_mem _ hx
    exact (c j).domain_subset_coordinateClosure (hc j)
      ((c j).overlapInterior_subset_domain (c k) (hc j) hx')
  have hq₀k : q₀ ∈ (c k).coordinateClosure := ⟨p, subset_closure hpk, rfl⟩
  have hq₀j : φ q₀ ∈ (c j).coordinateClosure := hφq₀ ▸ ⟨p, subset_closure hpj, rfl⟩
  let Jw : E → Mat₂ := fun x => euclideanJacobian (fderivWithin ℝ φ φ.source x)
  have hJ : ContinuousWithinAt Jw S q₀ := by
    have hD : ContinuousWithinAt (fderivWithin ℝ φ φ.source) S q₀ := (hDc q₀ hq₀src).mono hSsrc
    refine continuousWithinAt_pi.2 fun m => continuousWithinAt_pi.2 fun l => ?_
    simp only [Jw, euclideanJacobian_apply]
    exact ((EuclideanSpace.proj m : E →L[ℝ] ℝ).continuous.comp
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.basisFun (Fin 2) ℝ l)).continuous)
        |>.continuousAt.comp_continuousWithinAt hD
  have hΔkc : ContinuousWithinAt Δk S q₀ := (hΔk q₀ hq₀k).mono hSk
  have hΔjc : ContinuousWithinAt (fun x => Δj (φ x)) S q₀ :=
    (hΔj (φ q₀) hq₀j).comp ((hφ.continuousOn q₀ hq₀src).mono hSsrc) hSj
  let G : E → ℝ := fun x => (Jw x *ᵥ Δk x) 0 - (Jw x).det * Δj (φ x) 0
  have hG : ContinuousWithinAt G S q₀ := by
    refine ((continuous_apply 0).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_mulVec' hJ hΔkc)).sub ?_
    exact ((continuous_id.matrix_det).continuousAt.comp_continuousWithinAt hJ).mul
      ((continuous_apply 0).continuousAt.comp_continuousWithinAt hΔjc)
  have hG0 : ∀ x ∈ S, G x = 0 := by
    intro x hx
    have hnhds : φ.source ∈ 𝓝 x :=
      Filter.mem_of_superset (((c k).isOpen_overlapInterior (c j) (hc k)).mem_nhds hx) hSsrc
    have hJx : Jw x = euclideanJacobian (fderiv ℝ φ x) := by
      simp only [Jw, fderivWithin_of_mem_nhds hnhds]
    have hdet := overlap_jacobian_det_pos' hc horient k j hx
    simp only [G, hJx, htrans x hx, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hdet.ne', one_mul, sub_self]
  have hGq₀ : G q₀ = 0 := eq_zero_at_overlap_point hpk hpj hG hG0
  have h01 : Jw q₀ 0 1 = 0 := by
    simp only [Jw, euclideanJacobian_apply, EuclideanSpace.basisFun_apply]
    exact coordinateChange_fderivWithin_face hc k j hq₀src hq₀0
  have hdetpos : 0 < (Jw q₀).det := by
    have := horient k j q₀ hq₀src
    simp only [Jw, euclideanJacobian, LinearMap.det_toMatrix]
    exact this
  have h00 : Jw q₀ 0 0 ≠ 0 := by
    intro h
    rw [Matrix.det_fin_two, h, h01] at hdetpos
    simp at hdetpos
  simp only [G, hφq₀, hj, mul_zero, sub_zero, mulVec, dotProduct, Fin.sum_univ_two, h01,
    zero_mul, add_zero] at hGq₀
  exact (mul_eq_zero.1 hGq₀).resolve_left h00

section Density

variable [Fintype ι]

include hc horient in
/-- On the interior overlap the current `C ∇v` transforms as `(det J)⁻¹ J (C ∇v)`. -/
theorem density_covector_change (C : SurfaceConductivityDensity c) {v : M → ℝ}
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v) {k j : ι} {x : E}
    (hx : x ∈ (c k).overlapInterior (c j)) :
    C.coeff j ((c k).coordinateChange (c j) x) *ᵥ
        surfaceChartCovector v (c j) ((c k).coordinateChange (c j) x) =
      (euclideanJacobian (fderiv ℝ ((c k).coordinateChange (c j)) x)).det⁻¹ •
        (euclideanJacobian (fderiv ℝ ((c k).coordinateChange (c j)) x) *ᵥ
          (C.coeff k x *ᵥ surfaceChartCovector v (c k) x)) := by
  set J := euclideanJacobian (fderiv ℝ ((c k).coordinateChange (c j)) x)
  have hdet : 0 < J.det := overlap_jacobian_det_pos' hc horient k j hx
  have hC : C.coeff j ((c k).coordinateChange (c j) x) = J.det⁻¹ • (J * C.coeff k x * Jᵀ) :=
    C.change_coordinates k j x hx
  have hξ : DirichletHolder.smoothChartCovector c v j ((c k).coordinateChange (c j) x) =
      (J⁻¹)ᵀ *ᵥ DirichletHolder.smoothChartCovector c v k x :=
    DirichletHolder.smoothChartCovector_change_coordinates c hc horient hv k j x hx
  have hxk : x ∈ (c k).domain := (c k).overlapInterior_subset_domain (c j) (hc k) hx
  have hxj : (c k).coordinateChange (c j) x ∈ (c j).domain := by
    have hx' : (c k).coordinateChange (c j) x ∈ (c j).overlapInterior (c k) := by
      rw [← (c k).coordinateChange_image_overlapInterior (c j)]
      exact mem_image_of_mem _ hx
    exact (c j).overlapInterior_subset_domain (c k) (hc j) hx'
  rw [DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hv hxk,
    DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hv hxj] at hξ
  have hT : Jᵀ * (J⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet.ne'),
      Matrix.transpose_one]
  rw [hC, hξ, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (J * C.coeff k x), hT, Matrix.mul_one]

include hc horient in
/-- On the interior overlap `det C` is invariant. -/
theorem density_det_change (C : SurfaceConductivityDensity c) {k j : ι} {x : E}
    (hx : x ∈ (c k).overlapInterior (c j)) :
    (C.coeff j ((c k).coordinateChange (c j) x)).det = (C.coeff k x).det := by
  set J := euclideanJacobian (fderiv ℝ ((c k).coordinateChange (c j)) x)
  have hdet : 0 < J.det := overlap_jacobian_det_pos' hc horient k j hx
  have hC : C.coeff j ((c k).coordinateChange (c j) x) = J.det⁻¹ • (J * C.coeff k x * Jᵀ) :=
    C.change_coordinates k j x hx
  rw [hC, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  simp only [Fintype.card_fin]
  field_simp

omit [T2Space M] [Fintype ι] in
include hc in
/-- A boundary point in the source of `c j` has its chart reading on the inner window face when
it lies in the inner source. -/
theorem coordinates_eq_face_of_boundary {j : ι} {p : M} (hpj : p ∈ (c j).innerSource)
    (hpB : p ∈ (𝓡∂ 2).boundary M) :
    ((c j).coordinates p 1) ∈ (c j).innerBoundaryWindow ∧
      (c j).coordinates p = chartProductCoordinates.symm (0, (c j).coordinates p 1) := by
  have hsrc : p ∈ (c j).chart.source :=
    (c j).source_subset ((c j).innerSource_subset_source hpj)
  have hz : ((c j).chart p).val 0 = 0 := (surfaceBoundaryPoint_iff_chart_zero (hc j) hsrc).1 hpB
  have hrep : (c j).coordinates p = chartProductCoordinates.symm (0, (c j).coordinates p 1) := by
    apply chartProductCoordinates.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, chartProductCoordinates_apply]
    exact Prod.ext hz rfl
  refine ⟨⟨p, hpj, ?_⟩, hrep⟩
  apply Subtype.ext
  change ((c j).chart p).val = surfaceBoundaryLine ((c j).coordinates p 1)
  rw [← SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]
  exact hrep

include hc horient in
/-- **Equal face currents on the whole chart face**, from equal face currents on all inner
windows. -/
theorem faceCurrent_eq_on_ball (hcover : (⋃ i, (c i).innerSource) = univ)
    (C₁ C₂ : SurfaceConductivityDensity c) {v₁ v₂ : M → ℝ}
    (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁) (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂)
    (hin : ∀ j, ∀ y ∈ (c j).innerBoundaryWindow,
      (C₁.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
          surfaceChartCovector v₁ (c j) (chartProductCoordinates.symm (0, y))) 0 =
        (C₂.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
          surfaceChartCovector v₂ (c j) (chartProductCoordinates.symm (0, y))) 0)
    (k : ι) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius) :
    (C₁.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector v₁ (c k) (chartProductCoordinates.symm (0, y))) 0 =
      (C₂.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector v₂ (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  let Δ : ι → E → Covector := fun i q =>
    C₁.coeff i q *ᵥ surfaceChartCovector v₁ (c i) q - C₂.coeff i q *ᵥ surfaceChartCovector v₂ (c i) q
  have hΔ : ∀ i, ContinuousOn (Δ i) (c i).coordinateClosure := fun i =>
    (continuousOn_mulVec' (C₁.continuousOn i)
        (surfaceChartCovector_continuousOn v₁ hv₁ (c i) (hc i))).sub
      (continuousOn_mulVec' (C₂.continuousOn i)
        (surfaceChartCovector_continuousOn v₂ hv₂ (c i) (hc i)))
  obtain ⟨p, hpk, hpq⟩ := exists_source_of_mem_ball k hy
    (by rw [chartProductCoordinates_symm_apply_zero])
  have hpB : p ∈ (𝓡∂ 2).boundary M := by
    have := face_mem_boundary hc k hy
    rwa [← hpq, coordinates_symm_coordinates hpk] at this
  obtain ⟨j, hpj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ p : p ∈ ⋃ i, (c i).innerSource)
  obtain ⟨hwin, hrep⟩ := coordinates_eq_face_of_boundary hc hpj hpB
  have hj : Δ j ((c j).coordinates p) 0 = 0 := by
    simp only [Δ, Pi.sub_apply, sub_eq_zero]
    rw [hrep]
    exact hin j _ hwin
  have h := face_component_transport hc horient hpk ((c j).innerSource_subset_source hpj) hpB
    (hΔ k) (hΔ j) (fun x hx => by
      simp only [Δ]
      rw [density_covector_change hc horient C₁ hv₁ hx,
        density_covector_change hc horient C₂ hv₂ hx, ← smul_sub, ← Matrix.mulVec_sub]) hj
  rw [hpq] at h
  simpa only [Δ, Pi.sub_apply, sub_eq_zero] using h

include hc horient in
/-- **Equal boundary determinants on the whole chart face** from equal weak DN maps. -/
theorem faceDet_eq_on_ball [CompactSpace M] (hcover : (⋃ i, (c i).innerSource) = univ)
    (C₁ C₂ : SurfaceConductivityDensity c) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (k : ι) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius) :
    (C₁.coeff k (chartProductCoordinates.symm (0, y))).det =
      (C₂.coeff k (chartProductCoordinates.symm (0, y))).det := by
  obtain ⟨p, hpk, hpq⟩ := exists_source_of_mem_ball k hy
    (by rw [chartProductCoordinates_symm_apply_zero])
  have hpB : p ∈ (𝓡∂ 2).boundary M := by
    have := face_mem_boundary hc k hy
    rwa [← hpq, coordinates_symm_coordinates hpk] at this
  obtain ⟨j, hpj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ p : p ∈ ⋃ i, (c i).innerSource)
  obtain ⟨hwin, hrep⟩ := coordinates_eq_face_of_boundary hc hpj hpB
  have hpj' := (c j).innerSource_subset_source hpj
  set φ := (c k).coordinateChange (c j)
  have hφq₀ : φ ((c k).coordinates p) = (c j).coordinates p := by
    change (c j).coordinates ((c k).coordinates.symm ((c k).coordinates p)) = _
    rw [coordinates_symm_coordinates hpk]
  have hq₀src : (c k).coordinates p ∈ φ.source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨(c k).source_subset hpk, (c j).source_subset hpj'⟩, rfl⟩
  have hφ : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc k))
      (IsManifold.subset_maximalAtlas (hc j))
  have hSsrc := (c k).overlapInterior_subset_changeSource (c j)
  have hSk : (c k).overlapInterior (c j) ⊆ (c k).coordinateClosure :=
    ((c k).overlapInterior_subset_domain (c j) (hc k)).trans
      ((c k).domain_subset_coordinateClosure (hc k))
  have hSj : MapsTo φ ((c k).overlapInterior (c j)) (c j).coordinateClosure := by
    intro x hx
    have hx' : φ x ∈ (c j).overlapInterior (c k) := by
      rw [← (c k).coordinateChange_image_overlapInterior (c j)]
      exact mem_image_of_mem _ hx
    exact (c j).domain_subset_coordinateClosure (hc j)
      ((c j).overlapInterior_subset_domain (c k) (hc j) hx')
  have hq₀k : (c k).coordinates p ∈ (c k).coordinateClosure := ⟨p, subset_closure hpk, rfl⟩
  have hq₀j : φ ((c k).coordinates p) ∈ (c j).coordinateClosure :=
    hφq₀ ▸ ⟨p, subset_closure hpj', rfl⟩
  let g : ι → E → ℝ := fun i q => (C₁.coeff i q).det - (C₂.coeff i q).det
  have hg : ∀ i, ContinuousOn (g i) (c i).coordinateClosure := fun i =>
    ((continuous_id.matrix_det).comp_continuousOn (C₁.continuousOn i)).sub
      ((continuous_id.matrix_det).comp_continuousOn (C₂.continuousOn i))
  let G : E → ℝ := fun x => g k x - g j (φ x)
  have hG : ContinuousWithinAt G ((c k).overlapInterior (c j)) ((c k).coordinates p) :=
    ((hg k _ hq₀k).mono hSk).sub
      ((hg j _ hq₀j).comp ((hφ.continuousOn _ hq₀src).mono hSsrc) hSj)
  have hG0 : ∀ x ∈ (c k).overlapInterior (c j), G x = 0 := by
    intro x hx
    show g k x - g j ((c k).coordinateChange (c j) x) = 0
    simp only [g, density_det_change hc horient C₁ hx, density_det_change hc horient C₂ hx,
      sub_self]
  have h := eq_zero_at_overlap_point hpk hpj' hG hG0
  have hjz : g j ((c j).coordinates p) = 0 := by
    simp only [g, sub_eq_zero]
    rw [hrep]
    exact boundary_det_eq_of_sameWeakLinearDN hc horient C₁ C₂ hDN j hwin
  simp only [G, hφq₀, hjz, sub_zero] at h
  rw [hpq] at h
  exact sub_eq_zero.1 h

end Density

end PLaplaceGenus

#print axioms PLaplaceGenus.coordinateChange_fderivWithin_face
#print axioms PLaplaceGenus.face_component_transport
#print axioms PLaplaceGenus.faceCurrent_eq_on_ball
#print axioms PLaplaceGenus.faceDet_eq_on_ball
