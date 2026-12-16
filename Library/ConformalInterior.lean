import SurfaceIsothermalTransition
import SurfaceDensitySplitting
import SmoothIsothermalChart
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The Riemann surface of a determinant-one density on the surface interior

Steps 1.4/2.7 groundwork for Theorem A.1.

* `InteriorConformalDensity c` : chart coefficients that are smooth, positive
  definite and of determinant one on the interior chart domains
  `(c i).domain`, with the density law on interior overlaps.
  `SurfaceConductivityDensity.toInteriorConformalDensity` is the constructor
  from a smooth conductivity density via `normalizedDensity`.
* `OrientedSurfaceCover c` bundles the standing atlas hypotheses.
* `IsothermalChartData N` : an isothermal coordinate (B4a) on a ball inside a
  surface chart; `IsothermalChartData.toOpenPartialHomeomorph` is the chart
  `x ↦ e (chartComplexIso (coordinates x))` on `M`.
* `ConformalInterior hA N` : the interior of `M` (subspace topology) with the
  charted space of all isothermal charts and `IsManifold 𝓘(ℂ, ℂ) ⊤`
  (holomorphic transitions, adapted from B4c).
-/

open Set Metric Matrix TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- A smooth positive determinant-one contravariant density on the interior
of the surface, read in the interior chart domains `(c i).domain`. -/
structure InteriorConformalDensity (c : ι → RelativelyCompactSurfaceChart M) where
  coeff : ι → ChartPlane → Mat₂
  contDiffOn : ∀ i k l, ContDiffOn ℝ ∞ (fun q => coeff i q k l) (c i).domain
  posDef : ∀ i, ∀ q ∈ (c i).domain, (coeff i q).PosDef
  det_eq_one : ∀ i, ∀ q ∈ (c i).domain, (coeff i q).det = 1
  change_coordinates : ∀ i j q, q ∈ (c i).overlapInterior (c j) →
    let J := euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)
    coeff j ((c i).coordinateChange (c j) q) = J.det⁻¹ • (J * coeff i q * Jᵀ)

/-- The standing hypotheses on the surface charts: smooth atlas charts,
oriented transitions, and a cover of the interior. -/
structure OrientedSurfaceCover (c : ι → RelativelyCompactSurfaceChart M) : Prop where
  mem_atlas : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M
  orient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det
  cover : ∀ x ∈ (𝓡∂ 2).interior M, ∃ i, x ∈ (c i).source

theorem OrientedSurfaceCover.of_innerSource
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) : OrientedSurfaceCover c where
  mem_atlas := hc
  orient := horient
  cover x _ := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
    exact ⟨i, (c i).innerSource_subset_source hi⟩

theorem overlap_jacobian_det_pos (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {i j : ι} {q : ChartPlane} (hq : q ∈ (c i).overlapInterior (c j)) :
    0 < (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)).det := by
  obtain ⟨_, B, δ, hδ, hTbd⟩ :=
    RelativelyCompactSurfaceChart.coordinateChange_bounds (c i) (c j) (hc i) (hc j) (horient i j)
  simp only [euclideanJacobian, LinearMap.det_toMatrix]
  exact hδ.trans_le (hTbd _ hq).2

/-- **Constructor.** The determinant-one part of a smooth conductivity
density, restricted to the interior chart domains. -/
def SurfaceConductivityDensity.toInteriorConformalDensity (C : SurfaceConductivityDensity c)
    (hC : C.IsSmooth c) (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det) :
    InteriorConformalDensity c where
  coeff i q := normalizedDensity (C.coeff i q)
  contDiffOn i k l :=
    (hC.normalized_contDiffOn i k l).mono ((c i).domain_subset_coordinateClosure (hc i))
  posDef i q hq := (C.splitting i ((c i).domain_subset_coordinateClosure (hc i) hq)).2.2.1
  det_eq_one i q hq := (C.splitting i ((c i).domain_subset_coordinateClosure (hc i) hq)).2.2.2
  change_coordinates i j q hq := by
    dsimp only
    rw [C.change_coordinates i j q hq,
      normalizedDensity_change_coordinates (overlap_jacobian_det_pos hc horient hq)]

theorem SurfaceConductivityDensity.toInteriorConformalDensity_coeff
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (horient) (i : ι) (q : ChartPlane) :
    (C.toInteriorConformalDensity hC hc horient).coeff i q = normalizedDensity (C.coeff i q) :=
  rfl

/-! ### Isothermal charts -/

/-- An isothermal coordinate for `N` on a ball inside the interior domain of
the surface chart `idx` (the data produced by B4a). -/
structure IsothermalChartData (N : InteriorConformalDensity c) where
  idx : ι
  center : ℂ
  radius : ℝ
  map : ℂ ≃ₜ ℂ
  contDiff_map : ContDiff ℝ 1 map
  contDiff_symm : ContDiff ℝ 1 map.symm
  contDiffOn_map : ContDiffOn ℝ ∞ map (ball center radius)
  ball_subset : ∀ z ∈ ball center radius, chartComplexIso.symm z ∈ (c idx).domain
  isothermal : ∀ z ∈ ball center radius,
    let P := complexRealJacobian (fderiv ℝ map z)
    0 < P.det ∧ P.det⁻¹ • (P * N.coeff idx (chartComplexIso.symm z) * Pᵀ) = 1

namespace IsothermalChartData

variable {N : InteriorConformalDensity c} (D : IsothermalChartData N)

/-- The chart source in `M`. -/
def chartSource : Set M :=
  ((c D.idx).source ∩ (𝓡∂ 2).interior M) ∩
    (c D.idx).coordinates ⁻¹' (chartComplexIso ⁻¹' ball D.center D.radius)

theorem exists_of_mem_target (hc : (c D.idx).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {z : ℂ} (hz : z ∈ D.map.symm ⁻¹' ball D.center D.radius) :
    ∃ x ∈ (c D.idx).source ∩ (𝓡∂ 2).interior M,
      (c D.idx).coordinates x = chartComplexIso.symm (D.map.symm z) ∧
      (c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z)) = x := by
  have hy : chartComplexIso.symm (D.map.symm z) ∈ ((c D.idx).domain : Set ChartPlane) :=
    D.ball_subset _ hz
  rw [← (c D.idx).coordinates_image_source_interior hc] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  refine ⟨x, hx, hxy, ?_⟩
  rw [← hxy]
  exact (c D.idx).coordinates.left_inv (by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c D.idx).source_subset hx.1)

theorem coordinates_continuousOn (d : RelativelyCompactSurfaceChart M) :
    ContinuousOn d.coordinates d.chart.source := by
  have h := d.chart.continuousOn_extend (I := 𝓡∂ 2)
  rwa [OpenPartialHomeomorph.extend_source] at h

/-- The isothermal chart `x ↦ e (chartComplexIso (coordinates x))` on `M`. -/
def toOpenPartialHomeomorph (hc : (c D.idx).chart ∈ atlas (EuclideanHalfSpace 2) M) :
    OpenPartialHomeomorph M ℂ where
  toFun x := D.map (chartComplexIso ((c D.idx).coordinates x))
  invFun z := (c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z))
  source := D.chartSource
  target := D.map.symm ⁻¹' ball D.center D.radius
  map_source' x hx := by
    show D.map.symm (D.map (chartComplexIso ((c D.idx).coordinates x))) ∈ ball D.center D.radius
    rw [D.map.symm_apply_apply]
    exact hx.2
  map_target' z hz := by
    obtain ⟨x, hx, hxy, hinv⟩ := D.exists_of_mem_target hc hz
    show (c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z)) ∈ D.chartSource
    rw [hinv]
    refine ⟨hx, ?_⟩
    show chartComplexIso ((c D.idx).coordinates x) ∈ ball D.center D.radius
    rw [hxy, LinearIsometryEquiv.apply_symm_apply]
    exact hz
  left_inv' x hx := by
    have hx' : x ∈ D.chartSource := hx
    have h : (c D.idx).coordinates.symm ((c D.idx).coordinates x) = x :=
      (c D.idx).coordinates.left_inv (by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
          (c D.idx).source_subset hx'.1.1)
    show (c D.idx).coordinates.symm (chartComplexIso.symm
      (D.map.symm (D.map (chartComplexIso ((c D.idx).coordinates x))))) = x
    rw [D.map.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, h]
  right_inv' z hz := by
    obtain ⟨x, hx, hxy, hinv⟩ := D.exists_of_mem_target hc hz
    show D.map (chartComplexIso ((c D.idx).coordinates
      ((c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z))))) = z
    rw [hinv, hxy, LinearIsometryEquiv.apply_symm_apply, D.map.apply_symm_apply]
  open_source := by
    have hO : IsOpen ((c D.idx).source ∩ (𝓡∂ 2).interior M) :=
      (c D.idx).isOpen_source.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
    exact ((coordinates_continuousOn (c D.idx)).mono
      fun x (hx : x ∈ (c D.idx).source ∩ (𝓡∂ 2).interior M) => (c D.idx).source_subset hx.1)
      |>.isOpen_inter_preimage hO (isOpen_ball.preimage chartComplexIso.continuous)
  open_target := isOpen_ball.preimage D.map.symm.continuous
  continuousOn_toFun := by
    have h := (coordinates_continuousOn (c D.idx)).mono
      fun x (hx : x ∈ D.chartSource) => (c D.idx).source_subset hx.1.1
    exact (D.map.continuous.comp chartComplexIso.continuous).comp_continuousOn h
  continuousOn_invFun := by
    have h := ((c D.idx).continuousOn_coordinateClosure_inverse).mono
      ((c D.idx).domain_subset_coordinateClosure hc)
    refine h.comp (chartComplexIso.symm.continuous.comp D.map.symm.continuous).continuousOn ?_
    intro z hz
    exact D.ball_subset _ hz

theorem toOpenPartialHomeomorph_apply (hc) (x : M) :
    D.toOpenPartialHomeomorph hc x = D.map (chartComplexIso ((c D.idx).coordinates x)) := rfl

theorem toOpenPartialHomeomorph_source (hc) :
    (D.toOpenPartialHomeomorph hc).source = D.chartSource := rfl

theorem toOpenPartialHomeomorph_target (hc) :
    (D.toOpenPartialHomeomorph hc).target = D.map.symm ⁻¹' ball D.center D.radius := rfl

theorem toOpenPartialHomeomorph_symm_apply (hc) (z : ℂ) :
    (D.toOpenPartialHomeomorph hc).symm z =
      (c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z)) := rfl

/-- The isothermal property in chart coordinates. -/
theorem isothermal_coord {y : ChartPlane} (hy : chartComplexIso y ∈ ball D.center D.radius) :
    let P := complexRealJacobian (fderiv ℝ D.map (chartComplexIso y))
    0 < P.det ∧ P.det⁻¹ • (P * N.coeff D.idx y * Pᵀ) = 1 := by
  have h := D.isothermal _ hy
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

end IsothermalChartData

/-- **B4a in surface charts.** Every interior point lies in the source of an
isothermal chart. -/
theorem exists_isothermalChartData (N : InteriorConformalDensity c)
    {i : ι} (hc : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hxs : x ∈ (c i).source) (hxi : x ∈ (𝓡∂ 2).interior M) :
    ∃ D : IsothermalChartData N, D.idx = i ∧ x ∈ D.chartSource := by
  let φ := chartComplexIso
  let q := (c i).coordinates x
  have hq : q ∈ (c i).domain := by
    rw [← SetLike.mem_coe, ← (c i).coordinates_image_source_interior hc]
    exact ⟨x, ⟨hxs, hxi⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := ChartPlane)).1 (c i).domain.isOpen q hq
  have hmaps : ∀ z ∈ ball (φ q) r, φ.symm z ∈ ball q r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    rw [← φ.dist_map, LinearIsometryEquiv.apply_symm_apply]
    exact hz
  have hdom : ∀ z ∈ ball (φ q) r, φ.symm z ∈ (c i).domain := fun z hz => hball (hmaps z hz)
  obtain ⟨s, hs, hsr, e, he, he', heS, hE⟩ := exists_smooth_normalizedConductivityChart
    (A := fun z => N.coeff i (φ.symm z)) hr
    (fun k l => (N.contDiffOn i k l).comp φ.symm.contDiff.contDiffOn hdom)
    (fun z hz => N.posDef i _ (hdom z hz)) (fun z hz => N.det_eq_one i _ (hdom z hz))
  refine ⟨⟨i, φ q, s, e, he, he', heS, fun z hz => hdom z (ball_subset_ball hsr hz), hE⟩,
    rfl, ⟨hxs, hxi⟩, ?_⟩
  show chartComplexIso ((c i).coordinates x) ∈ ball (φ q) s
  exact mem_ball_self hs

/-! ### Holomorphy of transitions -/

/-- **B4c for an interior density.** Transitions between isothermal
coordinates of `N`, taken in two oriented surface charts, are holomorphic on
their natural open domain. (Adapted from
`differentiableOn_surfaceIsothermalTransition`.) -/
theorem differentiableOn_interiorIsothermalTransition (N : InteriorConformalDensity c) {i j : ι}
    (hci : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcj : (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {e₁ e₂ : ℂ ≃ₜ ℂ} (he₁ : Differentiable ℝ e₁) (he₂ : Differentiable ℝ e₂)
    {U₁ U₂ : Set ChartPlane} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : ∀ y ∈ U₁,
      let P := complexRealJacobian (fderiv ℝ e₁ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * N.coeff i y * Pᵀ) = 1)
    (h₂ : ∀ y ∈ U₂,
      let P := complexRealJacobian (fderiv ℝ e₂ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * N.coeff j y * Pᵀ) = 1) :
    let T := (c i).coordinateChange (c j)
    let W := {z : ℂ | chartComplexIso.symm (e₁.symm z) ∈ U₁ ∩ (c i).overlapInterior (c j) ∧
      T (chartComplexIso.symm (e₁.symm z)) ∈ U₂}
    IsOpen W ∧
      DifferentiableOn ℂ (fun z => e₂ (chartComplexIso (T (chartComplexIso.symm (e₁.symm z))))) W := by
  intro T W
  let φ := chartComplexIso
  have hO := (c i).isOpen_overlapInterior (c j) hci
  obtain ⟨hTdiff, B, δ, hδ, hTbd⟩ :=
    RelativelyCompactSurfaceChart.coordinateChange_bounds (c i) (c j) hci hcj horient
  have hW : IsOpen W := by
    have hS : IsOpen (U₁ ∩ ((c i).overlapInterior (c j) ∩ T ⁻¹' U₂)) :=
      hU₁.inter (hTdiff.continuousOn.isOpen_inter_preimage hO hU₂)
    convert hS.preimage (φ.symm.continuous.comp e₁.symm.continuous) using 1
    ext z
    simp [W, φ, and_assoc]
  refine ⟨hW, ?_⟩
  have key : ∀ z ∈ W, ∃ D : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => e₂ (φ (T (φ.symm (e₁.symm z))))) D z ∧
        0 < (complexRealJacobian D).det ∧
        (complexRealJacobian D).det⁻¹ • (complexRealJacobian D * (complexRealJacobian D)ᵀ) = 1 := by
    intro z hz
    obtain ⟨⟨hxU, hxO⟩, hTx⟩ := hz
    have hφx : φ (φ.symm (e₁.symm z)) = e₁.symm z := φ.apply_symm_apply _
    obtain ⟨hP₁, hP₁A⟩ := h₁ _ hxU
    obtain ⟨hP₂, hP₂A⟩ := h₂ _ hTx
    simp only [φ] at hφx
    rw [hφx] at hP₁ hP₁A
    have hD₁ : LinearMap.det ((fderiv ℝ e₁ (e₁.symm z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
      exact hP₁.ne'
    let L₁ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₁).toContinuousLinearEquiv
    have hL₁ : (L₁ : ℂ →L[ℝ] ℂ) = fderiv ℝ e₁ (e₁.symm z) := rfl
    have he₁w : HasFDerivAt e₁ (L₁ : ℂ →L[ℝ] ℂ) (e₁.symm z) := hL₁ ▸ (he₁ _).hasFDerivAt
    have hinv : HasFDerivAt e₁.symm (L₁.symm : ℂ →L[ℝ] ℂ) z :=
      HasFDerivAt.of_local_left_inverse e₁.symm.continuous.continuousAt he₁w
        (Filter.Eventually.of_forall fun y => e₁.apply_symm_apply y)
    have hφs := φ.symm.toContinuousLinearEquiv.hasFDerivAt (x := e₁.symm z)
    have hT := ((hTdiff _ hxO).differentiableAt (hO.mem_nhds hxO)).hasFDerivAt
    have hφ := φ.toContinuousLinearEquiv.hasFDerivAt (x := T (φ.symm (e₁.symm z)))
    have he₂' := (he₂ (φ (T (φ.symm (e₁.symm z))))).hasFDerivAt
    have hτ := he₂'.comp z (hφ.comp z (hT.comp z (hφs.comp z hinv)))
    refine ⟨_, hτ, ?_⟩
    have hK : complexRealJacobian (L₁.symm : ℂ →L[ℝ] ℂ) =
        (complexRealJacobian (fderiv ℝ e₁ (e₁.symm z)))⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      rw [← hL₁, ← complexRealJacobian_comp, L₁.coe_comp_coe_symm, complexRealJacobian_id]
    have hJ : 0 < (euclideanJacobian (fderiv ℝ T (φ.symm (e₁.symm z)))).det := by
      simp only [euclideanJacobian, LinearMap.det_toMatrix]
      exact hδ.trans_le (hTbd _ hxO).2
    have hD : complexRealJacobian
        ((fderiv ℝ e₂ (φ (T (φ.symm (e₁.symm z))))).comp
          ((φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).comp
            ((fderiv ℝ T (φ.symm (e₁.symm z))).comp
              ((φ.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).comp
                (L₁.symm : ℂ →L[ℝ] ℂ))))) =
        complexRealJacobian (fderiv ℝ e₂ (φ (T (φ.symm (e₁.symm z))))) *
          euclideanJacobian (fderiv ℝ T (φ.symm (e₁.symm z))) *
          (complexRealJacobian (fderiv ℝ e₁ (e₁.symm z)))⁻¹ := by
      rw [← complexRealJacobian_chartComplexIso_conj, ← hK, ← complexRealJacobian_comp,
        ← complexRealJacobian_comp]
      rfl
    rw [hD]
    exact push_push_eq_one hP₁ hJ hP₂ hP₁A (N.change_coordinates i j _ hxO) hP₂A
  choose! D hD hDdet hDpush using key
  have hfd : ∀ z ∈ W, fderiv ℝ (fun z => e₂ (φ (T (φ.symm (e₁.symm z))))) z = D z :=
    fun z hz => (hD z hz).fderiv
  apply differentiableOn_isothermal_transition hW
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
  · intro z hz
    rw [hfd z hz]
    exact hDdet z hz
  · intro z hz
    rw [hfd z hz]
    exact hDpush z hz

/-- **Pairwise holomorphy.** The transition between two isothermal charts of
`N` on `M` is holomorphic on its (open) source. -/
theorem IsothermalChartData.differentiableOn_trans {N : InteriorConformalDensity c}
    (hA : OrientedSurfaceCover c) (D D' : IsothermalChartData N) :
    DifferentiableOn ℂ
      ((D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).symm ≫ₕ
        D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx))
      ((D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).symm ≫ₕ
        D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx)).source := by
  set Ψ := D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)
  set Ψ' := D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx)
  have hT := differentiableOn_interiorIsothermalTransition N (hA.mem_atlas D.idx)
    (hA.mem_atlas D'.idx) (hA.orient D.idx D'.idx)
    (D.contDiff_map.differentiable (by norm_num)) (D'.contDiff_map.differentiable (by norm_num))
    (isOpen_ball.preimage chartComplexIso.continuous)
    (isOpen_ball.preimage chartComplexIso.continuous)
    (fun y hy => D.isothermal_coord hy) (fun y hy => D'.isothermal_coord hy)
  refine hT.2.mono ?_
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  obtain ⟨hzt, hzs'⟩ := hz
  obtain ⟨x, hx, hxy, hinv⟩ := D.exists_of_mem_target (hA.mem_atlas D.idx) hzt
  have hΨx : Ψ.symm z = x := hinv
  rw [mem_preimage, hΨx] at hzs'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change chartComplexIso (chartComplexIso.symm (D.map.symm z)) ∈ ball D.center D.radius
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hzt
  · rw [← hxy]
    exact ⟨x, ⟨⟨hx.1, hzs'.1.1⟩, hx.2⟩, rfl⟩
  · change chartComplexIso ((c D'.idx).coordinates
      ((c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z)))) ∈ ball D'.center D'.radius
    rw [hinv]
    exact hzs'.2

/-! ### The Riemann surface -/

variable (M) in
/-- The interior of the surface as an open set. -/
def surfaceInteriorOpens : Opens M :=
  ⟨(𝓡∂ 2).interior M, (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)⟩

/-- The interior of `M`, with the subspace topology, to be equipped with the
conformal structure of `N`. Its points are `{x : M // x ∈ (𝓡∂ 2).interior M}`. -/
@[nolint unusedArguments]
def ConformalInterior (_hA : OrientedSurfaceCover c) (_N : InteriorConformalDensity c) : Type _ :=
  surfaceInteriorOpens M

namespace ConformalInterior

variable (hA : OrientedSurfaceCover c) (N : InteriorConformalDensity c)

instance : TopologicalSpace (ConformalInterior hA N) :=
  inferInstanceAs (TopologicalSpace (surfaceInteriorOpens M))

instance : T2Space (ConformalInterior hA N) :=
  inferInstanceAs (T2Space (surfaceInteriorOpens M))

variable {hA N}

/-- The underlying point of `M`. -/
def val (x : ConformalInterior hA N) : M := Subtype.val (p := (· ∈ surfaceInteriorOpens M)) x

theorem val_mem_interior (x : ConformalInterior hA N) : x.val ∈ (𝓡∂ 2).interior M :=
  Subtype.property (p := (· ∈ surfaceInteriorOpens M)) x

/-- The point of the conformal interior given by an interior point of `M`. -/
def mk (x : M) (hx : x ∈ (𝓡∂ 2).interior M) : ConformalInterior hA N :=
  (⟨x, hx⟩ : surfaceInteriorOpens M)

@[simp] theorem val_mk (x : M) (hx : x ∈ (𝓡∂ 2).interior M) :
    (mk x hx : ConformalInterior hA N).val = x := rfl

theorem continuous_val : Continuous (val : ConformalInterior hA N → M) :=
  continuous_subtype_val

theorem isOpenEmbedding_val : Topology.IsOpenEmbedding (val : ConformalInterior hA N → M) :=
  (surfaceInteriorOpens M).isOpen.isOpenEmbedding_subtypeVal

variable (hA N)

/-- The isothermal chart on the conformal interior. -/
def isothermalChart (D : IsothermalChartData N) (hne : Nonempty (surfaceInteriorOpens M)) :
    OpenPartialHomeomorph (ConformalInterior hA N) ℂ :=
  (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).subtypeRestr hne

theorem isothermalChart_apply (D : IsothermalChartData N) (hne) (x : ConformalInterior hA N) :
    isothermalChart hA N D hne x = D.map (chartComplexIso ((c D.idx).coordinates x.val)) := rfl

theorem isothermalChart_source (D : IsothermalChartData N) (hne) :
    (isothermalChart hA N D hne).source = val ⁻¹' D.chartSource :=
  (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).subtypeRestr_source hne

theorem exists_chartData (x : ConformalInterior hA N) :
    ∃ D : IsothermalChartData N, x.val ∈ D.chartSource := by
  obtain ⟨i, hi⟩ := hA.cover x.val x.val_mem_interior
  obtain ⟨D, -, hD⟩ := exists_isothermalChartData N (hA.mem_atlas i) hi x.val_mem_interior
  exact ⟨D, hD⟩

/-- The chosen isothermal chart data at a point. -/
def chartData (x : ConformalInterior hA N) : IsothermalChartData N :=
  (exists_chartData hA N x).choose

theorem mem_chartData_source (x : ConformalInterior hA N) :
    x.val ∈ (chartData hA N x).chartSource :=
  (exists_chartData hA N x).choose_spec

/-- **The Riemann-surface atlas.** All isothermal charts of `N`. -/
instance instChartedSpace : ChartedSpace ℂ (ConformalInterior hA N) where
  atlas := {Φ | ∃ (D : IsothermalChartData N) (hne : Nonempty (surfaceInteriorOpens M)),
    Φ = isothermalChart hA N D hne}
  chartAt x := isothermalChart hA N (chartData hA N x) ⟨x⟩
  mem_chart_source x := by
    rw [isothermalChart_source]
    exact mem_chartData_source hA N x
  chart_mem_atlas x := ⟨chartData hA N x, ⟨x⟩, rfl⟩

theorem chartAt_eq (x : ConformalInterior hA N) :
    chartAt ℂ x = isothermalChart hA N (chartData hA N x) ⟨x⟩ := rfl

theorem mem_atlas_iff (Φ : OpenPartialHomeomorph (ConformalInterior hA N) ℂ) :
    Φ ∈ atlas ℂ (ConformalInterior hA N) ↔
      ∃ (D : IsothermalChartData N) (hne : Nonempty (surfaceInteriorOpens M)),
        Φ = isothermalChart hA N D hne := Iff.rfl

/-- Transitions of isothermal charts on the conformal interior are
holomorphic, hence analytic, on their sources. -/
theorem contDiffOn_isothermalChart_trans (D D' : IsothermalChartData N)
    (hne : Nonempty (surfaceInteriorOpens M)) :
    ContDiffOn ℂ ⊤ ((isothermalChart hA N D hne).symm ≫ₕ isothermalChart hA N D' hne)
      ((isothermalChart hA N D hne).symm ≫ₕ isothermalChart hA N D' hne).source := by
  set Ψ := D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)
  set Ψ' := D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx)
  have h := Ψ.subtypeRestr_symm_trans_subtypeRestr hne Ψ'
  change ContDiffOn ℂ ⊤ ((Ψ.subtypeRestr hne).symm ≫ₕ Ψ'.subtypeRestr hne)
    ((Ψ.subtypeRestr hne).symm ≫ₕ Ψ'.subtypeRestr hne).source
  rw [h.source_eq]
  have hsub : ((Ψ.symm ≫ₕ Ψ').restr (Ψ.target ∩ Ψ.symm ⁻¹' (surfaceInteriorOpens M))).source ⊆
      (Ψ.symm ≫ₕ Ψ').source := by
    rw [OpenPartialHomeomorph.restr_source]
    exact inter_subset_left
  have hd := (IsothermalChartData.differentiableOn_trans hA D D').mono hsub
  refine (hd.contDiffOn
    ((Ψ.symm ≫ₕ Ψ').restr (Ψ.target ∩ Ψ.symm ⁻¹' (surfaceInteriorOpens M))).open_source).congr ?_
  intro z hz
  exact h.eqOn (by rw [h.source_eq]; exact hz)

/-- **The Riemann surface.** The conformal interior is a complex manifold:
its isothermal transitions are holomorphic. -/
instance instIsManifold : IsManifold 𝓘(ℂ, ℂ) ⊤ (ConformalInterior hA N) := by
  apply isManifold_of_contDiffOn
  rintro Φ Φ' ⟨D, hne, rfl⟩ ⟨D', hne', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, Function.id_comp, Function.comp_id, id_eq]
  exact contDiffOn_isothermalChart_trans hA N D D' hne

end ConformalInterior

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfaceConductivityDensity.toInteriorConformalDensity
#print axioms PLaplaceGenus.exists_isothermalChartData
#print axioms PLaplaceGenus.differentiableOn_interiorIsothermalTransition
#print axioms PLaplaceGenus.IsothermalChartData.differentiableOn_trans
#print axioms PLaplaceGenus.ConformalInterior.instChartedSpace
#print axioms PLaplaceGenus.ConformalInterior.instIsManifold
