import ConformalInterior

/-!
# The Riemann surface of a determinant-one density on an open subset of the interior

The construction of `ConformalInterior.lean`, parametrized by an open set `U` of the surface
contained in the manifold interior.

* `RelativelyCompactSurfaceChart.openDomain d U = d.coordinates '' (d.source ∩ U)`: the chart
  points of `d` whose preimage lies in `U`; open and inside `d.domain` when `U ⊆ interior M`.
* `OpenConformalDensity c U` : chart coefficients smooth, positive definite and of determinant
  one on `(c i).openDomain U`, with the density law on `overlapInterior ∩ openDomain U`.
  `InteriorConformalDensity.toOpen` is the case `U = interior M`.
* `IsothermalOpenChartData N` : an isothermal coordinate on a ball inside `openDomain U`.
* `ConformalOpen hA N` : the subtype `U` with all isothermal charts, a `ChartedSpace ℂ` with
  `IsManifold 𝓘(ℂ, ℂ) ⊤`.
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

namespace RelativelyCompactSurfaceChart

/-- The chart points of `d` whose preimage lies in `U`. -/
def openDomain (d : RelativelyCompactSurfaceChart M) (U : Set M) : Set ChartPlane :=
  d.coordinates '' (d.source ∩ U)

theorem openDomain_subset_domain (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {U : Set M}
    (hU : U ⊆ (𝓡∂ 2).interior M) : d.openDomain U ⊆ (d.domain : Set ChartPlane) := by
  rw [← d.coordinates_image_source_interior hd]
  exact image_mono fun x hx => ⟨hx.1, hU hx.2⟩

theorem isOpen_openDomain (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {U : Set M} (hUo : IsOpen U)
    (hU : U ⊆ (𝓡∂ 2).interior M) : IsOpen (d.openDomain U) := by
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, hx, rfl⟩
  have hsrc := d.source_subset hx.1
  have hdom : d.coordinates x ∈ (d.domain : Set ChartPlane) :=
    d.openDomain_subset_domain hd hU ⟨x, hx, rfl⟩
  have hext : d.coordinates x ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hdom.2
  exact d.chart.extend_image_nhds_mem_nhds_of_mem_interior_range hsrc hext
    ((d.isOpen_source.inter hUo).mem_nhds hx)

theorem coordinates_symm_mem_of_mem_openDomain (d : RelativelyCompactSurfaceChart M)
    {U : Set M} {q : ChartPlane} (hq : q ∈ d.openDomain U) :
    d.coordinates.symm q ∈ d.source ∩ U ∧ d.coordinates (d.coordinates.symm q) = q := by
  obtain ⟨x, hx, rfl⟩ := hq
  have h : d.coordinates.symm (d.coordinates x) = x := d.coordinates.left_inv (by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hx.1)
  rw [h]
  exact ⟨hx, rfl⟩

end RelativelyCompactSurfaceChart

/-- A smooth positive determinant-one contravariant density on an open set `U` of the surface
interior, read in the chart sets `(c i).openDomain U`. -/
structure OpenConformalDensity (c : ι → RelativelyCompactSurfaceChart M) (U : Opens M) where
  subset_interior : (U : Set M) ⊆ (𝓡∂ 2).interior M
  coeff : ι → ChartPlane → Mat₂
  contDiffOn : ∀ i k l, ContDiffOn ℝ ∞ (fun q => coeff i q k l) ((c i).openDomain U)
  posDef : ∀ i, ∀ q ∈ (c i).openDomain U, (coeff i q).PosDef
  det_eq_one : ∀ i, ∀ q ∈ (c i).openDomain U, (coeff i q).det = 1
  change_coordinates : ∀ i j q, q ∈ (c i).overlapInterior (c j) → q ∈ (c i).openDomain U →
    let J := euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)
    coeff j ((c i).coordinateChange (c j) q) = J.det⁻¹ • (J * coeff i q * Jᵀ)

/-- The interior density as an open density on `U = interior M`. -/
def InteriorConformalDensity.toOpen (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (N : InteriorConformalDensity c) : OpenConformalDensity c (surfaceInteriorOpens M) where
  subset_interior := subset_rfl
  coeff := N.coeff
  contDiffOn i k l := (N.contDiffOn i k l).mono ((c i).openDomain_subset_domain (hc i) subset_rfl)
  posDef i q hq := N.posDef i q ((c i).openDomain_subset_domain (hc i) subset_rfl hq)
  det_eq_one i q hq := N.det_eq_one i q ((c i).openDomain_subset_domain (hc i) subset_rfl hq)
  change_coordinates i j q hq _ := N.change_coordinates i j q hq

theorem openDomain_surfaceInterior (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (i : ι) : (c i).openDomain (surfaceInteriorOpens M : Set M) = ((c i).domain : Set _) :=
  (c i).coordinates_image_source_interior (hc i)

/-! ### Isothermal charts -/

/-- An isothermal coordinate for `N` on a ball inside `openDomain U` of the surface chart `idx`. -/
structure IsothermalOpenChartData {U : Opens M} (N : OpenConformalDensity c U) where
  idx : ι
  center : ℂ
  radius : ℝ
  map : ℂ ≃ₜ ℂ
  contDiff_map : ContDiff ℝ 1 map
  contDiff_symm : ContDiff ℝ 1 map.symm
  contDiffOn_map : ContDiffOn ℝ ∞ map (ball center radius)
  ball_subset : ∀ z ∈ ball center radius, chartComplexIso.symm z ∈ (c idx).openDomain U
  isothermal : ∀ z ∈ ball center radius,
    let P := complexRealJacobian (fderiv ℝ map z)
    0 < P.det ∧ P.det⁻¹ • (P * N.coeff idx (chartComplexIso.symm z) * Pᵀ) = 1

namespace IsothermalOpenChartData

variable {U : Opens M} {N : OpenConformalDensity c U} (D : IsothermalOpenChartData N)

/-- The chart source in `M`. -/
def chartSource : Set M :=
  ((c D.idx).source ∩ U) ∩
    (c D.idx).coordinates ⁻¹' (chartComplexIso ⁻¹' ball D.center D.radius)

theorem chartSource_subset : D.chartSource ⊆ U := fun _ hx => hx.1.2

theorem exists_of_mem_target {z : ℂ} (hz : z ∈ D.map.symm ⁻¹' ball D.center D.radius) :
    ∃ x ∈ (c D.idx).source ∩ (U : Set M),
      (c D.idx).coordinates x = chartComplexIso.symm (D.map.symm z) ∧
      (c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z)) = x := by
  obtain ⟨hx, hxy⟩ := (c D.idx).coordinates_symm_mem_of_mem_openDomain (D.ball_subset _ hz)
  exact ⟨_, hx, hxy, rfl⟩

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
    obtain ⟨x, hx, hxy, hinv⟩ := D.exists_of_mem_target hz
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
    obtain ⟨x, hx, hxy, hinv⟩ := D.exists_of_mem_target hz
    show D.map (chartComplexIso ((c D.idx).coordinates
      ((c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z))))) = z
    rw [hinv, hxy, LinearIsometryEquiv.apply_symm_apply, D.map.apply_symm_apply]
  open_source := by
    have hO : IsOpen ((c D.idx).source ∩ (U : Set M)) := (c D.idx).isOpen_source.inter U.isOpen
    exact ((IsothermalChartData.coordinates_continuousOn (c D.idx)).mono
      fun x (hx : x ∈ (c D.idx).source ∩ (U : Set M)) => (c D.idx).source_subset hx.1)
      |>.isOpen_inter_preimage hO (isOpen_ball.preimage chartComplexIso.continuous)
  open_target := isOpen_ball.preimage D.map.symm.continuous
  continuousOn_toFun := by
    have h := (IsothermalChartData.coordinates_continuousOn (c D.idx)).mono
      fun x (hx : x ∈ D.chartSource) => (c D.idx).source_subset hx.1.1
    exact (D.map.continuous.comp chartComplexIso.continuous).comp_continuousOn h
  continuousOn_invFun := by
    have h := ((c D.idx).continuousOn_coordinateClosure_inverse).mono
      (((c D.idx).openDomain_subset_domain hc N.subset_interior).trans
        ((c D.idx).domain_subset_coordinateClosure hc))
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

theorem mem_openDomain {y : ChartPlane} (hy : chartComplexIso y ∈ ball D.center D.radius) :
    y ∈ (c D.idx).openDomain U := by
  have h := D.ball_subset _ hy
  rwa [LinearIsometryEquiv.symm_apply_apply] at h

end IsothermalOpenChartData

/-- **B4a in surface charts, open version.** Every point of `U` lies in the source of an
isothermal chart. -/
theorem exists_isothermalOpenChartData {U : Opens M} (N : OpenConformalDensity c U)
    {i : ι} (hc : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hxs : x ∈ (c i).source) (hxU : x ∈ U) :
    ∃ D : IsothermalOpenChartData N, D.idx = i ∧ x ∈ D.chartSource := by
  let φ := chartComplexIso
  let q := (c i).coordinates x
  have hq : q ∈ (c i).openDomain U := ⟨x, ⟨hxs, hxU⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff (α := ChartPlane)).1
    ((c i).isOpen_openDomain hc U.isOpen N.subset_interior) q hq
  have hmaps : ∀ z ∈ ball (φ q) r, φ.symm z ∈ ball q r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    rw [← φ.dist_map, LinearIsometryEquiv.apply_symm_apply]
    exact hz
  have hdom : ∀ z ∈ ball (φ q) r, φ.symm z ∈ (c i).openDomain U := fun z hz => hball (hmaps z hz)
  obtain ⟨s, hs, hsr, e, he, he', heS, hE⟩ := exists_smooth_normalizedConductivityChart
    (A := fun z => N.coeff i (φ.symm z)) hr
    (fun k l => (N.contDiffOn i k l).comp φ.symm.contDiff.contDiffOn hdom)
    (fun z hz => N.posDef i _ (hdom z hz)) (fun z hz => N.det_eq_one i _ (hdom z hz))
  refine ⟨⟨i, φ q, s, e, he, he', heS, fun z hz => hdom z (ball_subset_ball hsr hz), hE⟩,
    rfl, ⟨hxs, hxU⟩, ?_⟩
  show chartComplexIso ((c i).coordinates x) ∈ ball (φ q) s
  exact mem_ball_self hs

/-! ### Holomorphy of transitions -/

/-- **B4c for an open density.** Transitions between isothermal coordinates of `N`, taken in two
oriented surface charts, are holomorphic on their natural open domain. -/
theorem differentiableOn_openIsothermalTransition {U : Opens M} (N : OpenConformalDensity c U)
    {i j : ι}
    (hci : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcj : (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {e₁ e₂ : ℂ ≃ₜ ℂ} (he₁ : Differentiable ℝ e₁) (he₂ : Differentiable ℝ e₂)
    {U₁ U₂ : Set ChartPlane} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hU₁N : U₁ ⊆ (c i).openDomain U)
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
    exact push_push_eq_one hP₁ hJ hP₂ hP₁A (N.change_coordinates i j _ hxO (hU₁N hxU)) hP₂A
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

/-- **Pairwise holomorphy.** The transition between two isothermal charts of `N` on `M` is
holomorphic on its (open) source. -/
theorem IsothermalOpenChartData.differentiableOn_trans {U : Opens M}
    {N : OpenConformalDensity c U}
    (hA : OrientedSurfaceCover c) (D D' : IsothermalOpenChartData N) :
    DifferentiableOn ℂ
      ((D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).symm ≫ₕ
        D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx))
      ((D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).symm ≫ₕ
        D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx)).source := by
  set Ψ := D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)
  set Ψ' := D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx)
  have hT := differentiableOn_openIsothermalTransition N (hA.mem_atlas D.idx)
    (hA.mem_atlas D'.idx) (hA.orient D.idx D'.idx)
    (D.contDiff_map.differentiable (by norm_num)) (D'.contDiff_map.differentiable (by norm_num))
    (isOpen_ball.preimage chartComplexIso.continuous)
    (isOpen_ball.preimage chartComplexIso.continuous)
    (fun y hy => D.mem_openDomain hy)
    (fun y hy => D.isothermal_coord hy) (fun y hy => D'.isothermal_coord hy)
  refine hT.2.mono ?_
  intro z hz
  rw [OpenPartialHomeomorph.trans_source] at hz
  obtain ⟨hzt, hzs'⟩ := hz
  obtain ⟨x, hx, hxy, hinv⟩ := D.exists_of_mem_target hzt
  have hΨx : Ψ.symm z = x := hinv
  rw [mem_preimage, hΨx] at hzs'
  have hxint : x ∈ (𝓡∂ 2).interior M := N.subset_interior hx.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change chartComplexIso (chartComplexIso.symm (D.map.symm z)) ∈ ball D.center D.radius
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hzt
  · rw [← hxy]
    exact ⟨x, ⟨⟨hx.1, hzs'.1.1⟩, hxint⟩, rfl⟩
  · change chartComplexIso ((c D'.idx).coordinates
      ((c D.idx).coordinates.symm (chartComplexIso.symm (D.map.symm z)))) ∈ ball D'.center D'.radius
    rw [hinv]
    exact hzs'.2

/-! ### The Riemann surface -/

/-- The open set `U`, with the subspace topology, to be equipped with the conformal structure
of `N`. Its points are `{x : M // x ∈ U}`. -/
@[nolint unusedArguments]
def ConformalOpen {U : Opens M} (_hA : OrientedSurfaceCover c) (_N : OpenConformalDensity c U) :
    Type _ :=
  U

namespace ConformalOpen

variable {U : Opens M} (hA : OrientedSurfaceCover c) (N : OpenConformalDensity c U)

instance : TopologicalSpace (ConformalOpen hA N) :=
  inferInstanceAs (TopologicalSpace U)

instance : T2Space (ConformalOpen hA N) :=
  inferInstanceAs (T2Space U)

variable {hA N}

/-- The underlying point of `M`. -/
def val (x : ConformalOpen hA N) : M := Subtype.val (p := (· ∈ U)) x

theorem val_mem (x : ConformalOpen hA N) : x.val ∈ U :=
  Subtype.property (p := (· ∈ U)) x

theorem val_mem_interior (x : ConformalOpen hA N) : x.val ∈ (𝓡∂ 2).interior M :=
  N.subset_interior x.val_mem

/-- The point of the conformal open set given by a point of `U`. -/
def mk (x : M) (hx : x ∈ U) : ConformalOpen hA N := (⟨x, hx⟩ : U)

@[simp] theorem val_mk (x : M) (hx : x ∈ U) : (mk x hx : ConformalOpen hA N).val = x := rfl

@[simp] theorem mk_val (x : ConformalOpen hA N) : mk x.val x.val_mem = x := rfl

theorem val_injective : Function.Injective (val : ConformalOpen hA N → M) :=
  Subtype.val_injective

theorem continuous_val : Continuous (val : ConformalOpen hA N → M) :=
  continuous_subtype_val

theorem isOpenEmbedding_val : Topology.IsOpenEmbedding (val : ConformalOpen hA N → M) :=
  U.isOpen.isOpenEmbedding_subtypeVal

variable (hA N)

/-- The isothermal chart on the conformal open set. -/
def isothermalChart (D : IsothermalOpenChartData N) (hne : Nonempty U) :
    OpenPartialHomeomorph (ConformalOpen hA N) ℂ :=
  (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).subtypeRestr hne

theorem isothermalChart_apply (D : IsothermalOpenChartData N) (hne) (x : ConformalOpen hA N) :
    isothermalChart hA N D hne x = D.map (chartComplexIso ((c D.idx).coordinates x.val)) := rfl

theorem isothermalChart_source (D : IsothermalOpenChartData N) (hne) :
    (isothermalChart hA N D hne).source = val ⁻¹' D.chartSource :=
  (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).subtypeRestr_source hne

theorem exists_chartData (x : ConformalOpen hA N) :
    ∃ D : IsothermalOpenChartData N, x.val ∈ D.chartSource := by
  obtain ⟨i, hi⟩ := hA.cover x.val x.val_mem_interior
  obtain ⟨D, -, hD⟩ := exists_isothermalOpenChartData N (hA.mem_atlas i) hi x.val_mem
  exact ⟨D, hD⟩

/-- The chosen isothermal chart data at a point. -/
def chartData (x : ConformalOpen hA N) : IsothermalOpenChartData N :=
  (exists_chartData hA N x).choose

theorem mem_chartData_source (x : ConformalOpen hA N) :
    x.val ∈ (chartData hA N x).chartSource :=
  (exists_chartData hA N x).choose_spec

/-- **The Riemann-surface atlas.** All isothermal charts of `N`. -/
instance instChartedSpace : ChartedSpace ℂ (ConformalOpen hA N) where
  atlas := {Φ | ∃ (D : IsothermalOpenChartData N) (hne : Nonempty U),
    Φ = isothermalChart hA N D hne}
  chartAt x := isothermalChart hA N (chartData hA N x) ⟨x⟩
  mem_chart_source x := by
    rw [isothermalChart_source]
    exact mem_chartData_source hA N x
  chart_mem_atlas x := ⟨chartData hA N x, ⟨x⟩, rfl⟩

theorem chartAt_eq (x : ConformalOpen hA N) :
    chartAt ℂ x = isothermalChart hA N (chartData hA N x) ⟨x⟩ := rfl

theorem mem_atlas_iff (Φ : OpenPartialHomeomorph (ConformalOpen hA N) ℂ) :
    Φ ∈ atlas ℂ (ConformalOpen hA N) ↔
      ∃ (D : IsothermalOpenChartData N) (hne : Nonempty U),
        Φ = isothermalChart hA N D hne := Iff.rfl

/-- Transitions of isothermal charts on the conformal open set are holomorphic, hence analytic,
on their sources. -/
theorem contDiffOn_isothermalChart_trans (D D' : IsothermalOpenChartData N) (hne : Nonempty U) :
    ContDiffOn ℂ ⊤ ((isothermalChart hA N D hne).symm ≫ₕ isothermalChart hA N D' hne)
      ((isothermalChart hA N D hne).symm ≫ₕ isothermalChart hA N D' hne).source := by
  set Ψ := D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)
  set Ψ' := D'.toOpenPartialHomeomorph (hA.mem_atlas D'.idx)
  have h := Ψ.subtypeRestr_symm_trans_subtypeRestr hne Ψ'
  change ContDiffOn ℂ ⊤ ((Ψ.subtypeRestr hne).symm ≫ₕ Ψ'.subtypeRestr hne)
    ((Ψ.subtypeRestr hne).symm ≫ₕ Ψ'.subtypeRestr hne).source
  rw [h.source_eq]
  have hsub : ((Ψ.symm ≫ₕ Ψ').restr (Ψ.target ∩ Ψ.symm ⁻¹' U)).source ⊆
      (Ψ.symm ≫ₕ Ψ').source := by
    rw [OpenPartialHomeomorph.restr_source]
    exact inter_subset_left
  have hd := (IsothermalOpenChartData.differentiableOn_trans hA D D').mono hsub
  refine (hd.contDiffOn
    ((Ψ.symm ≫ₕ Ψ').restr (Ψ.target ∩ Ψ.symm ⁻¹' U)).open_source).congr ?_
  intro z hz
  exact h.eqOn (by rw [h.source_eq]; exact hz)

/-- **The Riemann surface.** The conformal open set is a complex manifold: its isothermal
transitions are holomorphic. -/
instance instIsManifold : IsManifold 𝓘(ℂ, ℂ) ⊤ (ConformalOpen hA N) := by
  apply isManifold_of_contDiffOn
  rintro Φ Φ' ⟨D, hne, rfl⟩ ⟨D', hne', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, Function.id_comp, Function.comp_id, id_eq]
  exact contDiffOn_isothermalChart_trans hA N D D' hne

end ConformalOpen

end PLaplaceGenus

#print axioms PLaplaceGenus.InteriorConformalDensity.toOpen
#print axioms PLaplaceGenus.exists_isothermalOpenChartData
#print axioms PLaplaceGenus.differentiableOn_openIsothermalTransition
#print axioms PLaplaceGenus.IsothermalOpenChartData.differentiableOn_trans
#print axioms PLaplaceGenus.ConformalOpen.instChartedSpace
#print axioms PLaplaceGenus.ConformalOpen.instIsManifold
