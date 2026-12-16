import GNImmersionProved
import SurfaceJetsFromSmooth
import SurfacePartition
import SurfaceDevelopingOrientationSign
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Developing data of an oriented surface from the Gunning–Narasimhan immersion

For a compact connected surface `M` with nonempty boundary and an admissible oriented finite chart
family `c` (atlas charts, positive transition Jacobians, half-radius sources covering `M`):

* `exists_areaForm_of_orientedAtlas`: `M` carries a smooth area form (`AreaFormOn HS M univ`),
  glued from the pulled-back plane forms `dx ∧ dy` of the charts of `c`;
* `exists_immersion_of_areaForm`: the proved GN immersion of the punctured double, restricted to
  the front copy of `M`, is a smooth immersion `M → ℝ²` (any smooth metric may be installed);
* `exists_orientationLift_of_immersion`: a smooth immersion `K : M → ℝ²` orients `M` so that `K`
  is orientation preserving at every point (chart signs = signs of the chart Jacobians of `K`);
* `chartDet_uniform_sign`: the `c`-chart Jacobians of an immersion have one common sign; after a
  plane reflection they are positive;
* `exists_positiveDeveloping_of_orientedAtlas`: the packaged developing data used by the transfer
  premises of the reconstruction (orientation lift, smooth `K`, orientation preservation,
  positive `c`-chart Jacobians in `fderiv` form).

This module deliberately avoids `SurfaceFlatInducedMetric` (whose closure declares
`PLaplaceGenus.continuous_euclideanJacobian`, clashing with `SurfacePulledCoeffRegular` in the
reconstruction callers), so it can be imported together with `ReconstructionCallersAnyAtlas`.
-/

noncomputable section

open Set Function Topology Bundle Filter TauCeti
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

namespace PLaplaceGenus.ImmersionGlue

open PLaplaceGenus.SurfaceDouble SurfaceExtension RelativelyCompactSurfaceChart

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IE" => (𝓡 2)

/-! ## The plane area form -/

/-- `dx ∧ dy` on the plane. -/
def planeForm : E →L[ℝ] E →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).smulRight (EuclideanSpace.proj (1 : Fin 2)) -
    (EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ).smulRight (EuclideanSpace.proj (0 : Fin 2))

theorem planeForm_apply (v w : E) : planeForm v w = v 0 * w 1 - v 1 * w 0 := by
  simp [planeForm]

theorem planeForm_map (T : E →L[ℝ] E) (a b : E) :
    planeForm (T a) (T b) = T.det * planeForm a b := by
  have hdecomp : ∀ v : E, T v = v 0 • T (EuclideanSpace.single 0 1) +
      v 1 • T (EuclideanSpace.single 1 1) := by
    intro v
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp only [map_add, map_smul]
  have hdet : T.det = T (EuclideanSpace.single 0 1) 0 * T (EuclideanSpace.single 1 1) 1 -
      T (EuclideanSpace.single 1 1) 0 * T (EuclideanSpace.single 0 1) 1 := by
    unfold ContinuousLinearMap.det
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [planeForm_apply, planeForm_apply, hdecomp a, hdecomp b, hdet]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem planeForm_skew (v w : E) : planeForm v w = -planeForm w v := by
  rw [planeForm_apply, planeForm_apply]; ring

theorem planeForm_basis : planeForm (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = 1 := by
  rw [planeForm_apply]; simp

theorem mvfderiv_coord (y : E) (i : Fin 2) (v : E) :
    mvfderiv IE (fun y : E => y i) y v = v i := by
  have hf : (fun y : E => y i) = ⇑(EuclideanSpace.proj i : E →L[ℝ] ℝ) := rfl
  rw [mvfderiv_eq_fderiv, hf, ContinuousLinearMap.fderiv]
  rfl

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The plane area form as a smooth area form on the model plane. -/
def planeArea : AreaFormOn IE E univ where
  form _ := planeForm
  skew _ _ v w := planeForm_skew v w
  nonzero _ _ h := by
    have h' := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ =>
      L (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) h
    simp only [planeForm_basis, zero_apply] at h'
    exact one_ne_zero h'
  smooth := by
    have h0 : ContMDiff IE 𝓘(ℝ) ∞ (fun y : E => y 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).contDiff.contMDiff
    have h1 : ContMDiff IE 𝓘(ℝ) ∞ (fun y : E => y 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ).contDiff.contMDiff
    have h := ((contMDiff_differentialProduct (I := IE) h0 h1).sub_section
      (contMDiff_differentialProduct (I := IE) h1 h0)).contMDiffOn (s := univ)
    have key : ∀ y : E, differentialProduct (I := IE) (fun y : E => y 0) (fun y => y 1) y -
        differentialProduct (I := IE) (fun y : E => y 1) (fun y => y 0) y = planeForm := by
      intro y
      refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
      have e : (differentialProduct (I := IE) (fun y : E => y 0) (fun y => y 1) y -
          differentialProduct (I := IE) (fun y : E => y 1) (fun y => y 0) y) v w =
          mvfderiv IE (fun y : E => y 0) y v * mvfderiv IE (fun y : E => y 1) y w -
          mvfderiv IE (fun y : E => y 1) y v * mvfderiv IE (fun y : E => y 0) y w := rfl
      rw [e, mvfderiv_coord, mvfderiv_coord, mvfderiv_coord, mvfderiv_coord]
      exact (planeForm_apply v w).symm
    simp only [Pi.sub_apply, key] at h
    exact h

/-! ## The area form of an oriented admissible family -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The pulled-back plane form on the source of a chart. -/
def chartArea (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) :
    AreaFormOn HS M c.source :=
  planeArea.pullback (f := (c.coordinates : M → E)) c.isOpen_source isOpen_univ
    ((c.chart.contMDiffOn_extend (IsManifold.subset_maximalAtlas (I := HS) (n := ∞) hc)).mono
      c.source_subset)
    (mapsTo_univ _ _)
    (fun _ hx => (isInvertible_mfderiv_extend
      (IsManifold.subset_maximalAtlas (I := HS) (n := 1) hc) (c.source_subset hx)).surjective)

theorem chartArea_form_apply (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (x : M) (v w : TangentSpace HS x) :
    (chartArea c hc).form x v w =
      planeForm (mfderiv HS IE (c.coordinates : M → E) x v)
        (mfderiv HS IE (c.coordinates : M → E) x w) := rfl

set_option maxHeartbeats 2000000 in
/-- On an overlap, the derivative of the second chart is the within-range derivative of the
transition composed with the derivative of the first. -/
theorem mfderiv_coordinates_eq_comp (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas H M) (hd : d.chart ∈ atlas H M) {x : M}
    (hxc : x ∈ c.chart.source) (hxd : x ∈ d.chart.source) :
    mfderiv HS IE (d.coordinates : M → E) x =
      (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source (c.coordinates x)).comp
        (mfderiv HS IE (c.coordinates : M → E) x) := by
  have he := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) hc
  have hd' := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) hd
  set φ := c.coordinateChange d
  set q := c.coordinates x
  have hq : q ∈ φ.source := by
    change c.chart.extend HS x ∈ ((HS).extendCoordChange c.chart d.chart).source
    rw [← c.chart.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hxc, hxd⟩
  have hφ := (HS).contDiffOn_extendCoordChange he hd'
  have hN := (HS).extendCoordChange_source_mem_nhdsWithin hq
  have hU := (HS).uniqueDiffOn _ (mem_range_self (c.chart x))
  have hDs : DifferentiableWithinAt ℝ φ φ.source q := (hφ q hq).differentiableWithinAt (by simp)
  have hDr : DifferentiableWithinAt ℝ φ (range HS) q :=
    hDs.mono_of_mem_nhdsWithin hN
  have hEq : fderivWithin ℝ φ (range HS) q = fderivWithin ℝ φ φ.source q :=
    fderivWithin_of_mem_nhdsWithin hN hU hDs
  -- `d.coordinates = φ ∘ c.coordinates` near `x`
  have hev : (d.coordinates : M → E) =ᶠ[𝓝 x] φ ∘ (c.coordinates : M → E) := by
    filter_upwards [c.chart.open_source.mem_nhds hxc] with y hy
    change d.coordinates y = d.coordinates (c.coordinates.symm (c.coordinates y))
    have hy' : y ∈ c.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hy
    rw [c.coordinates.left_inv hy']
  have hcD : MDifferentiableWithinAt HS IE (c.coordinates : M → E) univ x :=
    ((c.chart.mdifferentiableAt_extend (IsManifold.subset_maximalAtlas (I := HS) (n := 1) hc)
      hxc)).mdifferentiableWithinAt
  have hφD : MDifferentiableWithinAt IE IE φ (range HS) q :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hDr
  have hmaps : MapsTo (c.coordinates : M → E) univ (range HS) := by
    intro y _
    change (HS) (c.chart y) ∈ range HS
    exact mem_range_self _
  have hcomp := mfderivWithin_comp x hφD hcD
    (show (univ : Set M) ⊆ (c.coordinates : M → E) ⁻¹' range HS from fun y hy => hmaps hy)
    (uniqueMDiffWithinAt_univ HS)
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderivWithin_eq_fderivWithin, hEq] at hcomp
  rw [hev.mfderiv_eq, hcomp]
  exact ContinuousLinearMap.ext fun _ => rfl

theorem chartArea_overlap (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas H M) (hd : d.chart ∈ atlas H M)
    (horient : ∀ q ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source q).det)
    (x : M) (hxc : x ∈ c.source) (hxd : x ∈ d.source) :
    SameOrientation ((chartArea d hd).form x) ((chartArea c hc).form x) := by
  have hq : c.coordinates x ∈ (c.coordinateChange d).source := by
    change c.chart.extend HS x ∈ ((HS).extendCoordChange c.chart d.chart).source
    rw [← c.chart.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨c.source_subset hxc, d.source_subset hxd⟩
  refine ⟨_, horient _ hq, ?_⟩
  ext v w
  rw [smul_apply, smul_apply, chartArea_form_apply, chartArea_form_apply,
    mfderiv_coordinates_eq_comp c d hc hd (c.source_subset hxc) (d.source_subset hxd), smul_eq_mul]
  exact planeForm_map _ (mfderiv HS IE (c.coordinates : M → E) x v)
    (mfderiv HS IE (c.coordinates : M → E) x w)

/-- **The area form of an oriented admissible family.** -/
theorem exists_areaForm_of_orientedAtlas [T2Space M] [CompactSpace M] {ι : Type} [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M} (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) :
    Nonempty (AreaFormOn HS M univ) := by
  have hcov : (univ : Set M) ⊆ ⋃ i, (c i).source := by
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  obtain ⟨G, -⟩ := AreaFormOn.glueFinite (fun i => (c i).source) (fun i => (c i).isOpen_source)
    hcov (fun i => chartArea (c i) (hc i))
    (fun i j x hi hj => chartArea_overlap (c j) (c i) (hc j) (hc i) (horient j i) x hj hi)
  exact ⟨G⟩

/-! ## An immersion of `M` into the plane from the GN immersion of the double -/

/-- **A smooth immersion `M → ℝ²`.** The Gunning–Narasimhan immersion of the punctured double,
restricted to the retained front copy of `M`. Any smooth metric `gM` serves to install the bundle
metric that the readout of the double uses. -/
theorem exists_immersion_of_areaForm [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [Nonempty (Boundary M)]
    (gM : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (A : AreaFormOn HS M univ) :
    ∃ K : M → E, ContMDiff HS IE ∞ K ∧ ∀ x, Injective (mfderiv HS IE K x) := by
  let : RiemannianBundle (TangentSpace HS : M → Type) := ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle HS ∞ E (TangentSpace HS : M → Type) :=
    ⟨⟨gM.inner, gM.contMDiff, fun _ _ _ => rfl⟩⟩
  obtain ⟨d⟩ := SurfaceExtension.nonempty_data (M := M)
  let b : Boundary M := Classical.choice inferInstance
  obtain ⟨-, -, -, -, -, -, -, -, κ, -, hκ, hImm, -⟩ :=
    PLaplaceGenus.ComplexAtlas.GNReadout.exists_readout_puncturedDouble_proved d A b
  refine ⟨κ ∘ retainedFront d b, hκ.comp (retainedFront_smooth d b), fun x => ?_⟩
  rw [mfderiv_comp x (hκ.mdifferentiableAt (by simp))
    ((retainedFront_smooth d b).mdifferentiableAt (by simp))]
  exact (hImm _).comp (retainedFront_mfderiv_injective d b x)

/-! ## The orientation of an immersed surface -/

/-- The chart reading of the derivative of `K` in the preferred chart at `α`. -/
abbrev prefRead (K : M → E) (α x : M) : E →L[ℝ] E :=
  fderivWithin ℝ (K ∘ (extChartAt HS α).symm) (range HS) (extChartAt HS α x)

theorem prefRead_eq (K : M → E) {α x : M} (hx : x ∈ (chartAt H α).source) :
    prefRead K α x =
      ((mfderiv HS IE K x).comp (tangentCoordChange HS α x x) : E →L[ℝ] E) :=
  fderivWithin_comp_extChartAt_symm α (by simpa only [extChartAt_source] using hx)

theorem injective_tangentCoordChange {α x : M} (hx : x ∈ (chartAt H α).source) :
    Injective (tangentCoordChange HS α x x) := by
  intro v w h
  have hx' : x ∈ (extChartAt HS α).source := by simpa only [extChartAt_source] using hx
  have hxx := mem_extChartAt_source (I := HS) x
  have key (u : E) : tangentCoordChange HS x α x (tangentCoordChange HS α x x u) = u := by
    rw [tangentCoordChange_comp ⟨⟨hx', hxx⟩, hx'⟩, tangentCoordChange_self hx']
  rw [← key v, ← key w, h]

theorem prefRead_det_ne_zero (K : M → E) (hImm : ∀ x, Injective (mfderiv HS IE K x))
    {α x : M} (hx : x ∈ (chartAt H α).source) : (prefRead K α x).det ≠ 0 := by
  intro h0
  have hinj : Injective (prefRead K α x) := by
    rw [prefRead_eq K hx]
    exact (hImm x).comp (injective_tangentCoordChange hx)
  have hker := (LinearMap.det_eq_zero_iff_ker_ne_bot).1 h0
  exact hker (LinearMap.ker_eq_bot.mpr hinj)

theorem continuousOn_prefRead_det (K : M → E) (hK : ContMDiff HS IE ∞ K) (α : M) :
    ContinuousOn (fun x => (prefRead K α x).det) (chartAt H α).source := by
  set T := (extChartAt HS α).target
  have hG : ContDiffOn ℝ ∞ (K ∘ (extChartAt HS α).symm) T :=
    (hK.comp_contMDiffOn (contMDiffOn_extChartAt_symm α)).contDiffOn
  have hcont : ContinuousOn (fun q => fderivWithin ℝ (K ∘ (extChartAt HS α).symm) T q) T :=
    hG.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target α) (by simp)
  have hmaps : MapsTo (extChartAt HS α) (chartAt H α).source T := by
    intro x hx
    exact (extChartAt HS α).map_source (by simpa only [extChartAt_source] using hx)
  have hce : ContinuousOn (extChartAt HS α) (chartAt H α).source := by
    simpa only [extChartAt_source] using continuousOn_extChartAt (I := HS) α
  have hcomp := hcont.comp hce hmaps
  have hcomp' := (ContinuousLinearMap.continuous_det).comp_continuousOn hcomp
  refine hcomp'.congr fun x hx => ?_
  have hq := hmaps hx
  have hN := extChartAt_target_mem_nhdsWithin_of_mem (I := HS) hq
  have hU := (HS).uniqueDiffOn _ (extChartAt_target_subset_range α hq)
  have hD := (hG _ hq).differentiableWithinAt (by simp)
  simp only [Function.comp_apply, prefRead]
  rw [fderivWithin_of_mem_nhdsWithin hN hU hD]

/-- **The orientation of an immersed surface.** A smooth immersion `K : M → ℝ²` orients `M`:
the chart signs are the signs of the chart Jacobians of `K`, and `K` preserves orientation. -/
theorem exists_orientationLift_of_immersion (K : M → E) (hK : ContMDiff HS IE ∞ K)
    (hImm : ∀ x, Injective (mfderiv HS IE K x)) :
    ∃ l : Manifold.OrientationLift HS M (Fin 2),
      ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
        standardDevelopingOrientation K x := by
  classical
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let s (α : M) (x : (chartAt H α).source) : ℤˣ :=
    if 0 < (prefRead K α x.val).det then 1 else -1
  have hs_pos (α : M) (x : (chartAt H α).source) :
      0 < ((s α x : ℤ) : ℝ) * (prefRead K α x.val).det := by
    by_cases h : 0 < (prefRead K α x.val).det
    · rw [show s α x = 1 from ite_eq_left_of_eq_true _ _ (eq_true h)]
      simp only [Units.val_one, Int.cast_one, one_mul]; exact h
    · have hne := prefRead_det_ne_zero K hImm x.property
      have hlt : (prefRead K α x.val).det < 0 := lt_of_le_of_ne (not_lt.mp h) hne
      rw [show s α x = -1 from ite_eq_right_of_eq_false _ _ (eq_false h)]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
  let l : Manifold.OrientationLift HS M (Fin 2) :=
    { modelOrientation := B.orientation
      card_eq := by simp
      sign := s
      locallyConstant_sign := by
        intro α
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        have hcont : ContinuousAt (fun y : (chartAt H α).source => (prefRead K α y.val).det) x :=
          ((continuousOn_prefRead_det K hK α).comp_continuous continuous_subtype_val
            (fun y => y.property)).continuousAt
        by_cases h : 0 < (prefRead K α x.val).det
        · filter_upwards [hcont.eventually (lt_mem_nhds h)] with y hy
          rw [show s α y = 1 from ite_eq_left_of_eq_true _ _ (eq_true hy),
            show s α x = 1 from ite_eq_left_of_eq_true _ _ (eq_true h)]
        · have hne := prefRead_det_ne_zero K hImm x.property
          have hlt : (prefRead K α x.val).det < 0 := lt_of_le_of_ne (not_lt.mp h) hne
          filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with y hy
          rw [show s α y = -1 from ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hy.le)),
            show s α x = -1 from ite_eq_right_of_eq_false _ _ (eq_false h)]
      compatible := by
        intro α β x hα hβ
        have hα' : x ∈ (extChartAt HS α).source := by simpa only [extChartAt_source] using hα
        have hβ' : x ∈ (extChartAt HS β).source := by simpa only [extChartAt_source] using hβ
        have hxx := mem_extChartAt_source (I := HS) x
        set T := tangentCoordChange HS α β x
        have hT : fderivWithin ℝ (extChartAt HS β ∘ (extChartAt HS α).symm) (range HS)
            (extChartAt HS α x) = T := rfl
        have hcc : (tangentCoordChange HS β x x).comp T = tangentCoordChange HS α x x := by
          refine ContinuousLinearMap.ext fun v => ?_
          exact tangentCoordChange_comp ⟨⟨hα', hβ'⟩, hxx⟩
        have hrel : prefRead K α x = (prefRead K β x).comp T := by
          rw [prefRead_eq K hα, prefRead_eq K hβ, ContinuousLinearMap.comp_assoc, hcc]
        have hdet : (prefRead K α x).det = (prefRead K β x).det * T.det := by
          rw [hrel]
          simp only [ContinuousLinearMap.det]
          exact LinearMap.det_comp _ _
        have h1 : 0 < ((s α ⟨x, hα⟩ : ℤ) : ℝ) * (prefRead K α x).det := hs_pos α ⟨x, hα⟩
        have h2 : 0 < ((s β ⟨x, hβ⟩ : ℤ) : ℝ) * (prefRead K β x).det := hs_pos β ⟨x, hβ⟩
        have hsq : ((s β ⟨x, hβ⟩ : ℤ) : ℝ) * ((s β ⟨x, hβ⟩ : ℤ) : ℝ) = 1 := by
          rcases Int.units_eq_one_or (s β ⟨x, hβ⟩) with h | h <;> simp [h]
        rw [hT]
        rw [hdet] at h1
        by_contra hneg'
        have hneg := not_lt.mp hneg'
        have hprod : (((s α ⟨x, hα⟩ : ℤ) : ℝ) * ((s β ⟨x, hβ⟩ : ℤ) : ℝ) * T.det) *
            (((s β ⟨x, hβ⟩ : ℤ) : ℝ) * (prefRead K β x).det) =
            ((s α ⟨x, hα⟩ : ℤ) : ℝ) * ((prefRead K β x).det * T.det) := by
          linear_combination (((s α ⟨x, hα⟩ : ℤ) : ℝ) * T.det * (prefRead K β x).det) * hsq
        have := mul_nonpos_of_nonpos_of_nonneg hneg h2.le
        linarith }
  refine ⟨l, fun x => ?_⟩
  have hx := mem_chart_source H x
  let A : E →L[ℝ] E := mfderiv HS IE K x
  obtain ⟨D, hD⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    (A := A) rfl).2 (hImm x)
  let D' : E ≃L[ℝ] E := D
  have hread : prefRead K x x = mfderiv HS IE K x := by
    rw [prefRead_eq K hx]
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg A (tangentCoordChange_self (mem_extChartAt_source (I := HS) x))
  have hDdet : (prefRead K x x).det = LinearMap.det (D'.toLinearEquiv : E →ₗ[ℝ] E) := by
    have h' : prefRead K x x = (D' : E →L[ℝ] E) := hread.trans hD.symm
    rw [h']
    rfl
  refine (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).2 ⟨D, hD, ?_⟩
  rw [Manifold.Orientation.orientationAt_mk, Manifold.OrientationLift.orientationAt_eq,
    Manifold.OrientationLift.chartOrientation_eq_ite, Manifold.Orientation.orientationAt_model]
  by_cases h : 0 < (prefRead K x x).det
  · have hsign : l.sign x ⟨x, hx⟩ = 1 := ite_eq_left_of_eq_true _ _ (eq_true h)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsign)]
    change Orientation.map (Fin 2) D'.toLinearEquiv B.orientation = B.orientation
    exact (Orientation.map_eq_iff_det_pos B.orientation D'.toLinearEquiv (by simp)).2
      (hDdet ▸ h)
  · have hsign : l.sign x ⟨x, hx⟩ = -1 := ite_eq_right_of_eq_false _ _ (eq_false h)
    have hsign' : ¬ l.sign x ⟨x, hx⟩ = 1 := by rw [hsign]; decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false hsign')]
    have hne := prefRead_det_ne_zero K hImm hx
    have hlt : LinearMap.det (D'.toLinearEquiv : E →ₗ[ℝ] E) < 0 := by
      rw [← hDdet]; exact lt_of_le_of_ne (not_lt.mp h) hne
    change Orientation.map (Fin 2) D'.toLinearEquiv (-B.orientation) = B.orientation
    rw [Orientation.map_neg,
      (Orientation.map_eq_neg_iff_det_neg B.orientation D'.toLinearEquiv (by simp)).2 hlt]
    exact @neg_neg (Orientation ℝ E (Fin 2)) _ B.orientation

/-! ## Uniform sign of the chart Jacobians over an oriented admissible family -/

/-- The chart Jacobian determinant of a developing map in a chart of the family. -/
abbrev chartDet (K : M → E) (c : RelativelyCompactSurfaceChart M) (q : E) : ℝ :=
  (fderiv ℝ (K ∘ c.coordinates.symm) q).det

theorem contDiffOn_chartRead [T2Space M] (K : M → E) (hK : ContMDiff HS IE ∞ K)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) :
    ContDiffOn ℝ ∞ (K ∘ c.coordinates.symm) c.domain :=
  (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
    (fun _ => hc) hK ()).mono (c.domain_subset_coordinateClosure hc)

theorem continuousOn_chartDet [T2Space M] (K : M → E) (hK : ContMDiff HS IE ∞ K)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) :
    ContinuousOn (chartDet K c) c.domain :=
  (ContinuousLinearMap.continuous_det).comp_continuousOn
    ((contDiffOn_chartRead K hK c hc).continuousOn_fderiv_of_isOpen c.domain.isOpen (by simp))

set_option maxHeartbeats 2000000 in
theorem chartDet_ne_zero (K : M → E) (hK : ContMDiff HS IE ∞ K)
    (hImm : ∀ x, Injective (mfderiv HS IE K x))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) {q : E}
    (hq : q ∈ c.domain) : chartDet K c q ≠ 0 := by
  have he := IsManifold.subset_maximalAtlas (I := HS) (n := 1) hc
  have hq0 : 0 < q 0 := hq.2
  have hq' : q ∈ (c.domain : Set E) := hq
  rw [← c.coordinates_image_source_interior hc] at hq'
  obtain ⟨y, ⟨hys, -⟩, rfl⟩ := hq'
  have hysrc : y ∈ c.chart.source := c.source_subset hys
  have hy' : y ∈ c.coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hysrc
  have hqt : c.coordinates y ∈ c.coordinates.target := c.coordinates.map_source hy'
  have hint : c.coordinates y ∈ interior (range HS) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hq0
  have hrange : range HS ∈ 𝓝 (c.coordinates y) := mem_interior_iff_mem_nhds.mp hint
  have hgD : MDifferentiableWithinAt IE HS c.coordinates.symm (range HS) (c.coordinates y) :=
    mdifferentiableWithinAt_extend_symm he hqt
  have hKD : MDifferentiableAt HS IE K (c.coordinates.symm (c.coordinates y)) :=
    hK.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp_mfderivWithin (I := IE) (I' := HS) (I'' := IE) (c.coordinates y) hKD
    hgD (((HS).uniqueDiffOn _ (c.chart.extend_target_subset_range hqt)).uniqueMDiffWithinAt)
  have hinv := isInvertible_mfderivWithin_extend_symm he hqt
  have hinj0 : Injective (mfderiv IE IE (K ∘ c.coordinates.symm) (c.coordinates y)) := by
    rw [← mfderivWithin_of_mem_nhds hrange, hcomp]
    exact (hImm _).comp hinv.injective
  rw [mfderiv_eq_fderiv] at hinj0
  have hinj : Injective (fderiv ℝ (K ∘ c.coordinates.symm) (c.coordinates y)) := by
    intro a b hab
    apply hinj0
    change fderiv ℝ (K ∘ c.coordinates.symm) (c.coordinates y) a =
      fderiv ℝ (K ∘ c.coordinates.symm) (c.coordinates y) b
    exact hab
  intro h0
  have hker := (LinearMap.det_eq_zero_iff_ker_ne_bot).1 h0
  exact hker (LinearMap.ker_eq_bot.mpr hinj)

omit [ChartedSpace H M] [IsManifold HS ∞ M] in
theorem isPreconnected_chartDomain (c : RelativelyCompactSurfaceChart M) :
    IsPreconnected (c.domain : Set E) := by
  have hlin : IsLinearMap ℝ (fun x : E => x 0) :=
    ⟨fun x y => by simp, fun a x => by simp⟩
  exact ((convex_ball c.center.val c.radius).inter (convex_halfSpace_gt hlin 0)).isPreconnected

theorem chartDet_sign_chart [T2Space M] (K : M → E) (hK : ContMDiff HS IE ∞ K)
    (hImm : ∀ x, Injective (mfderiv HS IE K x))
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    {q r : E} (hq : q ∈ c.domain) (hr : r ∈ c.domain) (hpos : 0 < chartDet K c q) :
    0 < chartDet K c r := by
  by_contra hneg'
  have hneg := not_lt.mp hneg'
  obtain ⟨z, hz, hz0⟩ := (isPreconnected_chartDomain c).intermediate_value hr hq
    (continuousOn_chartDet K hK c hc) ⟨hneg, hpos.le⟩
  exact chartDet_ne_zero K hK hImm c hc hz hz0

theorem chartDet_overlap [T2Space M] (K : M → E) (hK : ContMDiff HS IE ∞ K)
    (c d : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) (hd : d.chart ∈ atlas H M)
    {q : E} (hq : q ∈ c.overlapInterior d) :
    chartDet K c q =
      chartDet K d (c.coordinateChange d q) *
        (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source q).det := by
  set φ := c.coordinateChange d
  have hOpen := c.isOpen_overlapInterior d hc
  have hφq : φ q ∈ d.overlapInterior c :=
    (c.coordinateChange_image_overlapInterior d) ▸ mem_image_of_mem _ hq
  have hφqD : φ q ∈ d.domain := d.overlapInterior_subset_domain c hd hφq
  have hDd : DifferentiableAt ℝ (K ∘ d.coordinates.symm) (φ q) :=
    ((contDiffOn_chartRead K hK d hd (φ q) hφqD).contDiffAt
      (d.domain.isOpen.mem_nhds hφqD)).differentiableAt (by simp)
  have hsrc : (φ.source : Set E) ∈ 𝓝 q :=
    Filter.mem_of_superset (hOpen.mem_nhds hq) (c.overlapInterior_subset_changeSource d)
  have he := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) hc
  have hd' := IsManifold.subset_maximalAtlas (I := HS) (n := ∞) hd
  have hφC := (HS).contDiffOn_extendCoordChange he hd'
  have hDφ : DifferentiableAt ℝ φ q :=
    ((hφC q (c.overlapInterior_subset_changeSource d hq)).contDiffAt hsrc).differentiableAt
      (by simp)
  have hEq : (K ∘ c.coordinates.symm) =ᶠ[𝓝 q] (K ∘ d.coordinates.symm) ∘ φ := by
    filter_upwards [hOpen.mem_nhds hq] with z hz
    simp only [Function.comp_apply]
    rw [RelativelyCompactSurfaceChart.symm_coordinateChange_eq hz]
  have hW : fderivWithin ℝ φ φ.source q = fderiv ℝ φ q := fderivWithin_of_mem_nhds hsrc
  unfold chartDet
  rw [hEq.fderiv_eq, fderiv_comp q hDd hDφ, hW]
  simp only [ContinuousLinearMap.det]
  exact LinearMap.det_comp _ _

/-- **Uniform sign.** Over a covering oriented atlas of a connected surface, the chart
Jacobians of an immersion are all positive or all negative. -/
theorem chartDet_uniform_sign [T2Space M] [ConnectedSpace M] {ι : Type} [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).source) = univ)
    (K : M → E) (hK : ContMDiff HS IE ∞ K) (hImm : ∀ x, Injective (mfderiv HS IE K x)) :
    (∀ j q, q ∈ (c j).domain → 0 < chartDet K (c j) q) ∨
      (∀ j q, q ∈ (c j).domain → chartDet K (c j) q < 0) := by
  classical
  have hne (j : ι) : ((c j).domain : Set E).Nonempty := (c j).domain_nonempty
  let pos (j : ι) : Prop := 0 < chartDet K (c j) (hne j).some
  have hposAll (j : ι) (hj : pos j) {q : E} (hq : q ∈ (c j).domain) :
      0 < chartDet K (c j) q :=
    chartDet_sign_chart K hK hImm (c j) (hc j) (hne j).some_mem hq hj
  have hnegAll (j : ι) (hj : ¬ pos j) {q : E} (hq : q ∈ (c j).domain) :
      chartDet K (c j) q < 0 := by
    rcases lt_or_gt_of_ne (chartDet_ne_zero K hK hImm (c j) (hc j) hq) with h | h
    · exact h
    · exact absurd (chartDet_sign_chart K hK hImm (c j) (hc j) hq (hne j).some_mem h) hj
  have hsame (i j : ι) (h : ((c i).source ∩ (c j).source).Nonempty) : pos i ↔ pos j := by
    obtain ⟨q, hq⟩ := (c i).overlapInterior_nonempty (c j) h
    have hqi : q ∈ (c i).domain := (c i).overlapInterior_subset_domain (c j) (hc i) hq
    have hφ : (c i).coordinateChange (c j) q ∈ (c j).domain :=
      (c j).overlapInterior_subset_domain (c i) (hc j)
        ((c i).coordinateChange_image_overlapInterior (c j) ▸ mem_image_of_mem _ hq)
    have hT := horient i j q ((c i).overlapInterior_subset_changeSource (c j) hq)
    have hrel := chartDet_overlap K hK (c i) (c j) (hc i) (hc j) hq
    constructor
    · intro hi
      by_contra hj
      have h1 := hnegAll j hj hφ
      have h2 : chartDet K (c i) q < 0 := by rw [hrel]; exact mul_neg_of_neg_of_pos h1 hT
      exact absurd (hposAll i hi hqi) (not_lt.mpr h2.le)
    · intro hj
      by_contra hi
      have h1 := hposAll j hj hφ
      have h2 : 0 < chartDet K (c i) q := by rw [hrel]; exact mul_pos h1 hT
      exact absurd (hnegAll i hi hqi) (not_lt.mpr h2.le)
  let P : Set M := ⋃ (j : ι) (_ : pos j), (c j).source
  let N : Set M := ⋃ (j : ι) (_ : ¬ pos j), (c j).source
  have hP : IsOpen P := isOpen_iUnion fun j => isOpen_iUnion fun _ => (c j).isOpen_source
  have hN : IsOpen N := isOpen_iUnion fun j => isOpen_iUnion fun _ => (c j).isOpen_source
  have hPN : P ∪ N = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hCover.symm ▸ mem_univ x)
    by_cases h : pos j
    · exact Or.inl (mem_iUnion₂.mpr ⟨j, h, hj⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, h, hj⟩)
  have hdisj : Disjoint P N := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx'
    exact hj ((hsame i j ⟨x, hxi, hxj⟩).mp hi)
  have hPcl : IsClosed P := by
    rw [← isOpen_compl_iff]
    have : Pᶜ = N := (IsCompl.compl_eq ⟨hdisj, codisjoint_iff.mpr hPN⟩)
    rw [this]; exact hN
  rcases isClopen_iff.mp (⟨hPcl, hP⟩ : IsClopen P) with hP0 | hP1
  · right
    intro j q hq
    refine hnegAll j (fun hj => ?_) hq
    obtain ⟨x, hx⟩ : ((c j).source).Nonempty := ⟨_, (c j).center_mem_source⟩
    have : x ∈ P := mem_iUnion₂.mpr ⟨j, hj, hx⟩
    rw [hP0] at this
    exact this
  · left
    intro j q hq
    by_contra hneg
    have hj : ¬ pos j := fun hj => hneg (hposAll j hj hq)
    obtain ⟨x, hx⟩ : ((c j).source).Nonempty := ⟨_, (c j).center_mem_source⟩
    have hxN : x ∈ N := mem_iUnion₂.mpr ⟨j, hj, hx⟩
    exact Set.disjoint_left.mp hdisj (hP1.symm ▸ mem_univ x) hxN

/-! ## The plane reflection -/

/-- Reflection `(x, y) ↦ (x, -y)` of the plane. -/
def planeFlip : E →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis !![1, 0; 0, -1]))

theorem det_planeFlip : planeFlip.det = -1 := by
  unfold planeFlip ContinuousLinearMap.det
  simp

theorem planeFlip_apply (v : E) : planeFlip v = (WithLp.toLp 2 ![v 0, -v 1] : E) := by
  ext i
  fin_cases i <;> simp [planeFlip, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem inner_planeFlip (v w : E) : ⟪planeFlip v, planeFlip w⟫ = ⟪v, w⟫ := by
  simp only [planeFlip_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  simp

theorem injective_planeFlip : Injective planeFlip := by
  intro v w h
  have h' := congrArg planeFlip h
  have hinv : ∀ u : E, planeFlip (planeFlip u) = u := by
    intro u; ext i; fin_cases i <;> simp [planeFlip_apply]
  rwa [hinv, hinv] at h'

theorem mfderiv_planeFlip_comp {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold HS ∞ X] (K : X → E) (hK : ContMDiff HS IE ∞ K) (x : X) :
    mfderiv HS IE (planeFlip ∘ K) x = planeFlip.comp (mfderiv HS IE K x) := by
  rw [mfderiv_comp x ((planeFlip.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    (hK.mdifferentiableAt (by simp)), planeFlip.mfderiv_eq]

theorem chartDet_planeFlip [T2Space M] (K : M → E) (hK : ContMDiff HS IE ∞ K)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M) {q : E} (hq : q ∈ c.domain) :
    chartDet (planeFlip ∘ K) c q = - chartDet K c q := by
  have hD : DifferentiableAt ℝ (K ∘ c.coordinates.symm) q :=
    ((contDiffOn_chartRead K hK c hc q hq).contDiffAt
      (c.domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
  unfold chartDet
  have h : (planeFlip ∘ K) ∘ c.coordinates.symm = planeFlip ∘ (K ∘ c.coordinates.symm) := rfl
  rw [h, fderiv_comp q planeFlip.differentiableAt hD, planeFlip.fderiv]
  simp only [ContinuousLinearMap.det]
  rw [show ((planeFlip.comp (fderiv ℝ (K ∘ c.coordinates.symm) q) : E →L[ℝ] E) : E →ₗ[ℝ] E)
      = (planeFlip : E →ₗ[ℝ] E) ∘ₗ (fderiv ℝ (K ∘ c.coordinates.symm) q : E →ₗ[ℝ] E) from rfl,
    LinearMap.det_comp]
  have := det_planeFlip
  simp only [ContinuousLinearMap.det] at this
  rw [this]; ring

/-! ## Packaged developing data -/

/-- **Positive developing data of an oriented admissible family.** A smooth immersion
`K : M → ℝ²` (from the GN immersion of the double), an orientation lift for which `K` preserves
orientation, and positive chart Jacobians of `K` in every chart of `c`. -/
theorem exists_positiveDeveloping_of_orientedAtlas [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [Nonempty (Boundary M)] {ι : Type} [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M} (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (gM : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type)) :
    ∃ (l : Manifold.OrientationLift HS M (Fin 2)) (K : M → E), ContMDiff HS IE ∞ K ∧
      (∀ x, Injective (mfderiv HS IE K x)) ∧
      (∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
        standardDevelopingOrientation K x) ∧
      ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (K ∘ (c j).coordinates.symm) q).det := by
  obtain ⟨A⟩ := exists_areaForm_of_orientedAtlas hc horient hcover
  obtain ⟨K₀, hK₀, hImm₀⟩ := exists_immersion_of_areaForm gM A
  have hCover : (⋃ i, (c i).source) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  have key : ∀ K : M → E, ContMDiff HS IE ∞ K → (∀ x, Injective (mfderiv HS IE K x)) →
      (∀ j q, q ∈ (c j).domain → 0 < chartDet K (c j) q) →
      ∃ (l : Manifold.OrientationLift HS M (Fin 2)) (K : M → E), ContMDiff HS IE ∞ K ∧
        (∀ x, Injective (mfderiv HS IE K x)) ∧
        (∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
          standardDevelopingOrientation K x) ∧
        ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (K ∘ (c j).coordinates.symm) q).det := by
    intro K hK hImm hpos
    obtain ⟨l, hl⟩ := exists_orientationLift_of_immersion K hK hImm
    exact ⟨l, K, hK, hImm, hl, hpos⟩
  rcases chartDet_uniform_sign hc horient hCover K₀ hK₀ hImm₀ with h | h
  · exact key K₀ hK₀ hImm₀ h
  · have hK : ContMDiff HS IE ∞ (planeFlip ∘ K₀) := planeFlip.contDiff.contMDiff.comp hK₀
    refine key _ hK (fun x => ?_) (fun j q hq => ?_)
    · rw [mfderiv_planeFlip_comp K₀ hK₀ x]
      exact injective_planeFlip.comp (hImm₀ x)
    · rw [chartDet_planeFlip K₀ hK₀ (c j) (hc j) hq]
      exact neg_pos.mpr (h j q hq)

end PLaplaceGenus.ImmersionGlue

#print axioms PLaplaceGenus.ImmersionGlue.exists_areaForm_of_orientedAtlas
#print axioms PLaplaceGenus.ImmersionGlue.exists_immersion_of_areaForm
#print axioms PLaplaceGenus.ImmersionGlue.exists_orientationLift_of_immersion
#print axioms PLaplaceGenus.ImmersionGlue.chartDet_uniform_sign
#print axioms PLaplaceGenus.ImmersionGlue.exists_positiveDeveloping_of_orientedAtlas
