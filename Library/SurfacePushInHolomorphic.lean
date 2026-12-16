import SurfacePushInDensity

/-!
# The push-in is holomorphic for the pushed conformal structure

For the push-in `ψ` and an interior conformal density `N`, `pushMap` is `ψ` read as a map
`ConformalInterior hA N → ConformalOpen hA (pushDensity … N)`. It is a bijection, holomorphic,
with holomorphic inverse.
-/

open Set Filter Matrix TopologicalSpace Function
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

namespace SurfacePushIn

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)

/-- `ψ` as a map from the conformal interior of `N` to the conformal open set of its push. -/
def pushMap (x : ConformalInterior hA N) :
    ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N) :=
  ConformalOpen.mk (ψ x.val) ⟨x.val, x.val_mem_interior, rfl⟩

@[simp] theorem val_pushMap (x : ConformalInterior hA N) :
    (pushMap hA hψ hinj hint hbij hor N x).val = ψ x.val := rfl

theorem continuous_pushMap : Continuous (pushMap hA hψ hinj hint hbij hor N) :=
  Continuous.subtype_mk (hψ.continuous.comp ConformalInterior.continuous_val) _

theorem mdifferentiableAt_pushMap (x : ConformalInterior hA N) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pushMap hA hψ hinj hint hbij hor N) x := by
  set N' := pushDensity hA hψ hinj hint hbij hor N
  set f := pushMap hA hψ hinj hint hbij hor N
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_pushMap hA hψ hinj hint hbij hor N).continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, differentiableWithinAt_univ, OpenPartialHomeomorph.coe_toPartialEquiv,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  have hc := hA.mem_atlas
  set D := ConformalInterior.chartData hA N x with hDdef
  set D' := ConformalOpen.chartData hA N' (f x) with hD'def
  set i := D.idx
  set j := D'.idx
  have hxD := ConformalInterior.mem_chartData_source hA N x
  have hfxD := ConformalOpen.mem_chartData_source hA N' (f x)
  have hxs : x.val ∈ (c i).source := hxD.1.1
  have hψxs : ψ x.val ∈ (c j).source := hfxD.1.1
  have hxint := x.val_mem_interior
  set F := (c j).coordinates ∘ ψ ∘ (c i).coordinates.symm with hFdef
  set w := (c i).coordinates x.val with hw
  have hsw : (c i).coordinates.symm w = x.val :=
    (c i).chart.extend_left_inv ((c i).source_subset hxs)
  have hFw : F w = (c j).coordinates (ψ x.val) := by
    simp only [hFdef, Function.comp_apply, hsw]
  have hF : DifferentiableAt ℝ F w :=
    chartReading_differentiableAt (hψ.of_le (by simp)) (hc i) (hc j)
      ((c i).source_subset hxs) ((c j).source_subset hψxs) hxint
  have hJ : 0 < (euclideanJacobian (fderiv ℝ F w)).det := hor i j x.val hxs hψxs hxint
  have h₁ := D.isothermal_coord (y := w) hxD.2
  have h₂ := D'.isothermal_coord (y := F w) (by rw [hFw]; exact hfxD.2)
  have hxq : ψ x.val = (c j).coordinates.symm (F w) := by
    rw [hFw]; exact ((c j).chart.extend_left_inv ((c j).source_subset hψxs)).symm
  have hlaw : N'.coeff j (F w) = densityPush (euclideanJacobian (fderiv ℝ F w)) (N.coeff i w) :=
    pushCoeff_eq hc (hψ.of_le (by simp)) hinj N hxq hxs hxint hψxs
  have hd := differentiableAt_isothermal_map (D.contDiff_map.differentiable (by norm_num))
    (D'.contDiff_map.differentiable (by norm_num)) hF hJ h₁ h₂ hlaw
  set Φ := chartAt ℂ x
  have hΦ : Φ = ConformalInterior.isothermalChart hA N D ⟨x⟩ := rfl
  have hxΦ : x ∈ Φ.source := mem_chart_source ℂ x
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hxΦ)] with z hz
  have h := (D.toOpenPartialHomeomorph (hc D.idx)).subtypeRestr_symm_apply ⟨x⟩ (hΦ ▸ hz)
  have hval : (Φ.symm z).val = (c i).coordinates.symm (chartComplexIso.symm (D.map.symm z)) := h
  show D'.map (chartComplexIso ((c j).coordinates (ψ (Φ.symm z).val))) = _
  rw [hval]
  rfl

theorem mdifferentiable_pushMap :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pushMap hA hψ hinj hint hbij hor N) :=
  mdifferentiableAt_pushMap hA hψ hinj hint hbij hor N

theorem injective_pushMap : Injective (pushMap hA hψ hinj hint hbij hor N) := by
  intro x y h
  have h' : ψ x.val = ψ y.val := congrArg ConformalOpen.val h
  exact Subtype.val_injective (hinj h')

theorem exists_preimage (p : ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N)) :
    ∃ x, x ∈ (𝓡∂ 2).interior M ∧ ψ x = p.val :=
  p.val_mem

/-- The inverse of `pushMap`. -/
def pullMap (p : ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N)) :
    ConformalInterior hA N :=
  ConformalInterior.mk (exists_preimage hA hψ hinj hint hbij hor N p).choose
    (exists_preimage hA hψ hinj hint hbij hor N p).choose_spec.1

theorem pullMap_val_eq {p : ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N)} {x : M}
    (hx : ψ x = p.val) : (pullMap hA hψ hinj hint hbij hor N p).val = x :=
  hinj ((exists_preimage hA hψ hinj hint hbij hor N p).choose_spec.2.trans hx.symm)

theorem psi_pullMap_val (p : ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N)) :
    ψ (pullMap hA hψ hinj hint hbij hor N p).val = p.val :=
  (exists_preimage hA hψ hinj hint hbij hor N p).choose_spec.2

theorem pushMap_pullMap (p : ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N)) :
    pushMap hA hψ hinj hint hbij hor N (pullMap hA hψ hinj hint hbij hor N p) = p :=
  Subtype.val_injective (psi_pullMap_val hA hψ hinj hint hbij hor N p)

theorem pullMap_pushMap (x : ConformalInterior hA N) :
    pullMap hA hψ hinj hint hbij hor N (pushMap hA hψ hinj hint hbij hor N x) = x :=
  Subtype.val_injective (pullMap_val_eq hA hψ hinj hint hbij hor N rfl)

/-- `pushMap` as an equivalence. -/
def pushEquiv : ConformalInterior hA N ≃ ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N) where
  toFun := pushMap hA hψ hinj hint hbij hor N
  invFun := pullMap hA hψ hinj hint hbij hor N
  left_inv := pullMap_pushMap hA hψ hinj hint hbij hor N
  right_inv := pushMap_pullMap hA hψ hinj hint hbij hor N

theorem densityPush_one (A : Mat₂) : densityPush 1 A = A := by
  simp [densityPush]

theorem continuous_pullMap : Continuous (pullMap hA hψ hinj hint hbij hor N) := by
  rw [continuous_def]
  intro V hV
  have hO : IsOpen (ψ '' (ConformalInterior.val '' V)) :=
    isOpen_image_of_subset_interior (hψ.of_le (by simp)) (fun x _ => hbij x)
      (ConformalInterior.isOpenEmbedding_val.isOpenMap V hV)
      (by rintro _ ⟨x, -, rfl⟩; exact x.val_mem_interior)
  have heq : pullMap hA hψ hinj hint hbij hor N ⁻¹' V =
      ConformalOpen.val ⁻¹' (ψ '' (ConformalInterior.val '' V)) := by
    ext p
    constructor
    · intro hp
      exact ⟨_, ⟨_, hp, rfl⟩, psi_pullMap_val hA hψ hinj hint hbij hor N p⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, hxp⟩
      have : pullMap hA hψ hinj hint hbij hor N p = x :=
        Subtype.val_injective (pullMap_val_eq hA hψ hinj hint hbij hor N hxp)
      rw [mem_preimage, this]
      exact hx
  rw [heq]
  exact hO.preimage ConformalOpen.continuous_val

/-- **The inverse is holomorphic.** -/
theorem mdifferentiableAt_pullMap (p : ConformalOpen hA (pushDensity hA hψ hinj hint hbij hor N)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pullMap hA hψ hinj hint hbij hor N) p := by
  set g := pullMap hA hψ hinj hint hbij hor N
  have hc := hA.mem_atlas
  set D' := ConformalOpen.chartData hA (pushDensity hA hψ hinj hint hbij hor N) p with hD'def
  set D := ConformalInterior.chartData hA N (g p) with hDdef
  set j := D'.idx
  set i := D.idx
  have hpD := ConformalOpen.mem_chartData_source hA (pushDensity hA hψ hinj hint hbij hor N) p
  have hxD := ConformalInterior.mem_chartData_source hA N (g p)
  set x₀ := (g p).val with hx₀
  have hψx₀ : ψ x₀ = p.val := psi_pullMap_val hA hψ hinj hint hbij hor N p
  have hxs : x₀ ∈ (c i).source := hxD.1.1
  have hψxs : ψ x₀ ∈ (c j).source := by rw [hψx₀]; exact hpD.1.1
  have hx₀int : x₀ ∈ (𝓡∂ 2).interior M := (g p).val_mem_interior
  have hxc : x₀ ∈ (c i).chart.source := (c i).source_subset hxs
  have hψxc : ψ x₀ ∈ (c j).chart.source := (c j).source_subset hψxs
  set F := (c j).coordinates ∘ ψ ∘ (c i).coordinates.symm with hFdef
  set z₀ := (c i).coordinates x₀ with hz₀
  set q₀ := (c j).coordinates p.val with hq₀
  have hz₀dom : z₀ ∈ ((c i).domain : Set ChartPlane) := coordinates_mem_domain hc hxs hx₀int
  have hdomnhds : ((c i).domain : Set ChartPlane) ∈ 𝓝 z₀ := (c i).domain.isOpen.mem_nhds hz₀dom
  have hr : range (𝓡∂ 2) ∈ 𝓝 z₀ := mem_of_superset hdomnhds (domain_subset_range hc i)
  have hFc : ContDiffAt ℝ ∞ F z₀ :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hxc hψxc).1 (hψ x₀)).2.contDiffAt hr
  have hsx₀ : (c i).coordinates.symm z₀ = x₀ := (c i).chart.extend_left_inv hxc
  have hFz₀ : F z₀ = q₀ := by
    show (c j).coordinates (ψ ((c i).coordinates.symm z₀)) = q₀
    rw [hsx₀, hψx₀]
  have hJpos : 0 < (euclideanJacobian (fderiv ℝ F z₀)).det := hor i j x₀ hxs hψxs hx₀int
  have hdet : LinearMap.det ((fderiv ℝ F z₀ : ChartPlane →L[ℝ] ChartPlane) :
      ChartPlane →ₗ[ℝ] ChartPlane) ≠ 0 := by
    have := hJpos.ne'
    rwa [euclideanJacobian, LinearMap.det_toMatrix] at this
  let f' : ChartPlane ≃L[ℝ] ChartPlane :=
    (LinearMap.equivOfDetNeZero _ hdet).toContinuousLinearEquiv
  have hf' : HasFDerivAt F (f' : ChartPlane →L[ℝ] ChartPlane) z₀ :=
    (hFc.differentiableAt (by simp)).hasFDerivAt
  have hs : HasStrictFDerivAt F (f' : ChartPlane →L[ℝ] ChartPlane) z₀ :=
    hFc.hasStrictFDerivAt hf' (by simp)
  set L := hs.localInverse F f' z₀ with hLdef
  have hLd : HasStrictFDerivAt L (f'.symm : ChartPlane →L[ℝ] ChartPlane) (F z₀) :=
    hs.to_localInverse
  have hright : ∀ᶠ q in 𝓝 (F z₀), F (L q) = q := hs.eventually_right_inverse
  have hLz : L (F z₀) = z₀ := hs.localInverse_apply_image
  have hS : ((c i).domain : Set ChartPlane) ∩ {w | ψ ((c i).coordinates.symm w) ∈ (c j).source}
      ∈ 𝓝 z₀ := by
    refine inter_mem hdomnhds ?_
    have hcont : ContinuousAt (ψ ∘ (c i).coordinates.symm) z₀ :=
      hψ.continuous.continuousAt.comp ((c i).chart.continuousAt_extend_symm hxc)
    have hval : (ψ ∘ (c i).coordinates.symm) z₀ = ψ x₀ := by
      simp only [Function.comp_apply, hsx₀]
    exact hcont.preimage_mem_nhds (by rw [hval]; exact (c j).isOpen_source.mem_nhds hψxs)
  have hev : ∀ᶠ q in 𝓝 (F z₀), F (L q) = q ∧ L q ∈
      ((c i).domain : Set ChartPlane) ∩ {w | ψ ((c i).coordinates.symm w) ∈ (c j).source} :=
    hright.and (hs.localInverse_continuousAt.preimage_mem_nhds
      (by rw [hs.localInverse_apply_image]; exact hS))
  rw [hFz₀] at hev hLd hLz
  -- derivative of the local inverse
  have hJL : euclideanJacobian (fderiv ℝ L q₀) * euclideanJacobian (fderiv ℝ F z₀) = 1 := by
    rw [hLd.hasFDerivAt.fderiv, ← euclideanJacobian_comp]
    have : (f'.symm : ChartPlane →L[ℝ] ChartPlane).comp (fderiv ℝ F z₀) =
        ContinuousLinearMap.id ℝ ChartPlane := by
      rw [hf'.fderiv]; exact f'.coe_symm_comp_coe
    rw [this]
    show LinearMap.toMatrix _ _ ((ContinuousLinearMap.id ℝ ChartPlane) :
      ChartPlane →ₗ[ℝ] ChartPlane) = 1
    rw [ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]
  have hJLpos : 0 < (euclideanJacobian (fderiv ℝ L q₀)).det := by
    have h := congrArg Matrix.det hJL
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact pos_of_mul_pos_left (h ▸ one_pos) hJpos.le
  have h₁ := D'.isothermal_coord (y := q₀) hpD.2
  have h₂ := D.isothermal_coord (y := L q₀) (by rw [hLz]; exact hxD.2)
  have hxq : ψ x₀ = (c j).coordinates.symm q₀ := by
    rw [hψx₀]; exact ((c j).chart.extend_left_inv ((c j).source_subset hpD.1.1)).symm
  have hpush : (pushDensity hA hψ hinj hint hbij hor N).coeff j q₀ = densityPush (euclideanJacobian (fderiv ℝ F z₀)) (N.coeff i z₀) :=
    pushCoeff_eq hc (hψ.of_le (by simp)) hinj N hxq hxs hx₀int hψxs
  have hlaw : N.coeff i (L q₀) =
      densityPush (euclideanJacobian (fderiv ℝ L q₀)) ((pushDensity hA hψ hinj hint hbij hor N).coeff j q₀) := by
    rw [hpush, ← densityPush_mul, hJL, densityPush_one, hLz]
  have hd := differentiableAt_isothermal_map (D'.contDiff_map.differentiable (by norm_num))
    (D.contDiff_map.differentiable (by norm_num)) hLd.differentiableAt hJLpos h₁ h₂ hlaw
  rw [mdifferentiableAt_iff]
  refine ⟨(continuous_pullMap hA hψ hinj hint hbij hor N).continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, differentiableWithinAt_univ, OpenPartialHomeomorph.coe_toPartialEquiv,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm]
  set Φ' := chartAt ℂ p
  have hΦ' : Φ' = ConformalOpen.isothermalChart hA (pushDensity hA hψ hinj hint hbij hor N) D' ⟨p⟩ := rfl
  have hpΦ : p ∈ Φ'.source := mem_chart_source ℂ p
  refine hd.congr_of_eventuallyEq ?_
  have hqc : ContinuousAt (fun z => chartComplexIso.symm (D'.map.symm z)) (Φ' p) :=
    (chartComplexIso.symm.continuous.comp D'.map.symm.continuous).continuousAt
  have hqv : chartComplexIso.symm (D'.map.symm (Φ' p)) = q₀ := by
    show chartComplexIso.symm (D'.map.symm (D'.map (chartComplexIso q₀))) = q₀
    simp
  filter_upwards [Φ'.open_target.mem_nhds (Φ'.map_source hpΦ),
    hqc.preimage_mem_nhds (by rw [hqv]; exact hev)] with z hz hzq
  obtain ⟨hq1, hq2⟩ := hzq
  beta_reduce at hq1 hq2
  set q := chartComplexIso.symm (D'.map.symm z) with hqdef
  have h := (D'.toOpenPartialHomeomorph (hc D'.idx)).subtypeRestr_symm_apply ⟨p⟩ (hΦ' ▸ hz)
  have hval : (Φ'.symm z).val = (c j).coordinates.symm q := h
  have hw : L q ∈ (c i).coordinates '' ((c i).source ∩ (𝓡∂ 2).interior M) := by
    rw [(c i).coordinates_image_source_interior (hc i)]; exact hq2.1
  obtain ⟨x', ⟨hx's, hx'int⟩, hx'w⟩ := hw
  have hsx : (c i).coordinates.symm (L q) = x' := by
    rw [← hx'w]; exact (c i).chart.extend_left_inv ((c i).source_subset hx's)
  have hψx' : ψ x' ∈ (c j).source := by
    have := hq2.2
    simp only [mem_ofPred_eq, hsx] at this
    exact this
  have hFw : F (L q) = (c j).coordinates (ψ x') := by
    simp only [hFdef, Function.comp_apply, hsx]
  have hxq' : ψ x' = (Φ'.symm z).val := by
    rw [hval, ← hq1, hFw]
    exact ((c j).chart.extend_left_inv ((c j).source_subset hψx')).symm
  have hgv : (g (Φ'.symm z)).val = x' := pullMap_val_eq hA hψ hinj hint hbij hor N hxq'
  show D.map (chartComplexIso ((c i).coordinates (g (Φ'.symm z)).val)) = _
  rw [hgv, hx'w]

theorem mdifferentiable_pullMap :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pullMap hA hψ hinj hint hbij hor N) :=
  mdifferentiableAt_pullMap hA hψ hinj hint hbij hor N

/-- **The push-in is a biholomorphism onto its image.** `ψ`, read from the conformal interior
of `N` to the conformal open set `ψ '' interior M` of the pushed density, is a bijection,
holomorphic, with holomorphic inverse `pullMap`; it is `ψ` on underlying points. -/
theorem pushMap_biholomorphic :
    (∀ x, (pushMap hA hψ hinj hint hbij hor N x).val = ψ x.val) ∧
      Bijective (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pushMap hA hψ hinj hint hbij hor N) ∧
      MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (pullMap hA hψ hinj hint hbij hor N) ∧
      LeftInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) ∧
      RightInverse (pullMap hA hψ hinj hint hbij hor N) (pushMap hA hψ hinj hint hbij hor N) :=
  ⟨fun _ => rfl, (pushEquiv hA hψ hinj hint hbij hor N).bijective,
    mdifferentiable_pushMap hA hψ hinj hint hbij hor N,
    mdifferentiable_pullMap hA hψ hinj hint hbij hor N,
    pullMap_pushMap hA hψ hinj hint hbij hor N, pushMap_pullMap hA hψ hinj hint hbij hor N⟩

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfacePushIn.mdifferentiable_pushMap
#print axioms PLaplaceGenus.SurfacePushIn.continuous_pullMap
#print axioms PLaplaceGenus.SurfacePushIn.mdifferentiable_pullMap
#print axioms PLaplaceGenus.SurfacePushIn.pushMap_biholomorphic
