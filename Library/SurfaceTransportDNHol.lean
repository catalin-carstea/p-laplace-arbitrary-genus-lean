import SurfacePushInExtend

/-!
# Transport along the push-in: holomorphic functions (B5 step 1.3)

Let `ψ : M → M` be the push-in and `Q` an open conformal density on `U ⊇ range ψ` agreeing with
the pushed density `pushDensity … N` on `ψ '' interior M` (the output of
`exists_pushIn_biholomorphism_extension`). Write `Y = ConformalOpen hA Q`.

* `IsothermalOpenChartData.lift` : an isothermal chart of a density on `U` is an isothermal chart
  of any density on `U' ⊇ U` agreeing with it on `U`.
* `ConformalOpen.inclusion`, `ConformalOpen.mdifferentiable_inclusion` : **the inclusion
  `ConformalOpen N → ConformalOpen N'` is holomorphic** (in fact it reads as the identity in the
  lifted charts).
* `SurfacePushIn.pullback_mdifferentiableAt` : **pull-back of holomorphic functions.** If
  `f : Y → ℂ` is holomorphic at `ψ x`, then `x ↦ f (ψ x)` is holomorphic at `x` on the conformal
  interior of `N` (the Riemann surface used by `HolomorphicTraceEnergy`).
* `ConformalOpen.contMDiffAt_extend_of_eventually_mdifferentiableAt` : a function holomorphic near
  a point of `Y` is real `C^∞` near that point as a function on `M`.
* `SurfacePushIn.contMDiff_pullback` : **smoothness up to the boundary.** If `f` is holomorphic
  near every point of `ψ '' M`, then `x ↦ f (ψ x)` is `C^∞` on all of `M` (boundary included);
  so are its real and imaginary parts.
* `SurfacePushIn.pullback_bound_iff` : sup-norm transport, `‖f ∘ ψ‖_{C(M)} = ‖f‖_{C(ψ M)}` in
  bound form.
-/

open Set Filter Function TopologicalSpace Metric
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-! ### Inclusion of conformal open sets -/

/-- An isothermal chart of `N` (on `U`) is an isothermal chart of any `N'` on `U' ⊇ U` whose
coefficients agree with those of `N` over `U`. -/
def IsothermalOpenChartData.lift {U U' : Opens M} {N : OpenConformalDensity c U}
    {N' : OpenConformalDensity c U'} (hUU' : (U : Set M) ⊆ U')
    (hcoeff : ∀ i, ∀ q ∈ (c i).openDomain U, N'.coeff i q = N.coeff i q)
    (D : IsothermalOpenChartData N) : IsothermalOpenChartData N' where
  idx := D.idx
  center := D.center
  radius := D.radius
  map := D.map
  contDiff_map := D.contDiff_map
  contDiff_symm := D.contDiff_symm
  contDiffOn_map := D.contDiffOn_map
  ball_subset z hz := image_mono (inter_subset_inter_right _ hUU') (D.ball_subset z hz)
  isothermal z hz := by
    have h := D.isothermal z hz
    simp only at h ⊢
    rw [hcoeff _ _ (D.ball_subset z hz)]
    exact h

namespace ConformalOpen

variable (hA : OrientedSurfaceCover c) {U U' : Opens M} {N : OpenConformalDensity c U}
  {N' : OpenConformalDensity c U'}

/-- The inclusion `ConformalOpen hA N → ConformalOpen hA N'` for `U ⊆ U'`. -/
def inclusion (hUU' : (U : Set M) ⊆ U') (x : ConformalOpen hA N) : ConformalOpen hA N' :=
  ConformalOpen.mk x.val (hUU' x.val_mem)

@[simp] theorem val_inclusion (hUU' : (U : Set M) ⊆ U') (x : ConformalOpen hA N) :
    (inclusion hA (N' := N') hUU' x).val = x.val := rfl

theorem continuous_inclusion (hUU' : (U : Set M) ⊆ U') :
    Continuous (inclusion hA (N := N) (N' := N') hUU') :=
  Continuous.subtype_mk (continuous_val (hA := hA) (N := N)) _

/-- **The inclusion is holomorphic** (indeed `C^ω`): it reads as the identity between an
isothermal chart of `N` and its lift to `N'`. -/
theorem contMDiff_inclusion (hUU' : (U : Set M) ⊆ U')
    (hcoeff : ∀ i, ∀ q ∈ (c i).openDomain U, N'.coeff i q = N.coeff i q) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ⊤ (inclusion hA (N := N) (N' := N') hUU') := by
  intro x
  set D := chartData hA N x
  have hne : Nonempty U := ⟨x⟩
  have hne' : Nonempty U' := ⟨inclusion hA (N' := N') hUU' x⟩
  set e := isothermalChart hA N D hne
  set e' := isothermalChart hA N' (D.lift hUU' hcoeff) hne'
  have he : e ∈ atlas ℂ (ConformalOpen hA N) := ⟨D, hne, rfl⟩
  have he' : e' ∈ atlas ℂ (ConformalOpen hA N') := ⟨_, hne', rfl⟩
  have hxD := mem_chartData_source hA N x
  have hx : x ∈ e.source := by rw [isothermalChart_source]; exact hxD
  have hy : inclusion hA (N' := N') hUU' x ∈ e'.source := by
    rw [isothermalChart_source]
    exact ⟨⟨hxD.1.1, hUU' hxD.1.2⟩, hxD.2⟩
  rw [contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ⊤) he)
    (IsManifold.subset_maximalAtlas (n := ⊤) he') hx hy]
  refine ⟨(continuous_inclusion hA hUU').continuousAt, ?_⟩
  simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id,
    OpenPartialHomeomorph.coe_toPartialEquiv, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
    contDiffWithinAt_univ]
  have heq : (e' ∘ inclusion hA (N' := N') hUU' ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    exact e.right_inv hz
  exact contDiff_id.contDiffAt.congr_of_eventuallyEq heq

theorem mdifferentiable_inclusion (hUU' : (U : Set M) ⊆ U')
    (hcoeff : ∀ i, ∀ q ∈ (c i).openDomain U, N'.coeff i q = N.coeff i q) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (inclusion hA (N := N) (N' := N') hUU') := fun x =>
  ((contMDiff_inclusion hA hUU' hcoeff) x).mdifferentiableAt (by simp)

end ConformalOpen

end PLaplaceGenus

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

namespace ConformalOpen

variable (hA : OrientedSurfaceCover c) {U : Opens M} {N : OpenConformalDensity c U}

open Classical in
/-- A function on the conformal open set, extended by zero to `M`. -/
def extendFun (f : ConformalOpen hA N → ℂ) (x : M) : ℂ :=
  if h : x ∈ U then f (mk x h) else 0

theorem extendFun_val (f : ConformalOpen hA N → ℂ) (p : ConformalOpen hA N) :
    extendFun hA f p.val = f p := by
  simp [extendFun, p.val_mem]

/-- **Holomorphic implies real smooth on `M`.** A function holomorphic near a point `p` of the
conformal open set is `C^∞` near `p`, read as a function on the surface `M`. -/
theorem contMDiffAt_extendFun (f : ConformalOpen hA N → ℂ) (p : ConformalOpen hA N)
    (hf : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (extendFun hA f) p.val := by
  set D := chartData hA N p
  have hne : Nonempty U := ⟨p⟩
  set e := isothermalChart hA N D hne
  have he : e ∈ atlas ℂ (ConformalOpen hA N) := ⟨D, hne, rfl⟩
  have hpD := mem_chartData_source hA N p
  have hp : p ∈ e.source := by rw [isothermalChart_source]; exact hpD
  set g : ℂ → ℂ := f ∘ e.symm with hgdef
  have hg : ∀ᶠ z in 𝓝 (e p), DifferentiableAt ℂ g z := by
    have h1 : ∀ᶠ z in 𝓝 (e p), z ∈ e.target := e.open_target.mem_nhds (e.map_source hp)
    have h2 : ∀ᶠ z in 𝓝 (e p), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (e.symm z) := by
      have hc : ContinuousAt e.symm (e p) := e.continuousAt_symm (e.map_source hp)
      have hf' : ∀ᶠ y in 𝓝 (e.symm (e p)), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y := by
        rw [e.left_inv hp]; exact hf
      exact hc.eventually hf'
    filter_upwards [h1, h2] with z hz1 hz2
    exact mdifferentiableAt_iff_differentiableAt.1 (hz2.comp z (mdifferentiableAt_atlas_symm he hz1))
  have hgS : ContDiffAt ℝ ∞ g (e p) := by
    have hd : DifferentiableOn ℂ g (interior {z | DifferentiableAt ℂ g z}) := fun z hz =>
      (interior_subset hz : DifferentiableAt ℂ g z).differentiableWithinAt
    have := (hd.contDiffOn (n := ∞) isOpen_interior).contDiffAt (interior_mem_nhds.2 hg)
    exact this.restrict_scalars ℝ
  set φ : M → ℂ := fun x => D.map (chartComplexIso ((c D.idx).coordinates x)) with hφdef
  have hpc : p.val ∈ (c D.idx).chart.source := (c D.idx).source_subset hpD.1.1
  have hcoord : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ChartPlane) ∞ (c D.idx).coordinates p.val :=
    (c D.idx).chart.contMDiffAt_extend
      (IsManifold.subset_maximalAtlas (n := ∞) (hA.mem_atlas D.idx)) hpc
  have hmap : ContDiffAt ℝ ∞ D.map (chartComplexIso ((c D.idx).coordinates p.val)) :=
    D.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds hpD.2)
  have hφ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ p.val :=
    (hmap.comp _ chartComplexIso.contDiff.contDiffAt).comp_contMDiffAt hcoord
  have hgS' : ContDiffAt ℝ ∞ g (φ p.val) := hgS
  have hgφ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (g ∘ φ) p.val := hgS'.comp_contMDiffAt hφ
  refine hgφ.congr_of_eventuallyEq ?_
  have hopen : IsOpen D.chartSource :=
    (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).open_source
  filter_upwards [hopen.mem_nhds hpD] with x hx
  have hxU : x ∈ U := hx.1.2
  have hxe : (mk x hxU : ConformalOpen hA N) ∈ e.source := by
    rw [isothermalChart_source]; exact hx
  have hex : e (mk x hxU) = φ x := rfl
  simp only [extendFun, hxU, dite_true, Function.comp_apply, hgdef, ← hex, e.left_inv hxe]

end ConformalOpen

namespace SurfacePushIn

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

include hU in
theorem pushOpens_subset : ((pushOpens ψ hψ hbij : Opens M) : Set M) ⊆ U := by
  rintro _ ⟨x, -, rfl⟩
  exact hU ⟨x, rfl⟩

/-- The point `ψ x` of the open Riemann surface `Y = ConformalOpen hA Q`. -/
def toY (x : M) : ConformalOpen hA Q := ConformalOpen.mk (ψ x) (hU ⟨x, rfl⟩)

@[simp] theorem val_toY (x : M) : (toY hA hU (Q := Q) x).val = ψ x := rfl

/-- `ψ`, as a map from the conformal interior of `N` to `Y`. -/
def embedY (x : ConformalInterior hA N) : ConformalOpen hA Q := toY hA hU x.val

theorem embedY_eq :
    embedY hA N hU (Q := Q) =
      ConformalOpen.inclusion hA (pushOpens_subset hψ hbij hU) ∘
        pushMap hA hψ hinj hint hbij hor N := rfl

/-- **`ψ : M° → Y` is holomorphic**, when `Q` extends the pushed density. -/
theorem mdifferentiable_embedY
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (embedY hA N hU (Q := Q)) := by
  rw [embedY_eq hA hψ hinj hint hbij hor N hU]
  exact (ConformalOpen.mdifferentiable_inclusion hA (pushOpens_subset hψ hbij hU) hQ).comp
    (mdifferentiable_pushMap hA hψ hinj hint hbij hor N)

/-- **Pull-back of holomorphic functions.** If `f : Y → ℂ` is holomorphic at `ψ x`, then
`f ∘ ψ` is holomorphic at `x` on the conformal interior of `N`. -/
theorem pullback_mdifferentiableAt
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (f : ConformalOpen hA Q → ℂ) (x : ConformalInterior hA N)
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (toY hA hU x.val)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f (toY hA hU y.val)) x :=
  hf.comp x (mdifferentiable_embedY hA hψ hinj hint hbij hor N hU hQ x)

include hψ in
/-- **Smoothness up to the boundary.** If `f : Y → ℂ` is holomorphic near every point of
`ψ '' M`, then `f ∘ ψ` is `C^∞` on `M`, boundary included. -/
theorem contMDiff_pullback (f : ConformalOpen hA Q → ℂ)
    (hf : ∀ x : M, ∀ᶠ y in 𝓝 (toY hA hU x), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => f (toY hA hU x)) := by
  intro x
  have h := (ConformalOpen.contMDiffAt_extendFun hA f (toY hA hU x) (hf x)).comp x (hψ x)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact (ConformalOpen.extendFun_val hA f (toY hA hU y)).symm

include hψ in
theorem contMDiff_re_pullback (f : ConformalOpen hA Q → ℂ)
    (hf : ∀ x : M, ∀ᶠ y in 𝓝 (toY hA hU x), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (f (toY hA hU x)).re) :=
  Complex.reCLM.contDiff.comp_contMDiff (contMDiff_pullback hA hψ hU f hf)

include hψ in
theorem contMDiff_im_pullback (f : ConformalOpen hA Q → ℂ)
    (hf : ∀ x : M, ∀ᶠ y in 𝓝 (toY hA hU x), MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (f (toY hA hU x)).im) :=
  Complex.imCLM.contDiff.comp_contMDiff (contMDiff_pullback hA hψ hU f hf)

/-- **Sup-norm transport**, bound form: `‖f ∘ ψ‖_{C(M)} ≤ B ↔ ‖f‖_{C(ψ M)} ≤ B`. -/
theorem pullback_bound_iff (f : ConformalOpen hA Q → ℂ) (B : ℝ) :
    (∀ x : M, ‖f (toY hA hU x)‖ ≤ B) ↔ ∀ y ∈ range (toY hA hU (Q := Q)), ‖f y‖ ≤ B :=
  (forall_mem_range (p := fun y => ‖f y‖ ≤ B)).symm

/-- **Sup-norm transport**, supremum form. -/
theorem pullback_iSup_norm (f : ConformalOpen hA Q → ℂ) :
    (⨆ x : M, ‖f (toY hA hU x)‖) = ⨆ y : range (toY hA hU (Q := Q)), ‖f y‖ :=
  (iSup_range' (fun y => ‖f y‖) (toY hA hU)).symm

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.ConformalOpen.contMDiff_inclusion
#print axioms PLaplaceGenus.ConformalOpen.mdifferentiable_inclusion
#print axioms PLaplaceGenus.ConformalOpen.contMDiffAt_extendFun
#print axioms PLaplaceGenus.SurfacePushIn.mdifferentiable_embedY
#print axioms PLaplaceGenus.SurfacePushIn.pullback_mdifferentiableAt
#print axioms PLaplaceGenus.SurfacePushIn.contMDiff_pullback
#print axioms PLaplaceGenus.SurfacePushIn.contMDiff_re_pullback
#print axioms PLaplaceGenus.SurfacePushIn.contMDiff_im_pullback
#print axioms PLaplaceGenus.SurfacePushIn.pullback_iSup_norm
