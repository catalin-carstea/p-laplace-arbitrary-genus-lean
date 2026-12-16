import ConformalRecoveryAssembly
import SurfaceTransportDNGerm

/-!
# Premise (R): the enlarged-surface realization

`enlargedRealizationPremise` proves `EnlargedRealizationPremise c`: for a smooth conductivity
density `C` with conformal part `N`, the surface `M` is realized inside the open Riemann surface
`Y = ConformalOpen hA Q₂`, where

* `ψ : M → M` is the push-in and `Q` the extension of the pushed density `pushDensity … N` to an
  open set `U ⊇ range ψ` (`exists_pushIn_extension_of_smooth`, used through the renamed copies
  `EnlargedRealizationPush*`, since `SurfacePushInDensity` cannot be imported together with
  `ConformalRecoveryAssembly`);
* `U₂` is the connected component of `U` containing `range ψ` and `Q₂` the restriction of `Q`;
* the embedding is `emb = toY : x ↦ ψ x`;
* `Ω` is the connected component, containing `range ψ`, of an open `V` with
  `range ψ ⊆ V ⊆ closure V ⊆ U₂`, and `K = closure Ω` (both read in `Y`);
* `F` is a finite holomorphic chart family covering `K` (`HolChartFamily.exists_covers`).

Topological inputs proved here: in a surface with boundary every point has arbitrarily small
connected chart half-balls whose interior parts are connected and nonempty; hence `M` is locally
connected, `interior M` is dense, and `interior M` is preconnected when `M` is.

`holAt_iff` uses that `ψ : M° → Y` is a biholomorphism onto an open set: one direction is
`pullback_mdifferentiableAt`, the other uses the holomorphic inverse `pullMap` and the fact that
the inclusion of conformal open sets is a chart-wise identity
(`mdifferentiableAt_of_comp_inclusion`).

In addition, `EnlargedConformalRealization.SmoothGerms R` (every germ near `range emb` pulls back
to a function smooth up to the boundary of `M`) holds for this realization:
`enlargedRealizationPremise'` proves the strengthened premise `EnlargedRealizationPremise'`.
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace EnlargedRealization

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

theorem convex_range_halfSpace : Convex ℝ (range (𝓡∂ 2)) := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  intro a ha b hb s t hs ht _
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
  positivity

/-- **Chart half-balls.** Every neighbourhood of a point contains an open preconnected
neighbourhood whose interior part is preconnected and nonempty. -/
theorem exists_halfBall (x : M) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsPreconnected V ∧
      IsPreconnected (V ∩ (𝓡∂ 2).interior M) ∧ (V ∩ (𝓡∂ 2).interior M).Nonempty := by
  set e := extChartAt (𝓡∂ 2) x with he
  have h1 : e.symm ⁻¹' W ∩ e.target ∈ 𝓝[range (𝓡∂ 2)] (e x) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds hW))
      (extChartAt_target_mem_nhdsWithin x)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set S := Metric.ball (e x) ε ∩ range (𝓡∂ 2) with hSdef
  set S' := Metric.ball (e x) ε ∩ interior (range (𝓡∂ 2)) with hS'def
  have hST : S ⊆ e.target := fun z hz => (hsub hz).2
  have hS'S : S' ⊆ S := inter_subset_inter_right _ interior_subset
  set V := e.source ∩ e ⁻¹' Metric.ball (e x) ε with hVdef
  have hVo : IsOpen V := isOpen_extChartAt_preimage' x Metric.isOpen_ball
  have hxV : x ∈ V :=
    ⟨mem_extChartAt_source x, show e x ∈ Metric.ball (e x) ε from Metric.mem_ball_self hε⟩
  -- interior points of `V` are those with positive normal coordinate
  have hcrit : ∀ y ∈ V, y ∈ (𝓡∂ 2).interior M ↔ e y ∈ interior (range (𝓡∂ 2)) := by
    intro y hy
    have hys : y ∈ (chartAt (EuclideanHalfSpace 2) x).source := by
      have := hy.1
      rwa [extChartAt_source] at this
    have hiff := (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 2) x) hys
    change (𝓡∂ 2).IsInteriorPoint y ↔ _
    rw [hiff]
    change e y ∈ interior e.target ↔ _
    constructor
    · exact fun h => interior_mono (extChartAt_target_subset_range x) h
    · intro h
      have hS'o : IsOpen S' := Metric.isOpen_ball.inter isOpen_interior
      exact interior_maximal (hS'S.trans hST) hS'o ⟨hy.2, h⟩
  have key1 : V = e.symm '' S := by
    ext y
    constructor
    · rintro ⟨hys, hyb⟩
      exact ⟨e y, ⟨hyb, extChartAt_target_subset_range x (e.map_source hys)⟩, e.left_inv hys⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.map_target (hST hz), ?_⟩
      show e (e.symm z) ∈ Metric.ball (e x) ε
      rw [e.right_inv (hST hz)]
      exact hz.1
  have key2 : V ∩ (𝓡∂ 2).interior M = e.symm '' S' := by
    ext y
    constructor
    · rintro ⟨hyV, hyI⟩
      refine ⟨e y, ⟨hyV.2, (hcrit y hyV).1 hyI⟩, e.left_inv hyV.1⟩
    · rintro ⟨z, hz, rfl⟩
      have hyV : e.symm z ∈ V := by rw [key1]; exact ⟨z, hS'S hz, rfl⟩
      refine ⟨hyV, (hcrit _ hyV).2 ?_⟩
      rw [e.right_inv (hST (hS'S hz))]
      exact hz.2
  have hcont : ContinuousOn e.symm S := (continuousOn_extChartAt_symm x).mono hST
  refine ⟨V, hVo, hxV, ?_, ?_, ?_, ?_⟩
  · rw [key1]
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).1
  · rw [key1]
    exact ((convex_ball _ _).inter convex_range_halfSpace).isPreconnected.image _ hcont
  · rw [key2]
    exact ((convex_ball _ _).inter convex_range_halfSpace.interior).isPreconnected.image _
      (hcont.mono hS'S)
  · rw [key2]
    set z : E2 := e x + (ε / 2) • EuclideanSpace.single 0 1 with hz
    refine ⟨e.symm z, z, ⟨?_, ?_⟩, rfl⟩
    · have hn : ‖(ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = ε / 2 := by
        simp [norm_smul, abs_of_pos hε]
      rw [Metric.mem_ball, dist_eq_norm, hz, add_sub_cancel_left, hn]
      exact half_lt_self hε
    · rw [interior_range_modelWithCornersEuclideanHalfSpace]
      have h0 : 0 ≤ (e x) 0 := by
        have : e x ∈ range (𝓡∂ 2) := extChartAt_target_subset_range x (mem_extChartAt_target x)
        rw [range_modelWithCornersEuclideanHalfSpace] at this
        exact this
      have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
      simp only [mem_ofPred_eq, hz, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [h1]
      linarith [half_pos hε]

theorem locallyConnectedSpace : LocallyConnectedSpace M :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x W hW => by
    obtain ⟨V, hVo, hxV, hVW, hVc, -⟩ := exists_halfBall x hW
    exact ⟨V, hVW, hVo, hxV, ⟨x, hxV⟩, hVc⟩

/-- The interior of a surface with boundary is dense. -/
theorem closure_interior_eq_univ : closure ((𝓡∂ 2).interior M) = univ :=
  eq_univ_of_forall fun x => mem_closure_iff_nhds.2 fun W hW => by
    obtain ⟨V, -, -, hVW, -, -, y, hy⟩ := exists_halfBall x hW
    exact ⟨y, hVW hy.1, hy.2⟩

/-- **The interior of a connected surface with boundary is connected.** -/
theorem isPreconnected_interior [PreconnectedSpace M] :
    IsPreconnected ((𝓡∂ 2).interior M) := by
  set I := (𝓡∂ 2).interior M
  intro u v hu hv hIuv ⟨a, haI, hau⟩ ⟨b, hbI, hbv⟩
  by_contra hne
  have hdisj : ∀ x, x ∈ closure (I ∩ u) → x ∈ closure (I ∩ v) → False := by
    intro x hxA hxB
    obtain ⟨V, hVo, hxV, -, -, hVc, -⟩ := exists_halfBall x (univ_mem (f := 𝓝 x))
    obtain ⟨p, hpV, hpA⟩ := mem_closure_iff.1 hxA V hVo hxV
    obtain ⟨q, hqV, hqB⟩ := mem_closure_iff.1 hxB V hVo hxV
    obtain ⟨r, hrVI, hruv⟩ := hVc u v hu hv (fun y hy => hIuv hy.2)
      ⟨p, ⟨hpV, hpA.1⟩, hpA.2⟩ ⟨q, ⟨hqV, hqB.1⟩, hqB.2⟩
    exact hne ⟨r, hrVI.2, hruv⟩
  have hcov : closure (I ∩ u) ∪ closure (I ∩ v) = univ := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hIuv,
      closure_interior_eq_univ]
  have hcompl : closure (I ∩ u) = (closure (I ∩ v))ᶜ := by
    ext x
    constructor
    · exact fun hx hx' => hdisj x hx hx'
    · intro hx
      rcases (hcov ▸ mem_univ x : x ∈ closure (I ∩ u) ∪ closure (I ∩ v)) with h | h
      · exact h
      · exact absurd h hx
  have hcl : IsClopen (closure (I ∩ u)) := ⟨isClosed_closure, hcompl ▸ isClosed_closure.isOpen_compl⟩
  have huniv := hcl.eq_univ ⟨a, subset_closure ⟨haI, hau⟩⟩
  exact hdisj b (huniv ▸ mem_univ b) (subset_closure ⟨hbI, hbv⟩)

end Topology

section Riemann

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- `MDifferentiableAt` gives holomorphy in every chart of a family. -/
theorem holAt_of_mdifferentiableAt {κ : Type*} (F : HolChartFamily Y κ) {f : Y → ℂ} {y : Y}
    (h : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y) : F.HolAt f y := by
  intro j hj
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ((F.chart j).symm (F.chart j y)) := by
    rw [(F.chart j).left_inv hj]
    exact h
  exact mdifferentiableAt_iff_differentiableAt.1
    (h1.comp _ (mdifferentiableAt_atlas_symm (F.chart_mem_atlas j) ((F.chart j).map_source hj)))

end Riemann

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

theorem openDomain_mono (d : RelativelyCompactSurfaceChart M) {U U' : Set M} (h : U ⊆ U') :
    d.openDomain U ⊆ d.openDomain U' :=
  image_mono (inter_subset_inter_right _ h)

/-- Restriction of an open conformal density to a smaller open set. -/
def restrictDensity {U U' : Opens M} (Q : OpenConformalDensity c U) (h : (U' : Set M) ⊆ U) :
    OpenConformalDensity c U' where
  subset_interior := h.trans Q.subset_interior
  coeff := Q.coeff
  contDiffOn i k l := (Q.contDiffOn i k l).mono (openDomain_mono _ h)
  posDef i q hq := Q.posDef i q (openDomain_mono _ h hq)
  det_eq_one i q hq := Q.det_eq_one i q (openDomain_mono _ h hq)
  change_coordinates i j q hq hq' := Q.change_coordinates i j q hq (openDomain_mono _ h hq')

/-- **Holomorphy descends along the inclusion of conformal open sets**: the inclusion is the
identity in an isothermal chart and its lift. -/
theorem mdifferentiableAt_of_comp_inclusion (hA : OrientedSurfaceCover c) {U U' : Opens M}
    {N : OpenConformalDensity c U} {N' : OpenConformalDensity c U'} (hUU' : (U : Set M) ⊆ U')
    (hcoeff : ∀ i, ∀ q ∈ (c i).openDomain U, N'.coeff i q = N.coeff i q)
    (f : ConformalOpen hA N' → ℂ) (x : ConformalOpen hA N)
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f ∘ ConformalOpen.inclusion hA hUU') x) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (ConformalOpen.inclusion hA hUU' x) := by
  set incl := ConformalOpen.inclusion hA (N := N) (N' := N') hUU' with hincl
  set D := ConformalOpen.chartData hA N x
  have hne : Nonempty U := ⟨x⟩
  have hne' : Nonempty U' := ⟨incl x⟩
  set e := ConformalOpen.isothermalChart hA N D hne
  set e' := ConformalOpen.isothermalChart hA N' (D.lift hUU' hcoeff) hne'
  have he : e ∈ atlas ℂ (ConformalOpen hA N) := ⟨D, hne, rfl⟩
  have he' : e' ∈ atlas ℂ (ConformalOpen hA N') := ⟨_, hne', rfl⟩
  have hsrc : ∀ y : ConformalOpen hA N, y ∈ e.source → incl y ∈ e'.source := by
    intro y hy
    rw [ConformalOpen.isothermalChart_source] at hy ⊢
    exact ⟨⟨hy.1.1, hUU' hy.1.2⟩, hy.2⟩
  have hx : x ∈ e.source := by
    rw [ConformalOpen.isothermalChart_source]
    exact ConformalOpen.mem_chartData_source hA N x
  have hcomm : ∀ y, e' (incl y) = e y := fun y => rfl
  have hd : DifferentiableAt ℂ ((f ∘ incl) ∘ e.symm) (e x) := by
    have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f ∘ incl) (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact hf
    exact mdifferentiableAt_iff_differentiableAt.1
      (h1.comp _ (mdifferentiableAt_atlas_symm he (e.map_source hx)))
  refine mdifferentiableAt_of_differentiableAt_chart he' (hsrc x hx) ?_
  rw [hcomm]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
  have hy := e.map_target hz
  have h2 : e'.symm z = incl (e.symm z) := by
    conv_lhs => rw [← e.right_inv hz, ← hcomm]
    exact e'.left_inv (hsrc _ hy)
  simp only [Function.comp_apply, h2]

end EnlargedRealization

open EnlargedRealization

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

namespace SurfacePushIn

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

/-- **Converse of `pullback_mdifferentiableAt`.** If `x ↦ f (ψ x)` is holomorphic at `x` on the
conformal interior of `N`, then `f` is holomorphic at `ψ x` on `Y`. -/
theorem mdifferentiableAt_of_pullback
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    (f : ConformalOpen hA Q → ℂ) (x : ConformalInterior hA N)
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun y : ConformalInterior hA N => f (toY hA hU y.val)) x) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f (toY hA hU x.val) := by
  have hsub := pushOpens_subset hψ hbij hU
  have h1 : f ∘ ConformalOpen.inclusion hA (N' := Q) hsub =
      (fun y : ConformalInterior hA N => f (toY hA hU y.val)) ∘
        pullMap hA hψ hinj hint hbij hor N := by
    funext q
    simp only [Function.comp_apply]
    congr 1
    apply ConformalOpen.val_injective
    simp only [ConformalOpen.val_inclusion, val_toY, psi_pullMap_val]
  have hg : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f ∘ ConformalOpen.inclusion hA (N' := Q) hsub)
      (pushMap hA hψ hinj hint hbij hor N x) := by
    rw [h1]
    have hf' : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
        (fun y : ConformalInterior hA N => f (toY hA hU y.val))
        (pullMap hA hψ hinj hint hbij hor N (pushMap hA hψ hinj hint hbij hor N x)) := by
      rw [pullMap_pushMap]
      exact hf
    exact hf'.comp _ (mdifferentiable_pullMap hA hψ hinj hint hbij hor N _)
  exact mdifferentiableAt_of_comp_inclusion hA hsub hQ f _ hg

end SurfacePushIn

universe u

namespace EnlargedConformalRealization

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}

/-- Every germ holomorphic near `range emb` pulls back along `emb` to a function smooth up to the
boundary of `M`. -/
def SmoothGerms (R : EnlargedConformalRealization hA N) : Prop :=
  ∀ u : R.F.germAlgebra R.img, ∃ φ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ ∧
    ∀ x, φ x = (u : R.img → ℂ) (R.homeo x)

end EnlargedConformalRealization

open EnlargedRealization

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- **(R') Enlarged-surface realization with smooth germ pull-backs.** -/
def EnlargedRealizationPremise' (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c),
      ∃ R : EnlargedConformalRealization hA
        (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient), R.SmoothGerms

/-- **Premise (R'), proved.** -/
theorem enlargedRealizationPremise' {c : ι → RelativelyCompactSurfaceChart M} [CompactSpace M]
    [ConnectedSpace M] : EnlargedRealizationPremise' c := by
  intro hA hcover hbd C hC
  set N := C.toInteriorConformalDensity hC hA.mem_atlas hA.orient with hNdef
  have hcov : ∀ x ∈ (𝓡∂ 2).boundary M, ∃ k, x ∈ (c k).source := fun x _ => by
    have : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    obtain ⟨k, hk⟩ := mem_iUnion.1 this
    exact ⟨k, (c k).innerSource_subset_source hk⟩
  obtain ⟨ψ, hψ, hinj, hint, hbij, hor, -, hcpt, -, h7, -, -, -, -, -, -, -, U, hU, Q, hQ⟩ :=
    SurfacePushIn.exists_pushIn_extension_of_smooth hA hcov C hC
  obtain ⟨b, hb⟩ := hbd
  have := locallyConnectedSpace (M := M)
  have hrc : IsPreconnected (range ψ) := isPreconnected_range hψ.continuous
  -- the connected open set `U₂ ⊇ range ψ`
  set W2 := connectedComponentIn (U : Set M) (ψ b) with hW2def
  have hW2o : IsOpen W2 := U.isOpen.connectedComponentIn
  have hψW2 : range ψ ⊆ W2 := hrc.subset_connectedComponentIn (mem_range_self b) hU
  have hW2U : W2 ⊆ U := connectedComponentIn_subset _ _
  have hW2c : IsConnected W2 := isConnected_connectedComponentIn_iff.2 (hU (mem_range_self b))
  obtain ⟨V, hVo, hψV, hVW2, hVc⟩ := exists_open_between_and_isCompact_closure hcpt hW2o hψW2
  -- the connected open set `Ω ⊇ range ψ` with compact closure in `U₂`
  set W := connectedComponentIn V (ψ b) with hWdef
  have hWo : IsOpen W := hVo.connectedComponentIn
  have hψW : range ψ ⊆ W := hrc.subset_connectedComponentIn (mem_range_self b) hψV
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hclW : closure W ⊆ W2 := (closure_mono hWV).trans hVW2
  have hclWc : IsCompact (closure W) := hVc.of_isClosed_subset isClosed_closure (closure_mono hWV)
  let U2 : Opens M := ⟨W2, hW2o⟩
  let Q2 : OpenConformalDensity c U2 := restrictDensity Q hW2U
  have hU2 : range ψ ⊆ (U2 : Set M) := hψW2
  have hQ2 : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q2.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := hQ
  let emb : M → ConformalOpen hA Q2 := SurfacePushIn.toY hA hU2
  have hembc : Continuous emb := Continuous.subtype_mk hψ.continuous _
  have hembi : Injective emb := fun x y h => hinj (congrArg ConformalOpen.val h)
  have hvalemb := ConformalOpen.isOpenEmbedding_val (hA := hA) (N := Q2)
  have hvalrange : range (ConformalOpen.val : ConformalOpen hA Q2 → M) = W2 := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.val_mem, fun hx => ⟨ConformalOpen.mk x hx, rfl⟩⟩
  set K : Set (ConformalOpen hA Q2) := ConformalOpen.val ⁻¹' closure W with hKdef
  set Ω : Set (ConformalOpen hA Q2) := ConformalOpen.val ⁻¹' W with hΩdef
  have hK : IsCompact K := hvalemb.isInducing.isCompact_preimage' hclWc (hvalrange ▸ hclW)
  obtain ⟨s, F0, hF0⟩ := HolChartFamily.exists_covers hK
  let F : HolChartFamily (ConformalOpen hA Q2) (Fin s.card) :=
    { chart := fun i => F0.chart (s.equivFin.symm i)
      chart_mem_atlas := fun i => F0.chart_mem_atlas _
      core := fun i => F0.core (s.equivFin.symm i)
      isCompact_core := fun i => F0.isCompact_core _
      core_subset_target := fun i => F0.core_subset_target _ }
  have hF : F.covers K := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF0 hy)
    refine mem_iUnion.2 ⟨s.equivFin j, ?_⟩
    show y ∈ (F0.chart (s.equivFin.symm (s.equivFin j))).symm ''
      interior (F0.core (s.equivFin.symm (s.equivFin j)))
    rw [Equiv.symm_apply_apply]
    exact hj
  -- interior of the image
  have hint_iff : ∀ x, x ∈ (𝓡∂ 2).interior M ↔ emb x ∈ interior (range emb) := by
    intro x
    constructor
    · intro hx
      exact SurfacePushIn.toY_mem_interior_range hA hψ hbij hU2 hx
    · intro hx
      have h1 : ConformalOpen.val (emb x) ∈ interior (ConformalOpen.val '' range emb) :=
        hvalemb.isOpenMap.image_interior_subset _ ⟨_, hx, rfl⟩
      have h2 : ConformalOpen.val '' range emb = range ψ := by
        rw [← range_comp]
        rfl
      rw [h2, h7] at h1
      obtain ⟨z, hz, hzx⟩ := h1
      exact hinj hzx ▸ hz
  have hintEq : interior (range emb) = emb '' (𝓡∂ 2).interior M := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := interior_subset hy
      exact ⟨x, (hint_iff x).2 hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (hint_iff x).1 hx
  have hpre : IsPreconnected (interior (range emb)) := by
    rw [hintEq]
    exact isPreconnected_interior.image _ hembc.continuousOn
  have hcl : range emb ⊆ closure (interior (range emb)) := by
    rintro _ ⟨x, rfl⟩
    rw [hintEq]
    refine image_closure_subset_closure_image hembc ⟨x, ?_, rfl⟩
    rw [closure_interior_eq_univ]
    trivial
  have hbint : b ∉ (𝓡∂ 2).interior M := fun h =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := M)).ne_of_mem h hb rfl
  have hS : F.GermSetting K Ω (range emb) :=
    { hK := hK
      hKc := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
        have hsub : W2 ⊆ closure W := fun x hx => by
          have : ConformalOpen.mk (hA := hA) (N := Q2) x hx ∈ K := hne ▸ mem_univ _
          exact this
        have heq : closure W = W2 := subset_antisymm hclW hsub
        have hclo : IsClopen W2 := ⟨heq ▸ isClosed_closure, hW2o⟩
        have huniv := hclo.eq_univ ⟨ψ b, hψW2 (mem_range_self b)⟩
        exact hbint (Q.subset_interior (hW2U (huniv ▸ mem_univ b)))
      hF := hF
      hΩ := hWo.preimage hvalemb.continuous
      hΩK := interior_maximal (preimage_mono subset_closure) (hWo.preimage hvalemb.continuous)
      hΩc := by
        rw [← hvalemb.isInducing.isPreconnected_image,
          image_preimage_eq_of_subset (hvalrange ▸ (subset_closure.trans hclW))]
        exact hWc
      hMc := isCompact_range hembc
      hMconn := isPreconnected_range hembc
      hMΩ := by
        rintro _ ⟨x, rfl⟩
        exact hψW (mem_range_self x)
      hM := by
        by_contra hne
        have hsub : W ⊆ range ψ := by
          intro w hw
          by_contra hwr
          refine hne ⟨ConformalOpen.mk w (subset_closure.trans hclW hw), hw, ?_⟩
          rintro ⟨z, hz⟩
          exact hwr ⟨z, congrArg ConformalOpen.val hz⟩
        have heq : range ψ = W := subset_antisymm hψW hsub
        have hclo : IsClopen (range ψ) := ⟨hcpt.isClosed, heq ▸ hWo⟩
        have huniv := hclo.eq_univ ⟨ψ b, mem_range_self b⟩
        obtain ⟨z, hz⟩ := (huniv ▸ mem_univ b : b ∈ range ψ)
        exact hbint (hz ▸ hint z) }
  have hhol : ∀ (x : M) (hx : x ∈ (𝓡∂ 2).interior M) (f : ConformalOpen hA Q2 → ℂ),
      F.HolAt f (emb x) ↔
        MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f (emb y.val))
          (ConformalInterior.mk x hx) := by
    intro x hx f
    constructor
    · intro h
      obtain ⟨j, hj⟩ := hS.exists_source (mem_range_self x)
      exact SurfacePushIn.pullback_mdifferentiableAt hA hψ hinj hint hbij hor N hU2 hQ2 f _
        (h.mdifferentiableAt hj)
    · intro h
      exact holAt_of_mdifferentiableAt F
        (SurfacePushIn.mdifferentiableAt_of_pullback hA hψ hinj hint hbij hor N hU2 hQ2 f _ h)
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  have := U2.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hsig : SigmaCompactSpace (ConformalOpen hA Q2) := inferInstanceAs (SigmaCompactSpace U2)
  have hconn : ConnectedSpace (ConformalOpen hA Q2) := isConnected_iff_connectedSpace.1 hW2c
  refine ⟨{ Y := ConformalOpen hA Q2
            instSigma := hsig
            instConnected := hconn
            κ := Fin s.card
            F := F
            K := K
            Ω := Ω
            emb := emb
            isEmbedding := (hembc.isClosedEmbedding hembi).isEmbedding
            setting := hS
            mem_interior_iff := hint_iff
            isPreconnected_interior := hpre
            subset_closure_interior := hcl
            holAt_iff := hhol }, ?_⟩
  intro u
  obtain ⟨f, V', hV', hMV', hf, hu⟩ := u.2
  refine ⟨fun x => f (emb x), SurfacePushIn.contMDiff_pullback hA hψ hU2 f ?_,
    fun x => (hu ⟨emb x, mem_range_self x⟩).symm⟩
  intro x
  obtain ⟨j, hj⟩ := hS.exists_source (mem_range_self x)
  filter_upwards [hV'.mem_nhds (hMV' (mem_range_self x)), (F.chart j).open_source.mem_nhds hj]
    with y hy hyj
  exact (hf y hy).mdifferentiableAt hyj

/-- **Premise (R), proved.** -/
theorem enlargedRealizationPremise {c : ι → RelativelyCompactSurfaceChart M} [CompactSpace M]
    [ConnectedSpace M] : EnlargedRealizationPremise c := fun hA hcover hbd C hC =>
  let ⟨R, _⟩ := enlargedRealizationPremise' hA hcover hbd C hC
  ⟨R⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.EnlargedRealization.isPreconnected_interior
#print axioms PLaplaceGenus.SurfacePushIn.mdifferentiableAt_of_pullback
#print axioms PLaplaceGenus.enlargedRealizationPremise'
#print axioms PLaplaceGenus.enlargedRealizationPremise
