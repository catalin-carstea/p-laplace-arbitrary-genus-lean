import ConformalRecoveryAssemblyPullback
import ConformalRecoveryAssemblyGHol

/-!
# Realizing a surface as a compact domain in an open Riemann surface

The setting of §4 of `inverse-uniqueness.tex`: the surface `M` with the conformal structure
`N` sits as a compact domain in an open Riemann surface `Y` (the paper's `X_j`), and functions
"holomorphic near `M`" are germs on `Y`.

Riemann-surface facts, on `Y` (namespace `HolChartFamily`):

* `HolAt.congr_eventually` : holomorphy at a point depends only on the germ.
* `HolAt.comp_of_chartDifferentiable` : composition with a map that is holomorphic in charts.
* `mem_closure_diff_singleton` : a set contained in the closure of its interior has no isolated
  points (the hypothesis `hacc` of `charMapG_inverse`).
* `eq_zero_of_eq_zero_off_interior` : **maximum principle.** A function continuous on a compact
  `M'` and holomorphic on its preconnected interior, vanishing on `M' \ interior M'` (nonempty),
  vanishes on `M'`, provided `M' ⊆ closure (interior M')`.

The structure `EnlargedConformalRealization hA N` bundles a Riemann surface `Y`, a finite chart
family with the standing hypotheses `GermSetting` of Lemma 10, and an embedding `emb : M → Y`
sending interior points exactly to interior points of `M' = range emb` and identifying
holomorphy on `Y` at interior points with holomorphy on `ConformalInterior hA N`.

* `IsHolInside hA N φ` : `φ : M → ℂ` is holomorphic for `N` at every interior point.
* `EnlargedConformalRealization.eq_of_boundary_eq` : functions continuous on `M` and holomorphic
  inside are determined by their boundary values (from the maximum principle on `Y`).
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

section OneSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {κ : Type*}
  {F : HolChartFamily Y κ}

/-- Holomorphy at a point depends only on the germ. -/
theorem HolAt.congr_eventually {f g : Y → ℂ} {y : Y} (hf : F.HolAt f y)
    (h : ∀ᶠ z in 𝓝 y, f z = g z) : F.HolAt g y := by
  intro j hj
  refine (hf j hj).congr_of_eventuallyEq ?_
  filter_upwards [(asm_tendsto_chart_symm hj).eventually h] with w hw
  exact hw.symm

/-- Every point of `Y` is a limit of other points. -/
theorem frequently_ne_nhds (p : Y) {U : Set Y} (hU : U ∈ 𝓝 p) : ∃ q ∈ U, q ≠ p := by
  set e := chartAt ℂ p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have hW : U ∩ e.source ∈ 𝓝 p := inter_mem hU (e.open_source.mem_nhds hp)
  have hc : ContinuousAt e.symm (e p) := e.continuousAt_symm (e.map_source hp)
  have hW' : e.symm ⁻¹' (U ∩ e.source) ∩ e.target ∈ 𝓝 (e p) := by
    refine inter_mem (hc.preimage_mem_nhds ?_) (e.open_target.mem_nhds (e.map_source hp))
    rwa [e.left_inv hp]
  have hne : (𝓝[≠] (e p)).NeBot := inferInstance
  obtain ⟨z, hz, hzne⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {e p}ᶜ) hW').and
    (self_mem_nhdsWithin (s := {e p}ᶜ))).exists
  refine ⟨e.symm z, hz.1.1, fun h => hzne ?_⟩
  rw [← e.right_inv hz.2, h]
  rfl

/-- A set contained in the closure of its interior has no isolated points. -/
theorem mem_closure_diff_singleton {M' : Set Y} (hM' : M' ⊆ closure (interior M')) {p : Y}
    (hp : p ∈ M') : p ∈ closure (M' \ {p}) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  by_cases hpi : p ∈ interior M'
  · obtain ⟨q, hq, hqp⟩ := frequently_ne_nhds p (inter_mem hU (isOpen_interior.mem_nhds hpi))
    exact ⟨q, hq.1, interior_subset hq.2, hqp⟩
  · obtain ⟨q, hqU, hqi⟩ := mem_closure_iff_nhds.1 (hM' hp) U hU
    exact ⟨q, hqU, interior_subset hqi, fun h => hpi (h ▸ hqi)⟩

/-- **Maximum principle.** -/
theorem eq_zero_of_eq_zero_off_interior {K Ω M' : Set Y} (S : GermSetting F K Ω M')
    (hpre : IsPreconnected (interior M')) (hcl : M' ⊆ closure (interior M'))
    {H : Y → ℂ} (hHc : ContinuousOn H M') (hH : ∀ y ∈ interior M', F.HolAt H y)
    (hbd : ∀ y ∈ M', y ∉ interior M' → H y = 0) (hne : ∃ y ∈ M', y ∉ interior M') :
    ∀ y ∈ M', H y = 0 := by
  obtain ⟨b, hbM, hbi⟩ := hne
  obtain ⟨p, hpM, hmax⟩ := S.hMc.exists_isMaxOn ⟨b, hbM⟩ (continuous_norm.comp_continuousOn hHc)
  have hmax' : ∀ y ∈ M', ‖H y‖ ≤ ‖H p‖ := fun y hy => hmax hy
  by_cases hpi : p ∈ interior M'
  · -- `H` is locally constant at `p`
    obtain ⟨j, hj⟩ := S.exists_source hpM
    set e := F.chart j
    have hloc : ∀ᶠ w in 𝓝 (e p), (H ∘ e.symm) w = (H ∘ e.symm) (e p) := by
      have hV : ∀ᶠ w in 𝓝 (e p), e.symm w ∈ interior M' ∧ w ∈ e.target := by
        refine ((asm_tendsto_chart_symm hj).eventually (isOpen_interior.mem_nhds hpi)).and
          (e.open_target.mem_nhds (e.map_source hj))
      refine PLaplaceGenus.AsmComplex.eventually_eq_of_isLocalMax_norm ?_ ?_
      · filter_upwards [hV] with w hw
        have hs : e.symm w ∈ e.source := e.map_target hw.2
        have := hH _ hw.1 j hs
        rwa [e.right_inv hw.2] at this
      · filter_upwards [hV] with w hw
        simp only [Function.comp_apply, e.left_inv hj]
        exact hmax' _ (interior_subset hw.1)
    have hloc' : ∀ᶠ y in 𝓝 p, H y - H p = 0 := by
      filter_upwards [(e.continuousAt hj).eventually hloc, e.open_source.mem_nhds hj] with y hy hys
      simp only [Function.comp_apply, e.left_inv hys, e.left_inv hj] at hy
      rw [hy, sub_self]
    have hcov : ∀ y ∈ interior M', ∃ j, y ∈ (F.chart j).source := fun y hy =>
      S.exists_source (interior_subset hy)
    have hid := eventually_eq_zero_of_isPreconnected (b := fun y => H y - H p) isOpen_interior
      hpre hcov (fun y hy => (hH y hy).sub (holAt_const (H p) y)) hpi hloc'
    have hint : ∀ y ∈ interior M', H y = H p := fun y hy =>
      sub_eq_zero.mp (hid y hy).self_of_nhds
    have hall : ∀ y ∈ M', H y = H p := by
      intro y hy
      have hcw : ContinuousWithinAt H (interior M') y :=
        (hHc y hy).mono interior_subset
      have hmem := hcw.mem_closure_image (hcl hy)
      have hsub : H '' interior M' ⊆ {H p} := by
        rintro _ ⟨z, hz, rfl⟩
        exact hint z hz
      have := closure_mono hsub hmem
      rwa [closure_singleton] at this
    have hp0 : H p = 0 := (hall b hbM).symm.trans (hbd b hbM hbi)
    intro y hy
    rw [hall y hy, hp0]
  · have hp0 : H p = 0 := hbd p hpM hpi
    intro y hy
    have := hmax' y hy
    rw [hp0, norm_zero] at this
    exact norm_le_zero_iff.mp this

end OneSurface

/-- **Composition with a map holomorphic in charts.** -/
theorem HolAt.comp_of_chartDifferentiable {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁]
    [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] {κ₁ κ₂ : Type*} {F₁ : HolChartFamily Y₁ κ₁}
    {F₂ : HolChartFamily Y₂ κ₂} {j : Y₁ → Y₂} {p : Y₁} {g : Y₂ → ℂ}
    (hg : F₂.HolAt g (j p)) (hjc : ContinuousAt j p) {k : κ₂} (hk : j p ∈ (F₂.chart k).source)
    (hjhol : ∀ i, p ∈ (F₁.chart i).source →
      DifferentiableAt ℂ (F₂.chart k ∘ j ∘ (F₁.chart i).symm) (F₁.chart i p)) :
    F₁.HolAt (g ∘ j) p := by
  intro i hi
  have hgk := hg k hk
  have e : (F₂.chart k ∘ j ∘ (F₁.chart i).symm) (F₁.chart i p) = F₂.chart k (j p) := by
    simp [(F₁.chart i).left_inv hi]
  rw [← e] at hgk
  refine (hgk.comp _ (hjhol i hi)).congr_of_eventuallyEq ?_
  filter_upwards [(asm_tendsto_chart_symm hi).eventually
    (hjc.eventually ((F₂.chart k).open_source.mem_nhds hk))] with z hz
  simp [(F₂.chart k).left_inv hz]

end HolChartFamily

open HolChartFamily

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- `φ : M → ℂ` is holomorphic for the conformal structure `N` at every interior point. -/
def IsHolInside (hA : OrientedSurfaceCover c) (N : InteriorConformalDensity c) (φ : M → ℂ) :
    Prop :=
  ∀ (x : M) (hx : x ∈ (𝓡∂ 2).interior M),
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => φ y.val)
      (ConformalInterior.mk x hx)

theorem IsHolInside.sub {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}
    {φ ψ : M → ℂ} (hφ : IsHolInside hA N φ) (hψ : IsHolInside hA N ψ) :
    IsHolInside hA N (fun x => φ x - ψ x) := fun x hx => (hφ x hx).sub (hψ x hx)

theorem IsHolInside.add {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}
    {φ ψ : M → ℂ} (hφ : IsHolInside hA N φ) (hψ : IsHolInside hA N ψ) :
    IsHolInside hA N (fun x => φ x + ψ x) := fun x hx => (hφ x hx).add (hψ x hx)

theorem IsHolInside.mul {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}
    {φ ψ : M → ℂ} (hφ : IsHolInside hA N φ) (hψ : IsHolInside hA N ψ) :
    IsHolInside hA N (fun x => φ x * ψ x) := fun x hx => (hφ x hx).mul (hψ x hx)

theorem isHolInside_const {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}
    (a : ℂ) : IsHolInside hA N (fun _ => a) := fun _ _ => mdifferentiableAt_const

universe u

/-- **Enlarged-surface realization** of `(M, N)`: a Riemann surface `Y` with a finite family of
charts satisfying the standing hypotheses of Lemma 10 (`GermSetting`) for the compact image
`range emb` of an embedding `emb : M → Y`, which maps interior points exactly to interior points
of `range emb` and identifies holomorphy on `Y` with holomorphy for `N` at interior points. The
interior of `range emb` is preconnected and dense in `range emb`. -/
structure EnlargedConformalRealization {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hA : OrientedSurfaceCover c) (N : InteriorConformalDensity c) where
  /-- The open Riemann surface. -/
  Y : Type u
  [instTop : TopologicalSpace Y]
  [instCharted : ChartedSpace ℂ Y]
  [instManifold : IsManifold 𝓘(ℂ, ℂ) ∞ Y]
  [instT2 : T2Space Y]
  [instSigma : SigmaCompactSpace Y]
  [instConnected : ConnectedSpace Y]
  /-- Index type of the chart family. -/
  κ : Type
  [instFintype : Fintype κ]
  /-- The chart family. -/
  F : HolChartFamily Y κ
  K : Set Y
  Ω : Set Y
  /-- The embedding of `M`. -/
  emb : M → Y
  isEmbedding : Topology.IsEmbedding emb
  setting : F.GermSetting K Ω (range emb)
  mem_interior_iff : ∀ x : M, x ∈ (𝓡∂ 2).interior M ↔ emb x ∈ interior (range emb)
  isPreconnected_interior : IsPreconnected (interior (range emb))
  subset_closure_interior : range emb ⊆ closure (interior (range emb))
  holAt_iff : ∀ (x : M) (hx : x ∈ (𝓡∂ 2).interior M) (f : Y → ℂ),
    F.HolAt f (emb x) ↔
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f (emb y.val))
        (ConformalInterior.mk x hx)

attribute [instance] EnlargedConformalRealization.instTop
  EnlargedConformalRealization.instCharted EnlargedConformalRealization.instManifold
  EnlargedConformalRealization.instT2 EnlargedConformalRealization.instSigma
  EnlargedConformalRealization.instConnected EnlargedConformalRealization.instFintype

namespace EnlargedConformalRealization

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}
  (R : EnlargedConformalRealization hA N)

/-- The compact image of `M`. -/
abbrev img : Set R.Y := range R.emb

/-- `M` is homeomorphic to its image. -/
def homeo : M ≃ₜ R.img := R.isEmbedding.toHomeomorph

@[simp] theorem homeo_apply_coe (x : M) : (R.homeo x : R.Y) = R.emb x := rfl

@[simp] theorem homeo_symm_emb (x : M) : R.homeo.symm ⟨R.emb x, mem_range_self x⟩ = x :=
  R.isEmbedding.toHomeomorph_symm_apply x

theorem emb_homeo_symm (y : R.img) : R.emb (R.homeo.symm y) = y := by
  have := congrArg Subtype.val (R.homeo.apply_symm_apply y)
  exact this

/-- Transport of a function on `M` to `Y` (zero off the image). -/
def ext (h : M → ℂ) : R.Y → ℂ := Function.extend R.emb h 0

@[simp] theorem ext_emb (h : M → ℂ) (x : M) : R.ext h (R.emb x) = h x :=
  R.isEmbedding.injective.extend_apply h 0 x

theorem ext_img (h : M → ℂ) (y : R.img) : R.ext h y = h (R.homeo.symm y) := by
  conv_lhs => rw [← R.emb_homeo_symm y]
  exact R.ext_emb h _

theorem continuousOn_ext {h : M → ℂ} (hh : Continuous h) : ContinuousOn (R.ext h) R.img := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : R.img.domRestrict (R.ext h) = h ∘ R.homeo.symm := funext fun y => R.ext_img h y
  rw [this]
  exact hh.comp R.homeo.symm.continuous

theorem holAt_ext_iff (h : M → ℂ) (x : M) (hx : x ∈ (𝓡∂ 2).interior M) :
    R.F.HolAt (R.ext h) (R.emb x) ↔
      MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => h y.val)
        (ConformalInterior.mk x hx) := by
  rw [R.holAt_iff x hx]
  simp only [ext_emb]

theorem exists_of_mem_interior {y : R.Y} (hy : y ∈ interior R.img) :
    ∃ x ∈ (𝓡∂ 2).interior M, R.emb x = y := by
  obtain ⟨x, rfl⟩ := interior_subset hy
  exact ⟨x, (R.mem_interior_iff x).2 hy, rfl⟩

theorem holAt_ext_of_isHolInside {h : M → ℂ} (hh : IsHolInside hA N h) :
    ∀ y ∈ interior R.img, R.F.HolAt (R.ext h) y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := R.exists_of_mem_interior hy
  exact (R.holAt_ext_iff h x hx).2 (hh x hx)

theorem isHolInside_of_holAt {f : R.Y → ℂ} (hf : ∀ y ∈ interior R.img, R.F.HolAt f y) :
    IsHolInside hA N (fun x => f (R.emb x)) := fun x hx =>
  (R.holAt_iff x hx f).1 (hf _ ((R.mem_interior_iff x).1 hx))

include R in
/-- **Uniqueness from boundary values.** Two functions continuous on `M`, holomorphic for `N`
inside and equal on the nonempty boundary are equal (maximum principle on `Y`). -/
theorem eq_of_boundary_eq (hbd : ((𝓡∂ 2).boundary M).Nonempty) {φ ψ : M → ℂ}
    (hφc : Continuous φ) (hψc : Continuous ψ) (hφ : IsHolInside hA N φ)
    (hψ : IsHolInside hA N ψ) (h : ∀ b ∈ (𝓡∂ 2).boundary M, φ b = ψ b) : φ = ψ := by
  set d : M → ℂ := fun x => φ x - ψ x
  have hz := eq_zero_of_eq_zero_off_interior R.setting R.isPreconnected_interior
    R.subset_closure_interior (H := R.ext d) (R.continuousOn_ext (hφc.sub hψc))
    (R.holAt_ext_of_isHolInside (hφ.sub hψ)) ?_ ?_
  · funext x
    have := hz (R.emb x) (mem_range_self x)
    rw [ext_emb] at this
    exact sub_eq_zero.mp this
  · rintro _ ⟨x, rfl⟩ hxi
    rw [ext_emb]
    have hb : x ∈ (𝓡∂ 2).boundary M := by
      rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with h' | h'
      · exact absurd ((R.mem_interior_iff x).1 h') hxi
      · exact h'
    exact sub_eq_zero.mpr (h x hb)
  · obtain ⟨b, hb⟩ := hbd
    refine ⟨R.emb b, mem_range_self b, fun hbi => ?_⟩
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := M)).ne_of_mem
      ((R.mem_interior_iff b).2 hbi) hb rfl

end EnlargedConformalRealization

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.eq_zero_of_eq_zero_off_interior
#print axioms PLaplaceGenus.HolChartFamily.mem_closure_diff_singleton
#print axioms PLaplaceGenus.HolChartFamily.HolAt.comp_of_chartDifferentiable
#print axioms PLaplaceGenus.EnlargedConformalRealization.eq_of_boundary_eq
