import ScalarRecoveryPlanar
import ScalarRecoveryFinalGood

/-!
# Simple `c₀`-points of `hY` over `ψ M`

`good_range_toY` : with `hY ∘ ψ = f`, `f` holomorphic on the conformal interior with simple
`f p`-points there (`hfib`), `f p ∉ f(∂M)` and `f` locally constant at no interior point, every
chart reading of `hY` in a holomorphic chart family on `Y'` has, at the points of `ψ M`, no
multiple `f p`-point and no identically vanishing derivative. (At a `c₀`-point `x` is interior and
the chain rule through the holomorphic embedding `embedY` transfers `hfib`; a locally vanishing
derivative would make `f` locally constant near an interior point close to `x`.)
-/

open Set Filter Function TopologicalSpace Topology Complex
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

open SurfacePushIn

theorem good_range_toY (hA : OrientedSurfaceCover c) {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
    {U' : Opens M} (hU' : range ψ ⊆ (U' : Set M)) {Q' : OpenConformalDensity c U'}
    (hQ' : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q'.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    {κ : Type*} (F : HolChartFamily (ConformalOpen hA Q') κ) {hY : ConformalOpen hA Q' → ℂ}
    (hhY : ∀ j, DifferentiableOn ℂ (F.ofFun hY j) (F.chart j).target)
    {f : M → ℂ} (hYf : ∀ x, hY (toY hA hU' x) = f x)
    (hloc : ∀ p ∈ (𝓡∂ 2).interior M, ¬ ∀ᶠ q in 𝓝 p, f q = f p) {p : M}
    (hfib : ∀ q (hq : q ∈ (𝓡∂ 2).interior M), f q = f p →
      ∀ φ ∈ atlas ℂ (ConformalInterior hA N), ConformalInterior.mk q hq ∈ φ.source →
        deriv ((fun y : ConformalInterior hA N => f y.val) ∘ φ.symm)
          (φ (ConformalInterior.mk q hq)) ≠ 0)
    (hbd : f p ∉ f '' (𝓡∂ 2).boundary M) :
    ∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ range (toY hA hU' (Q := Q')) →
      (F.ofFun hY i z = f p → deriv (F.ofFun hY i) z ≠ 0) ∧
        ¬ (deriv (F.ofFun hY i) =ᶠ[𝓝 z] 0) := by
  intro i z hz hzr
  obtain ⟨x, hx⟩ := hzr
  set e := F.chart i with hedef
  have hzt : z ∈ e.target := F.core_subset_target i hz
  have hxs : toY hA hU' x ∈ e.source := hx ▸ e.map_target hzt
  have hez : e (toY hA hU' x) = z := by rw [hx]; exact e.right_inv hzt
  have hhz : F.ofFun hY i z = f x := by
    show hY (e.symm z) = f x
    rw [← hx, hYf]
  constructor
  · intro hc hd
    rw [hhz] at hc
    have hxi : x ∈ (𝓡∂ 2).interior M := by
      by_contra hxb
      have : x ∈ (𝓡∂ 2).boundary M := by
        have h := (ModelWithCorners.interior_union_boundary_eq_univ (I := 𝓡∂ 2) (M := M)) ▸
          mem_univ x
        exact h.resolve_left hxb
      exact hbd ⟨x, this, hc⟩
    set x' : ConformalInterior hA N := ConformalInterior.mk x hxi
    set φ := chartAt ℂ x' with hφdef
    have hφ : φ ∈ atlas ℂ (ConformalInterior hA N) := chart_mem_atlas ℂ x'
    have hx's : x' ∈ φ.source := mem_chart_source ℂ x'
    have hne := hfib x hxi hc φ hφ hx's
    set g : ℂ → ℂ := fun w => e (embedY hA N hU' (Q := Q') (φ.symm w)) with hgdef
    have hemb := mdifferentiable_embedY hA hψ hinj hint hbij hor N hU' hQ'
    have hembx : embedY hA N hU' (Q := Q') x' = toY hA hU' x := rfl
    have hgd : DifferentiableAt ℂ g (φ x') := by
      have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ.symm (φ x') :=
        mdifferentiableAt_atlas_symm hφ (φ.map_source hx's)
      have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) e
          (embedY hA N hU' (Q := Q') (φ.symm (φ x'))) := by
        rw [φ.left_inv hx's, hembx]
        exact mdifferentiableAt_atlas (F.chart_mem_atlas i) hxs
      have h3 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (embedY hA N hU' (Q := Q')) (φ.symm (φ x')) :=
        hemb _
      exact mdifferentiableAt_iff_differentiableAt.1 (h2.comp (φ x') (h3.comp (φ x') h1))
    have hgx : g (φ x') = z := by
      simp only [hgdef, φ.left_inv hx's, hembx, hez]
    have hhd : DifferentiableAt ℂ (F.ofFun hY i) (g (φ x')) := by
      rw [hgx]
      exact (hhY i).differentiableAt (e.open_target.mem_nhds hzt)
    have heq : ((fun y : ConformalInterior hA N => f y.val) ∘ φ.symm) =ᶠ[𝓝 (φ x')]
        (F.ofFun hY i ∘ g) := by
      have hc1 : ContinuousAt (fun w => embedY hA N hU' (Q := Q') (φ.symm w)) (φ x') :=
        ((hemb _).continuousAt).comp (φ.continuousAt_symm (φ.map_source hx's))
      have hmem : e.source ∈ 𝓝 (embedY hA N hU' (Q := Q') (φ.symm (φ x'))) := by
        rw [φ.left_inv hx's, hembx]
        exact e.open_source.mem_nhds hxs
      filter_upwards [hc1.preimage_mem_nhds hmem] with w hw
      simp only [Function.comp_apply, hgdef, HolChartFamily.ofFun]
      rw [e.left_inv hw]
      exact (hYf _).symm
    apply hne
    rw [heq.deriv_eq, deriv_comp _ hhd hgd, hgx, hd, zero_mul]
  · intro hd
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and
      (e.open_target.mem_nhds hzt))
    have hconst : ∀ w ∈ Metric.ball z r, F.ofFun hY i w = F.ofFun hY i z := fun w hw =>
      IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball (convex_ball z r).isPreconnected
        ((hhY i).mono fun u hu => (hball u hu).2) (fun u hu => (hball u hu).1) hw
        (Metric.mem_ball_self hr)
    set W : Set (ConformalOpen hA Q') := e.source ∩ e ⁻¹' Metric.ball z r with hWdef
    have hWo : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
    have hxW : toY hA hU' x ∈ W := ⟨hxs, by rw [mem_preimage, hez]; exact Metric.mem_ball_self hr⟩
    have hWc : ∀ y ∈ W, hY y = f x := fun y hy => by
      have := hconst (e y) hy.2
      simp only [HolChartFamily.ofFun] at this
      rw [← hedef, e.left_inv hy.1] at this
      rw [this, ← hx, hYf]
    set V : Set M := toY hA hU' ⁻¹' W with hVdef
    have hVo : IsOpen V := hWo.preimage (continuous_toY hA hψ hU')
    have hxV : x ∈ V := hxW
    obtain ⟨x', hx'V, hx'i⟩ := mem_closure_iff.1
      ((EnlargedRealization.closure_interior_eq_univ (M := M)) ▸ mem_univ x) V hVo hxV
    apply hloc x' hx'i
    filter_upwards [hVo.mem_nhds hx'V] with q hq
    rw [← hYf, ← hYf, hWc _ hq, hWc _ hx'V]

end PLaplaceGenus

#print axioms PLaplaceGenus.good_range_toY
