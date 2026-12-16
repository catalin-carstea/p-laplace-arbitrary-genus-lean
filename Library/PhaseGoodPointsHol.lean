import PhaseCriticalCountable
import CharacterMapGOpenMapping
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Holomorphic functions on a Riemann surface: open mapping and countable critical values

Let `X` be a complex one-dimensional manifold (charted over `ℂ`) and `g : X → ℂ` holomorphic
(`MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g`).

* `differentiableOn_chart_symm` : `g ∘ φ.symm` is holomorphic on the target of every atlas chart.
* `isClopen_eventuallyConst` : the set of points where `g` is locally constant is clopen
  (identity theorem in a chart ball).
* `isOpenMap_of_mdifferentiable` : on a connected `X`, a nonconstant `g` is an open map.
* `holCriticalSet g` : points at which the derivative of `g` in some atlas chart vanishes;
  `deriv_chart_eq_zero_iff` : this does not depend on the atlas chart.
* `countable_image_holCriticalSet` : on a connected second countable `X`, for nonconstant `g`,
  the critical values `g '' holCriticalSet g` form a countable set.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) 1 X]
  {g : X → ℂ}

/-- A holomorphic function is holomorphic in every atlas chart. -/
theorem differentiableOn_chart_symm (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g)
    {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ atlas ℂ X) :
    DifferentiableOn ℂ (g ∘ φ.symm) φ.target :=
  mdifferentiableOn_iff_differentiableOn.1 (hg.comp_mdifferentiableOn (mdifferentiableOn_atlas_symm hφ))

/-- The chart transition `ψ ∘ φ.symm` is complex differentiable at `φ x`. -/
theorem differentiableAt_transition {φ ψ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ atlas ℂ X)
    (hψ : ψ ∈ atlas ℂ X) {x : X} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    DifferentiableAt ℂ (ψ ∘ φ.symm) (φ x) := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ.symm (φ x) :=
    mdifferentiableAt_atlas_symm hφ (φ.map_source hxφ)
  have h2 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ (φ.symm (φ x)) := by
    rw [φ.left_inv hxφ]; exact mdifferentiableAt_atlas hψ hxψ
  exact mdifferentiableAt_iff_differentiableAt.1 (h2.comp (φ x) h1)

/-- **Chain rule in charts.** The chart derivative of `g` at `x` read in `φ` is the one read in
`ψ` times the (nonzero) derivative of the transition. -/
theorem deriv_chart_eq_mul (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g)
    {φ ψ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ atlas ℂ X) (hψ : ψ ∈ atlas ℂ X) {x : X}
    (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    deriv (g ∘ φ.symm) (φ x) = deriv (g ∘ ψ.symm) (ψ x) * deriv (ψ ∘ φ.symm) (φ x) ∧
      deriv (ψ ∘ φ.symm) (φ x) ≠ 0 := by
  have hT := differentiableAt_transition hφ hψ hxφ hxψ
  have hS := differentiableAt_transition hψ hφ hxψ hxφ
  have hTx : (ψ ∘ φ.symm) (φ x) = ψ x := by simp [φ.left_inv hxφ]
  -- a neighborhood of `φ x` on which the transition is a genuine coordinate change
  have hnhds : φ.target ∩ φ.symm ⁻¹' ψ.source ∈ 𝓝 (φ x) :=
    (φ.isOpen_inter_preimage_symm ψ.open_source).mem_nhds
      ⟨φ.map_source hxφ, by simpa [φ.left_inv hxφ] using hxψ⟩
  have hid : (φ ∘ ψ.symm) ∘ (ψ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
    filter_upwards [hnhds] with z hz
    simp [ψ.left_inv hz.2, φ.right_inv hz.1]
  have hS' : DifferentiableAt ℂ (φ ∘ ψ.symm) ((ψ ∘ φ.symm) (φ x)) := by rw [hTx]; exact hS
  have hprod : deriv (φ ∘ ψ.symm) ((ψ ∘ φ.symm) (φ x)) * deriv (ψ ∘ φ.symm) (φ x) = 1 := by
    have h := (hS'.hasDerivAt.comp (φ x) hT.hasDerivAt).deriv
    rw [hid.deriv_eq, deriv_id] at h
    rw [← h]
  refine ⟨?_, fun h0 => by rw [h0, mul_zero] at hprod; exact zero_ne_one hprod⟩
  have hgψ : DifferentiableAt ℂ (g ∘ ψ.symm) ((ψ ∘ φ.symm) (φ x)) := by
    rw [hTx]
    exact (differentiableOn_chart_symm hg hψ).differentiableAt
      (ψ.open_target.mem_nhds (ψ.map_source hxψ))
  have heq : g ∘ φ.symm =ᶠ[𝓝 (φ x)] (g ∘ ψ.symm) ∘ (ψ ∘ φ.symm) := by
    filter_upwards [hnhds] with z hz
    simp [ψ.left_inv hz.2]
  rw [heq.deriv_eq, (hgψ.hasDerivAt.comp (φ x) hT.hasDerivAt).deriv, hTx]

/-- The vanishing of the chart derivative does not depend on the atlas chart. -/
theorem deriv_chart_eq_zero_iff (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g)
    {φ ψ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ atlas ℂ X) (hψ : ψ ∈ atlas ℂ X) {x : X}
    (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    deriv (g ∘ φ.symm) (φ x) = 0 ↔ deriv (g ∘ ψ.symm) (ψ x) = 0 := by
  obtain ⟨h, hne⟩ := deriv_chart_eq_mul hg hφ hψ hxφ hxψ
  rw [h, mul_eq_zero]
  exact ⟨fun h' => h'.resolve_right hne, fun h' => Or.inl h'⟩

/-- The critical points of `g`: the derivative of `g` in some atlas chart vanishes. -/
def holCriticalSet (g : X → ℂ) : Set X :=
  {x | ∃ φ ∈ atlas ℂ X, x ∈ φ.source ∧ deriv (g ∘ φ.symm) (φ x) = 0}

/-- At a critical point the derivative vanishes in **every** atlas chart. -/
theorem holCriticalSet_iff (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g) {x : X} :
    x ∈ holCriticalSet g ↔
      ∀ φ ∈ atlas ℂ X, x ∈ φ.source → deriv (g ∘ φ.symm) (φ x) = 0 := by
  constructor
  · rintro ⟨ψ, hψ, hxψ, h0⟩ φ hφ hxφ
    exact (deriv_chart_eq_zero_iff hg hφ hψ hxφ hxψ).2 h0
  · intro h
    exact ⟨chartAt ℂ x, chart_mem_atlas ℂ x, mem_chart_source ℂ x,
      h _ (chart_mem_atlas ℂ x) (mem_chart_source ℂ x)⟩

/-- Off the critical set, the derivative is nonzero in every atlas chart. -/
theorem deriv_chart_ne_zero_of_not_mem {x : X}
    (hx : x ∉ holCriticalSet g) {φ : OpenPartialHomeomorph X ℂ} (hφ : φ ∈ atlas ℂ X)
    (hxφ : x ∈ φ.source) : deriv (g ∘ φ.symm) (φ x) ≠ 0 :=
  fun h0 => hx ⟨φ, hφ, hxφ, h0⟩

/-- The set of points near which `g` is constant. -/
def eventuallyConstSet (g : X → ℂ) : Set X := {x | ∀ᶠ y in 𝓝 x, g y = g x}

/-- **Identity theorem on the surface.** The set where `g` is locally constant is clopen. -/
theorem isClopen_eventuallyConstSet (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g) :
    IsClopen (eventuallyConstSet g) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_compl_iff]
    apply isClosed_of_closure_subset
    intro x hx
    set φ := chartAt ℂ x
    have hφ : φ ∈ atlas ℂ X := chart_mem_atlas ℂ x
    have hxφ : x ∈ φ.source := mem_chart_source ℂ x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hxφ)
    have hF : AnalyticOnNhd ℂ (g ∘ φ.symm) (Metric.ball (φ x) r) :=
      ((differentiableOn_chart_symm hg hφ).mono hball).analyticOnNhd Metric.isOpen_ball
    have hU : φ.source ∩ φ ⁻¹' Metric.ball (φ x) r ∈ 𝓝 x :=
      (φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source Metric.isOpen_ball).mem_nhds
        ⟨hxφ, show φ x ∈ Metric.ball (φ x) r from Metric.mem_ball_self hr⟩
    obtain ⟨y, ⟨hyφ, hyB⟩, hyL⟩ := mem_closure_iff_nhds.1 hx _ hU
    -- `g ∘ φ.symm` is constant near `φ y`
    have hev : g ∘ φ.symm =ᶠ[𝓝 (φ y)] fun _ => g y := by
      have hcont : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by
        have := φ.continuousAt_symm (φ.map_source hyφ)
        rwa [ContinuousAt, φ.left_inv hyφ] at this
      exact hcont.eventually hyL
    have hEq := hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (φ x) r).isPreconnected hyB hev
    have hEqx := hEq (Metric.mem_ball_self hr)
    simp only [Function.comp_apply, φ.left_inv hxφ] at hEqx
    show ∀ᶠ z in 𝓝 x, g z = g x
    filter_upwards [hU] with z hz
    have := hEq hz.2
    simp only [Function.comp_apply, φ.left_inv hz.1] at this
    rw [this, hEqx]
  · rw [eventuallyConstSet, isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [hx.eventually_nhds] with y hy
    filter_upwards [hy] with z hz
    rw [hz, hy.self_of_nhds]

/-- On a connected surface a nonconstant holomorphic function is locally constant nowhere. -/
theorem not_eventually_const [ConnectedSpace X] (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g)
    (hne : ∃ x y, g x ≠ g y) (x : X) : ¬ ∀ᶠ y in 𝓝 x, g y = g x := by
  intro hx
  rcases isClopen_iff.1 (isClopen_eventuallyConstSet hg) with h | h
  · rw [← mem_empty_iff_false x, ← h]; exact hx
  · obtain ⟨a, b, hab⟩ := hne
    have hlc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).2 fun z => by
      have hz : z ∈ eventuallyConstSet g := h ▸ mem_univ z
      exact hz
    exact hab (hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ a) (mem_univ b))

/-- In an atlas chart, `g ∘ φ.symm` is locally constant at no point of the target if `g` is
locally constant at no point. -/
theorem chart_not_eventually_const (hloc : ∀ x, ¬ ∀ᶠ y in 𝓝 x, g y = g x)
    (φ : OpenPartialHomeomorph X ℂ) :
    ∀ z ∈ φ.target, ¬ ∀ᶠ w in 𝓝 z, (g ∘ φ.symm) w = (g ∘ φ.symm) z := by
  intro z hz hev
  apply hloc (φ.symm z)
  have hcont : Tendsto φ (𝓝 (φ.symm z)) (𝓝 z) := by
    have := φ.continuousAt (φ.map_target hz)
    rwa [ContinuousAt, φ.right_inv hz] at this
  filter_upwards [hcont.eventually hev, φ.open_source.mem_nhds (φ.map_target hz)] with y hy hys
  simpa [φ.left_inv hys] using hy

/-- **Open mapping theorem on a Riemann surface**, for a holomorphic function locally constant
at no point. -/
theorem isOpenMap_of_not_eventually_const (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g)
    (hloc : ∀ x, ¬ ∀ᶠ y in 𝓝 x, g y = g x) : IsOpenMap g := by
  refine IsOpenMap.of_nhds_le fun x => ?_
  set φ := chartAt ℂ x
  have hφ : φ ∈ atlas ℂ X := chart_mem_atlas ℂ x
  have hxφ : x ∈ φ.source := mem_chart_source ℂ x
  have hA : AnalyticAt ℂ (g ∘ φ.symm) (φ x) :=
    (differentiableOn_chart_symm hg hφ).analyticAt (φ.open_target.mem_nhds (φ.map_source hxφ))
  rcases charMapG_eventually_constant_or_nhds_le_map_nhds hA with h | h
  · exact absurd h (chart_not_eventually_const hloc φ (φ x) (φ.map_source hxφ))
  · have h1 : (g ∘ φ.symm) (φ x) = g x := by simp [φ.left_inv hxφ]
    rw [h1, ← Filter.map_map, φ.symm_map_nhds_eq hxφ] at h
    exact h

/-- **Countable critical set.** On a second countable Riemann surface, the critical set of a
holomorphic function locally constant at no point is countable. -/
theorem countable_holCriticalSet_of_not_eventually_const [SecondCountableTopology X]
    (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g) (hloc : ∀ x, ¬ ∀ᶠ y in 𝓝 x, g y = g x) :
    (holCriticalSet g).Countable := by
  -- countable chart cover
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable (fun x : X => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source)
  have hloc : ∀ x : X, (holCriticalSet g ∩ (chartAt ℂ x).source).Countable := by
    intro x
    set φ := chartAt ℂ x
    have hφ : φ ∈ atlas ℂ X := chart_mem_atlas ℂ x
    have hcnt := countable_deriv_zero_of_not_eventually φ.open_target
      (differentiableOn_chart_symm hg hφ)
      (not_eventually_deriv_zero_of_not_locallyConst φ.open_target
        (differentiableOn_chart_symm hg hφ) (chart_not_eventually_const hloc φ))
    refine (hcnt.image φ.symm).mono ?_
    rintro y ⟨hy, hyφ⟩
    exact ⟨φ y, ⟨φ.map_source hyφ, (holCriticalSet_iff hg).1 hy φ hφ hyφ⟩, φ.left_inv hyφ⟩
  have hsub : holCriticalSet g ⊆ ⋃ x ∈ T, holCriticalSet g ∩ (chartAt ℂ x).source := by
    intro y hy
    have : y ∈ ⋃ x ∈ T, (chartAt ℂ x).source := by
      rw [hT]; exact mem_iUnion.2 ⟨y, mem_chart_source ℂ y⟩
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 this
    exact mem_iUnion₂.2 ⟨x, hx, hy, hyx⟩
  exact (hTc.biUnion fun x _ => hloc x).mono hsub

/-- **Open mapping theorem on a connected Riemann surface.** -/
theorem isOpenMap_of_mdifferentiable [ConnectedSpace X]
    (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g) (hne : ∃ x y, g x ≠ g y) : IsOpenMap g :=
  isOpenMap_of_not_eventually_const hg (not_eventually_const hg hne)

/-- **Countable critical values.** On a connected second countable Riemann surface, the critical
values of a nonconstant holomorphic function form a countable set. -/
theorem countable_holCriticalSet [ConnectedSpace X] [SecondCountableTopology X]
    (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g) (hne : ∃ x y, g x ≠ g y) :
    (holCriticalSet g).Countable :=
  countable_holCriticalSet_of_not_eventually_const hg (not_eventually_const hg hne)

theorem countable_image_holCriticalSet [ConnectedSpace X] [SecondCountableTopology X]
    (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g) (hne : ∃ x y, g x ≠ g y) :
    (g '' holCriticalSet g).Countable :=
  (countable_holCriticalSet hg hne).image g

end PLaplaceGenus

#print axioms PLaplaceGenus.deriv_chart_eq_zero_iff
#print axioms PLaplaceGenus.holCriticalSet_iff
#print axioms PLaplaceGenus.isClopen_eventuallyConstSet
#print axioms PLaplaceGenus.isOpenMap_of_not_eventually_const
#print axioms PLaplaceGenus.countable_holCriticalSet_of_not_eventually_const
#print axioms PLaplaceGenus.isOpenMap_of_mdifferentiable
#print axioms PLaplaceGenus.countable_holCriticalSet
#print axioms PLaplaceGenus.countable_image_holCriticalSet
