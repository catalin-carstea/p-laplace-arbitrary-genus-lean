import CharacterMapG
import ConformalRecoveryAssemblyOpenMapping
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Holomorphy of the boundary-fixing map `G` and the inverse `J` (assembly copy)

Verbatim copy of `CharacterMapGHol`, renamed (`charMapG_*` to `asmG_*`, `HolOnInterior` to
`AsmHolOnInterior`, helper lemmas prefixed `asm_`), importing `ConformalRecoveryAssemblyOpenMapping`
instead of `CharacterMapGOpenMapping`, so that it can be imported together with the surface modules
(`PortMathlibAbsMax` clashes with `Proof.GreenTraceSupplement.Mathlib.Analysis.Convex.Uniform`).
Once `PortMathlibAbsMax` is redirected, this file and its two port dependencies can be deleted in
favour of `CharacterMapGHol`.

Lemma "From traces to the boundary-fixing map", third and fourth paragraphs, abstract form.
`F₁ : HolChartFamily Y₁ ι₁`, `F₂ : HolChartFamily Y₂ ι₂`, `M₁ ⊆ Y₁`, `M₂ ⊆ Y₂`,
`τ : F₁.germAlgebra M₁ →ₐ[ℂ] (M₂ → ℂ)` with `τ u y = u (G y)`, and `g : Y₂ → Y₁` any extension
of `G` (values off `M₂` are irrelevant).

* `AsmHolOnInterior F M φ` : `φ : M → ℂ` is the restriction of a function holomorphic at every
  point of `interior M` (hypothesis (H2) for the transferred functions).
* `asm_exists_localInverse_coordinate` : a local coordinate `ℓ` at `p` (holomorphic, nonzero chart
  derivative) has a differentiable `L` with `chart = L ∘ ℓ` near `p` (inverse function theorem).
* `asmG_differentiableAt` : **`G` is holomorphic at interior points of `M₂`**, read in any
  charts: `chart_j ∘ g ∘ chart_k⁻¹` is complex differentiable at `chart_k y`.
* `asmG_mem_interior` : **`G` maps `interior M₂` into `interior M₁`** (open mapping
  theorem), under (H3): if a transferred `τ u` is locally constant at an interior point then `u`
  is constant on `M₁`; and that no point of `M₁` is isolated in `M₁`. No hypothesis on the shape
  of `M₁` near its boundary is needed: the "one-sided region" is supplied by the injectivity of
  the local coordinate.
* `asmG_comp_eq_self` : **`G ∘ J = id`** from uniqueness of transfers on `M₁` (continuous,
  holomorphic inside, equal on `B₁` ⇒ equal), given that `J` is continuous, maps interior to
  interior holomorphically and `G ∘ J` fixes `B₁`.
* `asmG_inverse` : both `G ∘ J = id` and `J ∘ G = id` from the hypotheses (H1)–(H3) for the
  transfers in both directions.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

section General

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}

/-- `φ : M → ℂ` is the restriction to `M` of a function holomorphic at every interior point of
`M`. -/
def AsmHolOnInterior (F : HolChartFamily Y ι) (M : Set Y) (φ : M → ℂ) : Prop :=
  ∃ f : Y → ℂ, (∀ x : M, φ x = f x) ∧ ∀ y ∈ interior M, F.HolAt f y

variable {F : HolChartFamily Y ι}

/-- **Local inverse of a local coordinate.** -/
theorem asm_exists_localInverse_coordinate {ℓ : Y → ℂ} {V : Set Y} (hV : IsOpen V)
    (hℓ : ∀ y ∈ V, F.HolAt ℓ y) {p : Y} (hpV : p ∈ V) {j : ι} (hj : p ∈ (F.chart j).source)
    (hd : deriv (ℓ ∘ (F.chart j).symm) (F.chart j p) ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableAt ℂ L (ℓ p) ∧ ∀ᶠ x in 𝓝 p, F.chart j x = L (ℓ x) := by
  set z0 := F.chart j p with hz0def
  have hN : IsOpen ((F.chart j).target ∩ (F.chart j).symm ⁻¹' V) :=
    (F.chart j).continuousOn_symm.isOpen_inter_preimage (F.chart j).open_target hV
  have hz0 : z0 ∈ (F.chart j).target ∩ (F.chart j).symm ⁻¹' V :=
    ⟨(F.chart j).map_source hj, by rw [mem_preimage, (F.chart j).left_inv hj]; exact hpV⟩
  have han : AnalyticAt ℂ (ℓ ∘ (F.chart j).symm) z0 :=
    (differentiableOn_comp_symm hℓ j).analyticAt (hN.mem_nhds hz0)
  have hs := han.hasStrictDerivAt
  refine ⟨hs.localInverse _ _ _ hd, ?_, ?_⟩
  · have e : (ℓ ∘ (F.chart j).symm) z0 = ℓ p := by
      simp [z0, (F.chart j).left_inv hj]
    have h := (hs.to_localInverse hd).hasDerivAt.differentiableAt
    rw [e] at h
    exact h
  · filter_upwards [((F.chart j).continuousAt hj).eventually (hs.eventually_left_inverse hd),
      (F.chart j).open_source.mem_nhds hj] with x hx hxs
    have e : (ℓ ∘ (F.chart j).symm) (F.chart j x) = ℓ x := by
      simp [(F.chart j).left_inv hxs]
    rw [e] at hx
    exact hx.symm

/-- The chart inverse tends to the point. -/
theorem asm_tendsto_chart_symm {j : ι} {y : Y} (hj : y ∈ (F.chart j).source) :
    Tendsto (F.chart j).symm (𝓝 (F.chart j y)) (𝓝 y) := by
  have h := (F.chart j).continuousAt_symm ((F.chart j).map_source hj)
  rwa [ContinuousAt, (F.chart j).left_inv hj] at h

end General

/-- An extension of a continuous map on `M₂` is continuous at interior points of `M₂`. -/
theorem asm_continuousAt_of_restrict_eq {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {M₁ : Set Y₁} {M₂ : Set Y₂} {G : M₂ → M₁} (hGc : Continuous G) {g : Y₂ → Y₁}
    (hg : ∀ x : M₂, g x = G x) {y : Y₂} (hy : y ∈ interior M₂) : ContinuousAt g y := by
  have hyM : y ∈ M₂ := interior_subset hy
  have h : ContinuousWithinAt g M₂ y := by
    rw [continuousWithinAt_iff_continuousAt_domRestrict g hyM]
    exact ((continuous_subtype_val.comp hGc).congr fun x => (hg x).symm).continuousAt
  exact h.continuousAt (mem_interior_iff_mem_nhds.1 hy)

/-- The transferred function of `u` is `u ∘ g` on `M₂`. -/
theorem asmG_apply {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] {ι₁ : Type*}
    {F₁ : HolChartFamily Y₁ ι₁} {M₁ : Set Y₁} {M₂ : Set Y₂} {τ : F₁.germAlgebra M₁ →ₐ[ℂ] (M₂ → ℂ)} {G : M₂ → M₁}
    (hG : ∀ (y : M₂) (u : F₁.germAlgebra M₁), τ u y = (u : M₁ → ℂ) (G y)) {g : Y₂ → Y₁}
    (hg : ∀ x : M₂, g x = G x) (u : F₁.germAlgebra M₁) {f : Y₂ → ℂ}
    (hf : ∀ x : M₂, τ u x = f x) {ℓ : Y₁ → ℂ} (hu : ∀ x : M₁, (u : M₁ → ℂ) x = ℓ x) {x : Y₂}
    (hx : x ∈ M₂) : f x = ℓ (g x) := by
  rw [← hf ⟨x, hx⟩, hG, hu, hg ⟨x, hx⟩]

section TwoSurfaces

variable {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ, ℂ) ∞ Y₁]
  [T2Space Y₁] [SigmaCompactSpace Y₁] [ConnectedSpace Y₁] {ι₁ : Type*} [Fintype ι₁]
  {F₁ : HolChartFamily Y₁ ι₁} {K₁ Ω₁ M₁ : Set Y₁}
  {Y₂ : Type*} [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] {ι₂ : Type*}
  {F₂ : HolChartFamily Y₂ ι₂} {M₂ : Set Y₂}

/-- **`G` is holomorphic at interior points of `M₂`.** In any chart `j` of `F₁` at `g y` and
`k` of `F₂` at `y`, the reading `chart_j ∘ g ∘ chart_k⁻¹` is complex differentiable at
`chart_k y`. -/
theorem asmG_differentiableAt (S₁ : GermSetting F₁ K₁ Ω₁ M₁)
    {τ : F₁.germAlgebra M₁ →ₐ[ℂ] (M₂ → ℂ)} {G : M₂ → M₁}
    (hG : ∀ (y : M₂) (u : F₁.germAlgebra M₁), τ u y = (u : M₁ → ℂ) (G y)) (hGc : Continuous G)
    (hτhol : ∀ u, F₂.AsmHolOnInterior M₂ (τ u)) {g : Y₂ → Y₁} (hg : ∀ x : M₂, g x = G x)
    {y : Y₂} (hy : y ∈ interior M₂) {j : ι₁} {k : ι₂} (hj : g y ∈ (F₁.chart j).source)
    (hk : y ∈ (F₂.chart k).source) :
    DifferentiableAt ℂ (F₁.chart j ∘ g ∘ (F₂.chart k).symm) (F₂.chart k y) := by
  have hyM : y ∈ M₂ := interior_subset hy
  have hpM : g y ∈ M₁ := by rw [hg ⟨y, hyM⟩]; exact (G _).2
  obtain ⟨ℓ, V, hV, hMV, -, hℓ, -, hℓd⟩ := exists_holomorphic_localCoordinate S₁.hK S₁.hKc
    S₁.hF S₁.hΩ S₁.hΩK S₁.hΩc S₁.hMΩ S₁.hM hpM
  obtain ⟨L, hLd, hL⟩ := asm_exists_localInverse_coordinate hV hℓ (hMV hpM) hj (hℓd j hj)
  set u := germ ℓ hV hMV hℓ
  obtain ⟨f, hf, hfhol⟩ := hτhol u
  have hfx : ∀ x ∈ M₂, f x = ℓ (g x) := fun x hx =>
    asmG_apply hG hg u hf (fun _ => rfl) hx
  have hgc := asm_continuousAt_of_restrict_eq hGc hg hy
  have hP : ∀ᶠ x in 𝓝 y, F₁.chart j (g x) = L (f x) := by
    filter_upwards [hgc.eventually hL, isOpen_interior.mem_nhds hy] with x hx hxi
    rw [hx, hfx x (interior_subset hxi)]
  have hcomp : DifferentiableAt ℂ (L ∘ (f ∘ (F₂.chart k).symm)) (F₂.chart k y) := by
    refine DifferentiableAt.comp _ ?_ (hfhol y hy k hk)
    have e : (f ∘ (F₂.chart k).symm) (F₂.chart k y) = ℓ (g y) := by
      simp [(F₂.chart k).left_inv hk, hfx y hyM]
    rw [e]
    exact hLd
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(asm_tendsto_chart_symm hk).eventually hP] with z hz
  exact hz

/-- **`G` maps interior points to interior points** (open mapping theorem). (H3) `hτnc`: if
some representative of `τ u` is locally constant at an interior point of `M₂`, then `u` is
constant on `M₁`; `hacc`: no point of `M₁` is isolated in `M₁`. -/
theorem asmG_mem_interior (S₁ : GermSetting F₁ K₁ Ω₁ M₁)
    {τ : F₁.germAlgebra M₁ →ₐ[ℂ] (M₂ → ℂ)} {G : M₂ → M₁}
    (hG : ∀ (y : M₂) (u : F₁.germAlgebra M₁), τ u y = (u : M₁ → ℂ) (G y)) (hGc : Continuous G)
    (hτhol : ∀ u, F₂.AsmHolOnInterior M₂ (τ u))
    (hτnc : ∀ (u : F₁.germAlgebra M₁) (f : Y₂ → ℂ), (∀ x : M₂, τ u x = f x) →
      ∀ y ∈ interior M₂, (∀ᶠ x in 𝓝 y, f x = f y) → ∀ x x' : M₁, (u : M₁ → ℂ) x = (u : M₁ → ℂ) x')
    (hacc : ∀ p ∈ M₁, p ∈ closure (M₁ \ {p})) {g : Y₂ → Y₁} (hg : ∀ x : M₂, g x = G x)
    {y : Y₂} (hy : y ∈ interior M₂) {k : ι₂} (hk : y ∈ (F₂.chart k).source) :
    g y ∈ interior M₁ := by
  by_contra hpi
  have hyM : y ∈ M₂ := interior_subset hy
  set p := g y with hpdef
  have hpM : p ∈ M₁ := by rw [hpdef, hg ⟨y, hyM⟩]; exact (G _).2
  obtain ⟨ℓ, V, hV, hMV, -, hℓ, -, hℓd⟩ := exists_holomorphic_localCoordinate S₁.hK S₁.hKc
    S₁.hF S₁.hΩ S₁.hΩK S₁.hΩc S₁.hMΩ S₁.hM hpM
  obtain ⟨j, hj⟩ := S₁.exists_source hpM
  obtain ⟨L, -, hL⟩ := asm_exists_localInverse_coordinate hV hℓ (hMV hpM) hj (hℓd j hj)
  set E : Set Y₁ := {x | x ∈ V ∧ x ∈ (F₁.chart j).source ∧ F₁.chart j x = L (ℓ x)}
  have hE : E ∈ 𝓝 p := by
    filter_upwards [hL, hV.mem_nhds (hMV hpM), (F₁.chart j).open_source.mem_nhds hj] with
      x hx hxV hxs
    exact ⟨hxV, hxs, hx⟩
  set W := interior E
  have hWo : IsOpen W := isOpen_interior
  have hpW : p ∈ W := mem_interior_iff_mem_nhds.2 hE
  have hinj : ∀ x ∈ W, ∀ x' ∈ W, ℓ x = ℓ x' → x = x' := by
    intro x hx x' hx' he
    have h1 := interior_subset hx
    have h2 := interior_subset hx'
    refine (F₁.chart j).injOn h1.2.1 h2.2.1 ?_
    rw [h1.2.2, h2.2.2, he]
  have hℓc : ContinuousOn ℓ W := fun x hx =>
    ((hℓ x (interior_subset hx).1).continuousAt (interior_subset hx).2.1).continuousWithinAt
  set u := germ ℓ hV hMV hℓ
  obtain ⟨f, hf, hfhol⟩ := hτhol u
  have hfx : ∀ x ∈ M₂, f x = ℓ (g x) := fun x hx =>
    asmG_apply hG hg u hf (fun _ => rfl) hx
  have hgc := asm_continuousAt_of_restrict_eq hGc hg hy
  set z := F₂.chart k y
  have hN : IsOpen ((F₂.chart k).target ∩ (F₂.chart k).symm ⁻¹' interior M₂) :=
    (F₂.chart k).continuousOn_symm.isOpen_inter_preimage (F₂.chart k).open_target
      isOpen_interior
  have hz : z ∈ (F₂.chart k).target ∩ (F₂.chart k).symm ⁻¹' interior M₂ :=
    ⟨(F₂.chart k).map_source hk, by rw [mem_preimage, (F₂.chart k).left_inv hk]; exact hy⟩
  have han : AnalyticAt ℂ (f ∘ (F₂.chart k).symm) z :=
    (differentiableOn_comp_symm hfhol k).analyticAt (hN.mem_nhds hz)
  have hψz : (f ∘ (F₂.chart k).symm) z = ℓ p := by
    simp [z, (F₂.chart k).left_inv hk, hfx y hyM, p]
  rcases asmG_eventually_constant_or_nhds_le_map_nhds han with hc | ho
  · -- locally constant: `ℓ` would be constant on `M₁`, contradicting injectivity near `p`
    have hcy : ∀ᶠ x in 𝓝 y, f x = f y := by
      filter_upwards [((F₂.chart k).continuousAt hk).eventually hc,
        (F₂.chart k).open_source.mem_nhds hk] with x hx hxs
      simpa [z, (F₂.chart k).left_inv hxs, (F₂.chart k).left_inv hk] using hx
    have hconst := hτnc u f hf y hy hcy
    obtain ⟨q, hqW, hqM, hqp⟩ := mem_closure_iff_nhds.1 (hacc p hpM) W (hWo.mem_nhds hpW)
    have hq : ℓ q = ℓ p := hconst ⟨q, hqM⟩ ⟨p, hpM⟩
    exact hqp (hinj q hqW p hpW hq)
  · -- open: `ℓ '' (M₁ ∩ W)` is a neighbourhood of `ℓ p`, so `p` is interior to `M₁`
    have hev : ∀ᶠ x in 𝓝 y, f x ∈ ℓ '' (M₁ ∩ W) := by
      filter_upwards [hgc.eventually (hWo.mem_nhds hpW), isOpen_interior.mem_nhds hy] with
        x hxW hxi
      have hxM : x ∈ M₂ := interior_subset hxi
      refine ⟨g x, ⟨?_, hxW⟩, (hfx x hxM).symm⟩
      rw [hg ⟨x, hxM⟩]
      exact (G _).2
    have hS : ℓ '' (M₁ ∩ W) ∈ 𝓝 (ℓ p) := by
      rw [← hψz]
      exact ho ((asm_tendsto_chart_symm hk).eventually hev)
    set O := W ∩ ℓ ⁻¹' interior (ℓ '' (M₁ ∩ W))
    have hOo : IsOpen O := hℓc.isOpen_inter_preimage hWo isOpen_interior
    have hpO : p ∈ O := ⟨hpW, mem_interior_iff_mem_nhds.2 hS⟩
    have hOM : O ⊆ M₁ := by
      rintro x ⟨hxW, hxS⟩
      obtain ⟨x', ⟨hx'M, hx'W⟩, he⟩ := interior_subset hxS
      rw [← hinj x' hx'W x hxW he]
      exact hx'M
    exact hpi (mem_interior.2 ⟨O, hOM, hOo, hpO⟩)

end TwoSurfaces

section Inverse

variable {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ, ℂ) ∞ Y₁]
  [T2Space Y₁] [SigmaCompactSpace Y₁] [ConnectedSpace Y₁] {ι₁ : Type*} [Fintype ι₁]
  {F₁ : HolChartFamily Y₁ ι₁} {K₁ Ω₁ M₁ : Set Y₁}
  {Y₂ : Type*} [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] {ι₂ : Type*}
  {F₂ : HolChartFamily Y₂ ι₂} {K₂ Ω₂ M₂ : Set Y₂}

/-- **`G ∘ J = id`.** `J : M₁ → M₂` with extension `j`, continuous, holomorphic from
`interior M₁` into `interior M₂`, and `G ∘ J` fixing `B₁`. Uniqueness of transfers on `M₁`
(`huniq`) gives `u ∘ G ∘ J = u` for every `u`; separation gives `G ∘ J = id`. -/
theorem asmG_comp_eq_self (S₁ : GermSetting F₁ K₁ Ω₁ M₁) (S₂ : GermSetting F₂ K₂ Ω₂ M₂)
    {τ : F₁.germAlgebra M₁ →ₐ[ℂ] (M₂ → ℂ)} {G : M₂ → M₁}
    (hG : ∀ (y : M₂) (u : F₁.germAlgebra M₁), τ u y = (u : M₁ → ℂ) (G y)) (hGc : Continuous G)
    (hτhol : ∀ u, F₂.AsmHolOnInterior M₂ (τ u)) {J : M₁ → M₂} (hJc : Continuous J)
    {j : Y₁ → Y₂} (hj : ∀ x : M₁, j x = J x) (hJint : ∀ x ∈ interior M₁, j x ∈ interior M₂)
    (hJhol : ∀ x ∈ interior M₁, ∀ i k, x ∈ (F₁.chart i).source → j x ∈ (F₂.chart k).source →
      DifferentiableAt ℂ (F₂.chart k ∘ j ∘ (F₁.chart i).symm) (F₁.chart i x))
    {B₁ : Set M₁} (hGJ : ∀ b ∈ B₁, G (J b) = b)
    (huniq : ∀ φ ψ : M₁ → ℂ, Continuous φ → Continuous ψ → F₁.AsmHolOnInterior M₁ φ →
      F₁.AsmHolOnInterior M₁ ψ → (∀ b ∈ B₁, φ b = ψ b) → φ = ψ) :
    ∀ x : M₁, G (J x) = x := by
  have hcov₁ : ∀ y ∈ M₁, ∃ i, y ∈ (F₁.chart i).source := fun y hy => S₁.exists_source hy
  intro x
  refine S₁.eq_of_forall_germ fun u => ?_
  refine congrFun (huniq (fun x => (u : M₁ → ℂ) (G (J x))) u
    ((continuous_germAlgebra_apply hcov₁ u).comp (hGc.comp hJc))
    (continuous_germAlgebra_apply hcov₁ u) ?_ ?_ ?_) x
  · obtain ⟨f₂, hf₂, hf₂hol⟩ := hτhol u
    refine ⟨f₂ ∘ j, fun x => ?_, fun x hx => ?_⟩
    · simp only [Function.comp_apply, hj x, ← hf₂, hG]
    · intro i hi
      have hjxM : j x ∈ M₂ := by rw [hj ⟨x, interior_subset hx⟩]; exact (J _).2
      obtain ⟨k, hk⟩ := S₂.exists_source hjxM
      have hg := hf₂hol (j x) (hJint x hx) k hk
      have e : (F₂.chart k ∘ j ∘ (F₁.chart i).symm) (F₁.chart i x) = F₂.chart k (j x) := by
        simp [(F₁.chart i).left_inv hi]
      rw [← e] at hg
      refine (hg.comp _ (hJhol x hx i k hi hk)).congr_of_eventuallyEq ?_
      have hjc := asm_continuousAt_of_restrict_eq hJc hj hx
      filter_upwards [(asm_tendsto_chart_symm hi).eventually
        (hjc.eventually ((F₂.chart k).open_source.mem_nhds hk))] with z hz
      simp [(F₂.chart k).left_inv hz]
  · obtain ⟨f, V, hV, hMV, hf, hu⟩ := u.2
    exact ⟨f, hu, fun y hy => hf y (hMV (interior_subset hy))⟩
  · intro b hb
    simp only [hGJ b hb]

end Inverse

section BothWays

variable {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ, ℂ) ∞ Y₁]
  [T2Space Y₁] [SigmaCompactSpace Y₁] [ConnectedSpace Y₁] {ι₁ : Type*} [Fintype ι₁]
  {F₁ : HolChartFamily Y₁ ι₁} {K₁ Ω₁ M₁ : Set Y₁}
  {Y₂ : Type*} [TopologicalSpace Y₂] [ChartedSpace ℂ Y₂] [IsManifold 𝓘(ℂ, ℂ) ∞ Y₂]
  [T2Space Y₂] [SigmaCompactSpace Y₂] [ConnectedSpace Y₂] {ι₂ : Type*} [Fintype ι₂]
  {F₂ : HolChartFamily Y₂ ι₂} {K₂ Ω₂ M₂ : Set Y₂}

/-- **`G` and `J` are mutually inverse.** Transfers `τ : A₁ → (M₂ → ℂ)` and
`τ' : A₂ → (M₁ → ℂ)` with (H1) continuity, (H2) holomorphy inside, (H3) local nonconstancy,
no isolated points in `M₁`, `M₂`, boundary compatibility on `B₁`, `B₂`, and uniqueness of
transfers on both sides. -/
theorem asmG_inverse (S₁ : GermSetting F₁ K₁ Ω₁ M₁) (S₂ : GermSetting F₂ K₂ Ω₂ M₂)
    {τ : F₁.germAlgebra M₁ →ₐ[ℂ] (M₂ → ℂ)} {τ' : F₂.germAlgebra M₂ →ₐ[ℂ] (M₁ → ℂ)}
    {G : M₂ → M₁} {J : M₁ → M₂}
    (hG : ∀ (y : M₂) (u : F₁.germAlgebra M₁), τ u y = (u : M₁ → ℂ) (G y))
    (hJ : ∀ (x : M₁) (v : F₂.germAlgebra M₂), τ' v x = (v : M₂ → ℂ) (J x))
    (hτc : ∀ u, Continuous (τ u)) (hτ'c : ∀ v, Continuous (τ' v))
    (hτhol : ∀ u, F₂.AsmHolOnInterior M₂ (τ u)) (hτ'hol : ∀ v, F₁.AsmHolOnInterior M₁ (τ' v))
    (hτnc : ∀ (u : F₁.germAlgebra M₁) (f : Y₂ → ℂ), (∀ x : M₂, τ u x = f x) →
      ∀ y ∈ interior M₂, (∀ᶠ x in 𝓝 y, f x = f y) → ∀ x x' : M₁, (u : M₁ → ℂ) x = (u : M₁ → ℂ) x')
    (hτ'nc : ∀ (v : F₂.germAlgebra M₂) (f : Y₁ → ℂ), (∀ x : M₁, τ' v x = f x) →
      ∀ y ∈ interior M₁, (∀ᶠ x in 𝓝 y, f x = f y) → ∀ x x' : M₂, (v : M₂ → ℂ) x = (v : M₂ → ℂ) x')
    (hacc₁ : ∀ p ∈ M₁, p ∈ closure (M₁ \ {p})) (hacc₂ : ∀ p ∈ M₂, p ∈ closure (M₂ \ {p}))
    {g : Y₂ → Y₁} (hg : ∀ x : M₂, g x = G x) {j : Y₁ → Y₂} (hj : ∀ x : M₁, j x = J x)
    {B₁ : Set M₁} {B₂ : Set M₂} (hGJ : ∀ b ∈ B₁, G (J b) = b) (hJG : ∀ b ∈ B₂, J (G b) = b)
    (huniq₁ : ∀ φ ψ : M₁ → ℂ, Continuous φ → Continuous ψ → F₁.AsmHolOnInterior M₁ φ →
      F₁.AsmHolOnInterior M₁ ψ → (∀ b ∈ B₁, φ b = ψ b) → φ = ψ)
    (huniq₂ : ∀ φ ψ : M₂ → ℂ, Continuous φ → Continuous ψ → F₂.AsmHolOnInterior M₂ φ →
      F₂.AsmHolOnInterior M₂ ψ → (∀ b ∈ B₂, φ b = ψ b) → φ = ψ) :
    (∀ x : M₁, G (J x) = x) ∧ ∀ y : M₂, J (G y) = y := by
  have hGc := charMapG_continuous S₁ hτc hG
  have hJc := charMapG_continuous S₂ hτ'c hJ
  have hGint : ∀ y ∈ interior M₂, g y ∈ interior M₁ := fun y hy => by
    obtain ⟨k, hk⟩ := S₂.exists_source (interior_subset hy)
    exact asmG_mem_interior S₁ hG hGc hτhol hτnc hacc₁ hg hy hk
  have hJint : ∀ x ∈ interior M₁, j x ∈ interior M₂ := fun x hx => by
    obtain ⟨i, hi⟩ := S₁.exists_source (interior_subset hx)
    exact asmG_mem_interior S₂ hJ hJc hτ'hol hτ'nc hacc₂ hj hx hi
  refine ⟨asmG_comp_eq_self S₁ S₂ hG hGc hτhol hJc hj hJint
      (fun x hx i k hi hk => asmG_differentiableAt S₂ hJ hJc hτ'hol hj hx hk hi) hGJ huniq₁,
    asmG_comp_eq_self S₂ S₁ hJ hJc hτ'hol hGc hg hGint
      (fun y hy k i hk hi => asmG_differentiableAt S₁ hG hGc hτhol hg hy hi hk) hJG huniq₂⟩

end BothWays

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.asm_exists_localInverse_coordinate
#print axioms PLaplaceGenus.HolChartFamily.asmG_differentiableAt
#print axioms PLaplaceGenus.HolChartFamily.asmG_mem_interior
#print axioms PLaplaceGenus.HolChartFamily.asmG_comp_eq_self
#print axioms PLaplaceGenus.HolChartFamily.asmG_inverse
