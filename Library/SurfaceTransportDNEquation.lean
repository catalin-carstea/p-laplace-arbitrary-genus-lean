import SurfaceTransportDNHol
import ExponentialSolutionsGradient

/-!
# Transport along the push-in: the Schrödinger equation in charts (B5 step 1.3)

The equation of `ExponentialSolutions*` is read in charts of the open Riemann surface `Y`:
`∂ ∂̄ U = Qc · U`, with `U` the chart reading of a function and `Qc` the chart coefficient of a
`(1,1)`-form (`HolChartFamily.formSpace 1 1`). Along a holomorphic map `Φ : X → Y` (here the
push-in `embedY : M° → Y`), read in atlas charts `eX`, `eY` with transition
`τ = eY ∘ Φ ∘ eX⁻¹`, the reading of `u ∘ Φ` is `U ∘ τ`, and

  `∂ ∂̄ (U ∘ τ) = τ' · conj τ' · (∂ ∂̄ U) ∘ τ`,

so `U ∘ τ` solves the equation with the pulled back `(1,1)` coefficient
`Qc' = τ' · conj τ' · Qc ∘ τ` (the `formSpace 1 1` law).

* `dz_dzbar_comp_holomorphic` : conformal covariance of `∂ ∂̄` (planar).
* `eventually_differentiableAt_chartTransition` : the chart transition of a holomorphic map
  between complex one-manifolds is holomorphic near the base point.
* `dz_dzbar_chartTransition` : the transported equation in charts.
* `SurfacePushIn.dz_dzbar_pullback` : the same for `Φ = embedY`, `X` the conformal interior of
  the density `N` on `M` and `Y = ConformalOpen hA Q`.
* `chartReading_comp_eventuallyEq` : if `U = u ∘ eY⁻¹`, then `U ∘ τ = (u ∘ Φ) ∘ eX⁻¹` near the
  base point.
-/

open Set Filter Function TopologicalSpace Metric Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

/-! ### Planar covariance -/

theorem differentiableAt_dzbar_of_contDiffAt {U : ℂ → ℂ} {w : ℂ} (hU : ContDiffAt ℝ 2 U w) :
    DifferentiableAt ℝ (dzbar U) w := by
  have hD : DifferentiableAt ℝ (fderiv ℝ U) w :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfun : dzbar U = fun v => (2 : ℂ)⁻¹ * (fderiv ℝ U v 1 + I * fderiv ℝ U v I) := by
    funext v; exact dzbar_eq_half_fderiv' U v
  rw [hfun]
  exact ((hD.clm_apply (differentiableAt_const _)).add
    ((hD.clm_apply (differentiableAt_const _)).const_mul I)).const_mul _

theorem analyticAt_of_eventually_differentiableAt {τ : ℂ → ℂ} {z₀ : ℂ}
    (hτ : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ τ z) : AnalyticAt ℂ τ z₀ := by
  have hd : DifferentiableOn ℂ τ (interior {z | DifferentiableAt ℂ τ z}) := fun z hz =>
    (interior_subset hz : DifferentiableAt ℂ τ z).differentiableWithinAt
  exact hd.analyticAt (interior_mem_nhds.2 hτ)

/-- **Conformal covariance of `∂ ∂̄`.** For `τ` holomorphic near `z₀` and `U` of class `C²` at
`τ z₀`: `∂ ∂̄ (U ∘ τ) (z₀) = τ'(z₀) · conj τ'(z₀) · (∂ ∂̄ U)(τ z₀)`. -/
theorem dz_dzbar_comp_holomorphic {U τ : ℂ → ℂ} {z₀ : ℂ}
    (hτ : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ τ z) (hU : ContDiffAt ℝ 2 U (τ z₀)) :
    dz (dzbar (U ∘ τ)) z₀ = (deriv τ z₀ * conj (deriv τ z₀)) * dz (dzbar U) (τ z₀) := by
  have hτa := analyticAt_of_eventually_differentiableAt hτ
  have hU1 : ∀ᶠ w in 𝓝 (τ z₀), DifferentiableAt ℝ U w :=
    (hU.eventually (by simp)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ U (τ z) ∧ DifferentiableAt ℂ τ z :=
    (hτa.continuousAt.eventually hU1).and hτ
  have hcongr : dzbar (U ∘ τ) =ᶠ[𝓝 z₀] fun z => conj (deriv τ z) * dzbar U (τ z) := by
    filter_upwards [hev] with z hz
    exact dzbar_comp hz.1 hz.2
  rw [dz_congr hcongr]
  have hd' : DifferentiableAt ℂ (deriv τ) z₀ := hτa.deriv.differentiableAt
  have hdbar := differentiableAt_dzbar_of_contDiffAt hU
  have h1 : DifferentiableAt ℝ (fun z => conj (deriv τ z)) z₀ :=
    (hasFDerivAt_conj_comp hd').differentiableAt
  have h2 : DifferentiableAt ℝ (fun z => dzbar U (τ z)) z₀ :=
    hdbar.comp z₀ (hτa.differentiableAt.restrictScalars ℝ)
  rw [dz_mul (f := fun z => conj (deriv τ z)) (g := fun z => dzbar U (τ z)) h1 h2,
    dz_conj_comp hd', show (fun z => dzbar U (τ z)) = dzbar U ∘ τ from rfl,
    dz_comp hdbar hτa.differentiableAt]
  ring

/-- The transported equation, planar form: if `∂ ∂̄ U = Qc U` at `τ z₀`, then
`∂ ∂̄ (U ∘ τ) = (τ' conj τ' Qc ∘ τ) (U ∘ τ)` at `z₀`. -/
theorem dz_dzbar_comp_holomorphic_eq {U τ Qc : ℂ → ℂ} {z₀ : ℂ}
    (hτ : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ τ z) (hU : ContDiffAt ℝ 2 U (τ z₀))
    (heq : dz (dzbar U) (τ z₀) = Qc (τ z₀) * U (τ z₀)) :
    dz (dzbar (U ∘ τ)) z₀ =
      (deriv τ z₀ * conj (deriv τ z₀) * Qc (τ z₀)) * (U ∘ τ) z₀ := by
  rw [dz_dzbar_comp_holomorphic hτ hU, heq, Function.comp_apply]
  ring

/-! ### Chart transitions of holomorphic maps -/

section Manifold

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- The chart transition `eY ∘ Φ ∘ eX⁻¹` of a holomorphic map is holomorphic near `eX x`, and
there `eX⁻¹ z ∈ eX.source`, `Φ (eX⁻¹ z) ∈ eY.source`. -/
theorem eventually_differentiableAt_chartTransition {Φ : X → Y}
    (hΦ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ)
    {eX : OpenPartialHomeomorph X ℂ} {eY : OpenPartialHomeomorph Y ℂ}
    (heX : eX ∈ atlas ℂ X) (heY : eY ∈ atlas ℂ Y) {x : X} (hx : x ∈ eX.source)
    (hy : Φ x ∈ eY.source) :
    ∀ᶠ z in 𝓝 (eX x), DifferentiableAt ℂ (eY ∘ Φ ∘ eX.symm) z ∧ z ∈ eX.target ∧
      Φ (eX.symm z) ∈ eY.source := by
  have h1 : ∀ᶠ z in 𝓝 (eX x), z ∈ eX.target := eX.open_target.mem_nhds (eX.map_source hx)
  have hc : ContinuousAt (Φ ∘ eX.symm) (eX x) :=
    (hΦ.continuous.continuousAt).comp (eX.continuousAt_symm (eX.map_source hx))
  have h2 : ∀ᶠ z in 𝓝 (eX x), Φ (eX.symm z) ∈ eY.source := by
    have : (Φ ∘ eX.symm) (eX x) = Φ x := by simp [eX.left_inv hx]
    exact hc.preimage_mem_nhds (by rw [this]; exact eY.open_source.mem_nhds hy)
  filter_upwards [h1, h2] with z hz1 hz2
  refine ⟨?_, hz1, hz2⟩
  have hm := ((mdifferentiableAt_atlas heY hz2).comp (eX.symm z) (hΦ (eX.symm z))).comp z
    (mdifferentiableAt_atlas_symm heX hz1)
  exact mdifferentiableAt_iff_differentiableAt.1 hm

theorem chartTransition_apply {Φ : X → Y} {eX : OpenPartialHomeomorph X ℂ}
    {eY : OpenPartialHomeomorph Y ℂ} {x : X} (hx : x ∈ eX.source) :
    (eY ∘ Φ ∘ eX.symm) (eX x) = eY (Φ x) := by
  simp [eX.left_inv hx]

/-- If `U = u ∘ eY⁻¹`, then `U ∘ τ` is the `eX`-reading of `u ∘ Φ` near `eX x`. -/
theorem chartReading_comp_eventuallyEq {Φ : X → Y} (hΦ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ)
    {eX : OpenPartialHomeomorph X ℂ} {eY : OpenPartialHomeomorph Y ℂ}
    (heX : eX ∈ atlas ℂ X) (heY : eY ∈ atlas ℂ Y) {x : X} (hx : x ∈ eX.source)
    (hy : Φ x ∈ eY.source) (u : Y → ℂ) :
    (u ∘ eY.symm) ∘ (eY ∘ Φ ∘ eX.symm) =ᶠ[𝓝 (eX x)] (u ∘ Φ) ∘ eX.symm := by
  filter_upwards [eventually_differentiableAt_chartTransition hΦ heX heY hx hy] with z hz
  simp [eY.left_inv hz.2.2]

/-- **The transported equation in charts.** Let `Φ : X → Y` be holomorphic, `eX`, `eY` atlas
charts at `x`, `Φ x`, `τ = eY ∘ Φ ∘ eX⁻¹`, and `U` a `C²` chart reading solving
`∂ ∂̄ U = Qc U` at `eY (Φ x)`. Then `U ∘ τ`, the `eX`-reading of `x' ↦ U (eY (Φ x'))`, solves
`∂ ∂̄ (U ∘ τ) = (τ' conj τ' Qc ∘ τ) (U ∘ τ)` at `eX x`. -/
theorem dz_dzbar_chartTransition {Φ : X → Y} (hΦ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ)
    {eX : OpenPartialHomeomorph X ℂ} {eY : OpenPartialHomeomorph Y ℂ}
    (heX : eX ∈ atlas ℂ X) (heY : eY ∈ atlas ℂ Y) {x : X} (hx : x ∈ eX.source)
    (hy : Φ x ∈ eY.source) {U Qc : ℂ → ℂ} (hU : ContDiffAt ℝ 2 U (eY (Φ x)))
    (heq : dz (dzbar U) (eY (Φ x)) = Qc (eY (Φ x)) * U (eY (Φ x))) :
    dz (dzbar (U ∘ (eY ∘ Φ ∘ eX.symm))) (eX x) =
      (deriv (eY ∘ Φ ∘ eX.symm) (eX x) * conj (deriv (eY ∘ Φ ∘ eX.symm) (eX x)) *
        Qc (eY (Φ x))) * U (eY (Φ x)) := by
  have hτ := (eventually_differentiableAt_chartTransition hΦ heX heY hx hy).mono fun _ h => h.1
  have ht := chartTransition_apply (Φ := Φ) (eY := eY) hx
  rw [← ht] at hU heq ⊢
  exact dz_dzbar_comp_holomorphic_eq hτ hU heq

end Manifold

/-! ### Along the push-in -/

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

/-- **Pull-back of solutions in charts.** With `Q` extending the pushed density, let `eY` be an
atlas chart of `Y = ConformalOpen hA Q` at `ψ x` (e.g. a chart of a `HolChartFamily` on `Y`)
and `eX` an isothermal atlas chart of the conformal interior of `N` at `x`. If the chart reading
`U` solves `∂ ∂̄ U = Qc U` at `eY (ψ x)`, then `U ∘ τ`, `τ = eY ∘ ψ ∘ eX⁻¹`, solves the
equation with the pulled back `(1,1)` coefficient `τ' conj τ' Qc ∘ τ` at `eX x`. -/
theorem dz_dzbar_pullback
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    {eX : OpenPartialHomeomorph (ConformalInterior hA N) ℂ}
    {eY : OpenPartialHomeomorph (ConformalOpen hA Q) ℂ}
    (heX : eX ∈ atlas ℂ (ConformalInterior hA N)) (heY : eY ∈ atlas ℂ (ConformalOpen hA Q))
    {x : ConformalInterior hA N} (hx : x ∈ eX.source)
    (hy : embedY hA N hU x ∈ eY.source) {Uc Qc : ℂ → ℂ}
    (hUc : ContDiffAt ℝ 2 Uc (eY (embedY hA N hU x)))
    (heq : dz (dzbar Uc) (eY (embedY hA N hU x)) =
      Qc (eY (embedY hA N hU x)) * Uc (eY (embedY hA N hU x))) :
    let τ := eY ∘ embedY hA N hU ∘ eX.symm
    (∀ᶠ z in 𝓝 (eX x), DifferentiableAt ℂ τ z) ∧
    dz (dzbar (Uc ∘ τ)) (eX x) =
      (deriv τ (eX x) * conj (deriv τ (eX x)) * Qc (τ (eX x))) * (Uc ∘ τ) (eX x) := by
  intro τ
  have hΦ := mdifferentiable_embedY hA hψ hinj hint hbij hor N hU hQ
  refine ⟨(eventually_differentiableAt_chartTransition hΦ heX heY hx hy).mono fun _ h => h.1, ?_⟩
  have ht : τ (eX x) = eY (embedY hA N hU x) := chartTransition_apply hx
  rw [Function.comp_apply, ht]
  exact dz_dzbar_chartTransition hΦ heX heY hx hy hUc heq

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.dz_dzbar_comp_holomorphic
#print axioms PLaplaceGenus.dz_dzbar_comp_holomorphic_eq
#print axioms PLaplaceGenus.eventually_differentiableAt_chartTransition
#print axioms PLaplaceGenus.chartReading_comp_eventuallyEq
#print axioms PLaplaceGenus.dz_dzbar_chartTransition
#print axioms PLaplaceGenus.SurfacePushIn.dz_dzbar_pullback
