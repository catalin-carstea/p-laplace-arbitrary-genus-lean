import BoundaryMeasureIdentityGreen
import BoundaryMeasureIdentityDN
import SurfaceDirichletSmooth

/-!
# Lemma 11 of `inverse-uniqueness.tex`: identity with a boundary measure

Setting (§5 of the paper). Two smooth densities `C₁, C₂` with the same weak
Dirichlet-to-Neumann map share the normalized structure `N`, i.e.
`Cⱼ = sⱼ² N` with smooth positive scalars `sⱼ` (`sⱼ = √σⱼ`, `σⱼ = √det Cⱼ`
when `det N = 1`). Solutions `vⱼ` of `div(Cⱼ∇vⱼ) = 0` give
`uⱼ = sⱼ vⱼ`, which solve `div(N∇uⱼ) = qⱼ uⱼ` with `qⱼ = div(N∇sⱼ)/sⱼ`
(`chartDivergence_conformalProduct`, the Liouville transform `eq:liou`).

## Chart language

All integrals are written with the fixed smooth partition `ρ` subordinate to
the chart family, as for `surfaceDensityFlux`.

* Bulk. In chart `k`, `chartPotential N s k q = div(Nₖ∇s)(q)/s`. For a metric `g`
  compatible with a determinant-one `N` (`N = √det g · g⁻¹` in coordinates),
  `div(N∇s) dx = Δ_g s dV_g`, so `chartPotential N s k q dq` is the chart reading
  of `q dV_g` with `q = s⁻¹ Δ_g s`. The left side of the identity is
  `∫_M W u₁ u₂ dV_g` with `W = q₁ - q₂`.
* Boundary. The first coordinate of `chartProductCoordinates` is the inward
  normal. For a function `f`, `-(Nₖ∇f)₀ dy` on the flat face is the conormal
  derivative `∂_ν f dS` (outward). The right side is `∫_{∂M} b u₁ u₂ dS` with
  `b = (∂_ν s₁ - ∂_ν s₂)/s₀`, written as `(u₁u₂/s₁) · (-(N∇s₁)₀ + (N∇s₂)₀)`.

## Results

* `weakDN_flux_symm` : DN symmetry for weak solutions. With
  `SameWeakLinearDN C₁ C₂`, `flux_{C₁}(v₁, v₂) = flux_{C₂}(v₂, v₁)` for weak
  solutions `v₁` (of `C₁`) and `v₂` (of `C₂`), with arbitrary traces.
* `boundaryCurrentPairing_symm` : the boundary form
  `∫_{∂M} v₂ j_{v₁} = ∫_{∂M} v₁ j_{v₂}` for smooth classical solutions.
* `boundaryMeasureIdentity` : Lemma 11, for real smooth solutions.
* `boundaryMeasureIdentity_of_weak` : the same identity for every pair of weak
  solutions with smooth boundary data, through the smooth representatives of
  `surfaceDensity_weakSolution_smooth`.

## Explicit hypotheses

* `hs₀ : ∀ x ∈ ∂M, s₁ x = s₂ x`. The paper uses `s₀ = s₁|∂M = s₂|∂M` without
  proof in §5 (boundary determination of the conformal factor). It is not
  derived here.
* `Cⱼ = sⱼ² N` with a common smooth density `N` and smooth positive `sⱼ` on `M`
  (`SurfaceConductivityDensity.IsScalarMultiple`). Producing `N` and the global
  functions `sⱼ` from `normalizedDensity C₁ = normalizedDensity C₂` is not done
  here. The identity does not use `det N = 1`.

Complex solutions: both sides are bilinear in `(u₁, u₂)`, so the complex
identity follows by expanding real and imaginary parts.
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti Filter Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem bm_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem bm_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a bm_two_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) bm_one_lt_two bm_two_ne_top

/-- `C = s² N` up to the closed chart cores. -/
def SurfaceConductivityDensity.IsScalarMultiple (C N : SurfaceConductivityDensity c)
    (s : M → ℝ) : Prop :=
  ∀ k, ∀ q ∈ (c k).coordinateClosure,
    C.coeff k q = s ((c k).coordinates.symm q) ^ 2 • N.coeff k q

/-- Chart reading of the Liouville potential `q = s⁻¹ Δ_g s` against the
coordinate measure: `div(Nₖ ∇s)/s` in chart `k`. -/
def chartPotential (N : SurfaceConductivityDensity c) (s : M → ℝ) (k : ι)
    (q : ChartPlane) : ℝ :=
  chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector s (c k) x) q /
    s ((c k).coordinates.symm q)

include hc in
theorem SurfaceConductivityDensity.IsScalarMultiple.isSmooth
    {C N : SurfaceConductivityDensity c} {s : M → ℝ} (h : C.IsScalarMultiple N s)
    (hN : N.IsSmooth c) (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) : C.IsSmooth c := by
  intro k l m
  have hS := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hs k
  refine ((hS.pow 2).mul (hN k l m)).congr fun x hx => ?_
  rw [h k x hx]
  rfl

include hc in
/-- **Liouville transform in a chart.** If `C = s² N` and `div(Cₖ∇v) = 0` at an
interior chart point, then `u = s v` satisfies `div(Nₖ∇u) = (div(Nₖ∇s)/s) u`
there. -/
theorem chartDivergence_conformalProduct (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s v : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v)
    (hspos : ∀ x, 0 < s x) {C : SurfaceConductivityDensity c} (hC : C.IsScalarMultiple N s)
    {k : ι} {q : ChartPlane} (hq : q ∈ (c k).domain)
    (hdiv : chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector v (c k) x) q = 0) :
    chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector (fun y => s y * v y) (c k) x) q =
      chartPotential N s k q * (s ((c k).coordinates.symm q) * v ((c k).coordinates.symm q)) := by
  let S : ChartPlane → ℝ := s ∘ (c k).coordinates.symm
  let W : ChartPlane → ℝ := v ∘ (c k).coordinates.symm
  have hn : ((c k).domain : Set ChartPlane) ∈ 𝓝 q := (c k).domain.isOpen.mem_nhds hq
  have hncl : (c k).coordinateClosure ∈ 𝓝 q :=
    mem_of_superset hn ((c k).domain_subset_coordinateClosure (hc k))
  have hsv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => s y * v y) := hs.mul hv
  have e1 : (fun x => N.coeff k x *ᵥ surfaceChartCovector (fun y => s y * v y) (c k) x) =ᶠ[𝓝 q]
      fun x => N.coeff k x *ᵥ chartGrad (fun y => S y * W y) x := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hsv hx]
    rfl
  have e2 : (fun x => N.coeff k x *ᵥ surfaceChartCovector s (c k) x) =ᶠ[𝓝 q]
      fun x => N.coeff k x *ᵥ chartGrad S x := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hs hx]
  have e3 : (fun x => C.coeff k x *ᵥ surfaceChartCovector v (c k) x) =ᶠ[𝓝 q]
      fun x => S x ^ 2 • (N.coeff k x *ᵥ chartGrad W x) := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hv hx,
      hC k x ((c k).domain_subset_coordinateClosure (hc k) hx), smul_mulVec]
    rfl
  have hA : ∀ i j, DifferentiableAt ℝ (fun x => N.coeff k x i j) q := fun i j =>
    ((hN k i j).differentiableOn (by simp) q
      ((c k).domain_subset_coordinateClosure (hc k) hq)).differentiableAt hncl
  have hsymm : (N.coeff k q)ᵀ = N.coeff k q := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (N.posDef k q ((c k).domain_subset_coordinateClosure (hc k) hq)).isHermitian
  have hS : ContDiffAt ℝ 2 S q := (contDiffAt_coordinateReading hc hs hq).of_le (by simp)
  have hW : ContDiffAt ℝ 2 W q := (contDiffAt_coordinateReading hc hv hq).of_le (by simp)
  have L := chartDivergence_liouville hA hsymm hS hW
  rw [← chartDivergence_congr e3, hdiv, add_zero, ← chartDivergence_congr e2,
    ← chartDivergence_congr e1] at L
  have hs0 : S q ≠ 0 := (hspos _).ne'
  have hL : chartDivergence (fun x => N.coeff k x *ᵥ
      surfaceChartCovector (fun y => s y * v y) (c k) x) q =
      W q * chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector s (c k) x) q := by
    apply mul_left_cancel₀ hs0
    rw [L]
    ring
  rw [hL, chartPotential]
  change _ = _ / S q * (S q * W q)
  field_simp

theorem boundaryMeasure_face_algebra {s₁ s₂ v₁ v₂ r : ℝ} {A : Mat₂} {X₁ X₂ Y₁ Y₂ : Covector}
    (hs : s₁ = s₂) (h0 : s₁ ≠ 0) :
    r * (s₁ * v₁) * (A *ᵥ (s₂ • Y₂ + v₂ • X₂)) 0 - r * (s₂ * v₂) * (A *ᵥ (s₁ • Y₁ + v₁ • X₁)) 0 =
      r * v₁ * ((s₂ ^ 2 • A) *ᵥ Y₂) 0 - r * v₂ * ((s₁ ^ 2 • A) *ᵥ Y₁) 0 -
        r * (s₁ * v₁ * (s₂ * v₂) / s₁ * ((A *ᵥ X₁) 0 - (A *ᵥ X₂) 0)) := by
  subst hs
  simp only [mulVec_add, mulVec_smul, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem measurableSet_face (k : ι) :
    MeasurableSet {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius} :=
  (isOpen_ball.preimage (chartProductCoordinates.symm.continuous.comp
    (continuous_const.prodMk continuous_id))).measurableSet

include hc in
theorem integrableOn_face_current [CompactSpace M] (k : ι) {ψ : M → ℝ} (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ (c k).source) {f g : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (A : SurfaceConductivityDensity c) :
    IntegrableOn (fun y => ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
        f ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
        (A.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
          surfaceChartCovector g (c k) (chartProductCoordinates.symm (0, y))) 0)
      {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius} := by
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hpair : ContinuousOn (fun x => (A.coeff k x, surfaceChartCovector g (c k) x))
      (c k).coordinateClosure :=
    (A.continuousOn k).prodMk (surfaceChartCovector_continuousOn g hg (c k) (hc k))
  have h2 := hm.comp_continuousOn hpair
  have h3 : ContinuousOn (fun p => (A.coeff k p *ᵥ surfaceChartCovector g (c k) p) 0)
      (c k).coordinateClosure :=
    (continuous_apply (0 : Fin 2)).comp_continuousOn h2
  have hF : ContinuousOn (fun p => f ((c k).coordinates.symm p) *
      (A.coeff k p *ᵥ surfaceChartCovector g (c k) p) 0) (c k).coordinateClosure :=
    (hf.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse).mul h3
  exact (integrableOn_face k hψ hψs hF).congr_fun (fun y _ => by dsimp only; ring)
    (measurableSet_face k)

set_option maxHeartbeats 4000000 in
include hc in
/-- The face part of Lemma 11 in one chart. -/
theorem boundaryMeasure_face_chart [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ v₁ v₂ u₁ u₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁)
    (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂) (hs₁pos : ∀ x, 0 < s₁ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂)
    (hu₁ : ∀ x, u₁ x = s₁ x * v₁ x) (hu₂ : ∀ x, u₂ x = s₂ x * v₂ x)
    (k : ι) {ψ : M → ℝ} (hψ : Continuous ψ) (hψs : tsupport ψ ⊆ (c k).source) :
    (∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          u₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector u₂ (c k) (chartProductCoordinates.symm (0, y))) 0) -
      (∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          u₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector u₁ (c k) (chartProductCoordinates.symm (0, y))) 0) =
    (∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          v₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C₂.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₂ (c k) (chartProductCoordinates.symm (0, y))) 0) -
      (∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          v₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C₁.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₁ (c k) (chartProductCoordinates.symm (0, y))) 0) -
      (∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ψ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (u₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
            u₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) /
            s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
            ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
              (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0))) := by
  have hu₁f : u₁ = fun x => s₁ x * v₁ x := funext hu₁
  have hu₂f : u₂ = fun x => s₂ x * v₂ x := funext hu₂
  have hU₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₁ := hu₁f ▸ hs₁.mul hv₁
  have hU₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₂ := hu₂f ▸ hs₂.mul hv₂
  have hinv := (c k).continuousOn_coordinateClosure_inverse
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hcur {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
      ContinuousOn (fun p => (N.coeff k p *ᵥ surfaceChartCovector f (c k) p) 0)
        (c k).coordinateClosure :=
    (continuous_apply (0 : Fin 2)).comp_continuousOn (hm.comp_continuousOn
      ((N.continuousOn k).prodMk (surfaceChartCovector_continuousOn f hf (c k) (hc k))))
  have hval {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
      ContinuousOn (fun p => f ((c k).coordinates.symm p)) (c k).coordinateClosure :=
    hf.continuous.comp_continuousOn hinv
  have hFb : ContinuousOn (fun p => u₁ ((c k).coordinates.symm p) * u₂ ((c k).coordinates.symm p) /
      s₁ ((c k).coordinates.symm p) * ((N.coeff k p *ᵥ surfaceChartCovector s₁ (c k) p) 0 -
        (N.coeff k p *ᵥ surfaceChartCovector s₂ (c k) p) 0)) (c k).coordinateClosure :=
    (((hval hU₁).mul (hval hU₂)).div (hval hs₁) fun p _ => (hs₁pos _).ne').mul
      ((hcur hs₁).sub (hcur hs₂))
  have hintb := integrableOn_face k hψ hψs hFb
  rw [← integral_sub (integrableOn_face_current hc k hψ hψs hU₁ hU₂ N)
      (integrableOn_face_current hc k hψ hψs hU₂ hU₁ N),
    ← integral_sub (integrableOn_face_current hc k hψ hψs hv₁ hv₂ C₂)
      (integrableOn_face_current hc k hψ hψs hv₂ hv₁ C₁),
    ← integral_sub ?_ hintb]
  swap
  · exact (integrableOn_face_current hc k hψ hψs hv₁ hv₂ C₂).sub
      (integrableOn_face_current hc k hψ hψs hv₂ hv₁ C₁)
  refine setIntegral_congr_fun (measurableSet_face k) fun y hy => ?_
  have hpK := face_mem_coordinateClosure k hy
  have hb := hs₀ _ (face_mem_boundary hc k hy)
  have e₁ : surfaceChartCovector u₁ (c k) (chartProductCoordinates.symm (0, y)) =
      s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) •
          surfaceChartCovector v₁ (c k) (chartProductCoordinates.symm (0, y)) +
        v₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) •
          surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y)) := by
    rw [hu₁f]; exact surfaceChartCovector_mul_eqOn hc hs₁ hv₁ k hpK
  have e₂ : surfaceChartCovector u₂ (c k) (chartProductCoordinates.symm (0, y)) =
      s₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) •
          surfaceChartCovector v₂ (c k) (chartProductCoordinates.symm (0, y)) +
        v₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) •
          surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y)) := by
    rw [hu₂f]; exact surfaceChartCovector_mul_eqOn hc hs₂ hv₂ k hpK
  rw [e₁, e₂, hu₁, hu₂, hC₁ k _ hpK, hC₂ k _ hpK]
  exact boundaryMeasure_face_algebra hb (hs₁pos _).ne'

set_option maxHeartbeats 4000000 in
include hc in
/-- The bulk part of Lemma 11 in one chart. -/
theorem boundaryMeasure_bulk_chart (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ v₁ v₂ u₁ u₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁)
    (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂)
    (hu₁ : ∀ x, u₁ x = s₁ x * v₁ x) (hu₂ : ∀ x, u₂ x = s₂ x * v₂ x) (k : ι)
    (hdiv₁ : ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0)
    (hdiv₂ : ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0)
    {ψ : M → ℝ} (hψ : Continuous ψ) :
    (∫ q in ((c k).domain : Set ChartPlane),
        ψ ((c k).coordinates.symm q) *
          ((chartPotential N s₁ k q - chartPotential N s₂ k q) *
            u₁ ((c k).coordinates.symm q) * u₂ ((c k).coordinates.symm q))) =
      (∫ q in ((c k).domain : Set ChartPlane),
        ψ ((c k).coordinates.symm q) * u₂ ((c k).coordinates.symm q) *
          chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector u₁ (c k) x) q) -
      (∫ q in ((c k).domain : Set ChartPlane),
        ψ ((c k).coordinates.symm q) * u₁ ((c k).coordinates.symm q) *
          chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector u₂ (c k) x) q) := by
  have hu₁f : u₁ = fun x => s₁ x * v₁ x := funext hu₁
  have hu₂f : u₂ = fun x => s₂ x * v₂ x := funext hu₂
  have hU₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₁ := hu₁f ▸ hs₁.mul hv₁
  have hU₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₂ := hu₂f ▸ hs₂.mul hv₂
  have i₁ : IntegrableOn (fun q => ψ ((c k).coordinates.symm q) * u₂ ((c k).coordinates.symm q) *
      chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector u₁ (c k) x) q)
      ((c k).domain : Set ChartPlane) :=
    integrableOn_domain_mul_chartDivergence hc N hN hU₁
      (θ := fun x => ψ x * u₂ x) (hψ.mul hU₂.continuous) k
  have i₂ : IntegrableOn (fun q => ψ ((c k).coordinates.symm q) * u₁ ((c k).coordinates.symm q) *
      chartDivergence (fun x => N.coeff k x *ᵥ surfaceChartCovector u₂ (c k) x) q)
      ((c k).domain : Set ChartPlane) :=
    integrableOn_domain_mul_chartDivergence hc N hN hU₂
      (θ := fun x => ψ x * u₁ x) (hψ.mul hU₁.continuous) k
  rw [← integral_sub i₁ i₂]
  refine setIntegral_congr_fun (c k).domain.isOpen.measurableSet fun q hq => ?_
  have L₁ := chartDivergence_conformalProduct hc N hN hs₁ hv₁ hs₁pos hC₁ hq (hdiv₁ q hq)
  have L₂ := chartDivergence_conformalProduct hc N hN hs₂ hv₂ hs₂pos hC₂ hq (hdiv₂ q hq)
  rw [← hu₁f] at L₁
  rw [← hu₂f] at L₂
  rw [L₁, L₂, hu₁, hu₂]
  ring

section Main

variable [CompactSpace M] [PreconnectedSpace M]

set_option maxHeartbeats 4000000 in
include hc horient in
/-- **Lemma 11 (identity with a boundary measure), real smooth solutions.**
Let `C₁ = s₁² N` and `C₂ = s₂² N` have the same weak DN map, with `s₁ = s₂` on
`∂M`. For smooth classical solutions `vⱼ` of `div(Cⱼ∇vⱼ) = 0` that are also the
weak solutions `vⱼ'`, and `uⱼ = sⱼ vⱼ`,

`∑ₖ ∫ ρₖ (q₁ - q₂) u₁ u₂ dq = -∑ₖ ∫_{face} ρₖ (u₁u₂/s₁) ((N∇s₁)₀ - (N∇s₂)₀) dy`,

that is `∫_M W u₁ u₂ dV_g = ∫_{∂M} b u₁ u₂ dS`. -/
theorem boundaryMeasureIdentity
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {v₁ v₂ : M → ℝ} (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁) (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂)
    (v₁' v₂' : V)
    (hrep₁ : ∀ i, (W1p.value (v₁'.1 i) : ChartPlane → ℝ)
      =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₁ ∘ (c i).coordinates.symm)
    (hrep₂ : ∀ i, (W1p.value (v₂'.1 i) : ChartPlane → ℝ)
      =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₂ ∘ (c i).coordinates.symm)
    (hweak₁ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₁ ρ v₁'.val w.val = 0)
    (hweak₂ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₂ ρ v₂'.val w.val = 0)
    (hdiv₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0)
    (hdiv₂ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0)
    {u₁ u₂ : M → ℝ} (hu₁ : ∀ x, u₁ x = s₁ x * v₁ x) (hu₂ : ∀ x, u₂ x = s₂ x * v₂ x) :
    (∑ k, ∫ q in ((c k).domain : Set ChartPlane),
        ρ k ((c k).coordinates.symm q) *
          ((chartPotential N s₁ k q - chartPotential N s₂ k q) *
            u₁ ((c k).coordinates.symm q) * u₂ ((c k).coordinates.symm q))) =
      -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (u₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
            u₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) /
            s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
            ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
              (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0)) := by
  have hU₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₁ := (funext hu₁ : u₁ = _) ▸ hs₁.mul hv₁
  have hU₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₂ := (funext hu₂ : u₂ = _) ▸ hs₂.mul hv₂
  have G1 := smoothSurfaceDensityFlux_add_bulk_eq_boundaryPairing hc horient N hN ρ hρ hU₁ hU₂
  have G2 := smoothSurfaceDensityFlux_add_bulk_eq_boundaryPairing hc horient N hN ρ hρ hU₂ hU₁
  rw [← smoothSurfaceDensityFlux_comm hc N ρ u₁ u₂] at G2
  have hDNs := boundaryCurrentPairing_symm hc horient hcover root hroot (hC₁.isSmooth hc hN hs₁)
    (hC₂.isSmooth hc hN hs₂) hDN ρ hρ hv₁ hv₂ v₁' v₂' hrep₁ hrep₂ hweak₁ hweak₂ hdiv₁ hdiv₂
  have key : ∀ F B12 B21 P12 P21 D1 D2 Bt S : ℝ, F + B12 = -P12 → F + B21 = -P21 →
      S = B12 - B21 → P21 - P12 = D2 - D1 - Bt → D1 = D2 → S = -Bt := by
    intros; linarith
  refine key _ _ _ _ _ _ _ _ _ G1 G2 ?_ ?_ hDNs
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => boundaryMeasure_bulk_chart hc N hN hs₁ hs₂ hv₁ hv₂
      hs₁pos hs₂pos hC₁ hC₂ hu₁ hu₂ k (hdiv₁ k) (hdiv₂ k) (ρ k).contMDiff.continuous
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => boundaryMeasure_face_chart hc N hs₁ hs₂ hv₁ hv₂ hs₁pos
      hs₀ hC₁ hC₂ hu₁ hu₂ k (ρ k).contMDiff.continuous (hρ k)

include hc horient in
/-- **Lemma 11 for weak solutions with smooth boundary data.** For weak
solutions `vⱼ'` of `div(Cⱼ∇·) = 0` whose traces are those of smooth functions,
the smooth representatives `vⱼ` given by `surfaceDensity_weakSolution_smooth`
satisfy the boundary-measure identity for `uⱼ = sⱼ vⱼ`. -/
theorem boundaryMeasureIdentity_of_weak
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₁) (hf₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₂)
    (φ₁ φ₂ : V)
    (hφ₁ : ∀ i, (W1p.value (φ₁.1 i) : ChartPlane → ℝ)
      =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] f₁ ∘ (c i).coordinates.symm)
    (hφ₂ : ∀ i, (W1p.value (φ₂.1 i) : ChartPlane → ℝ)
      =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] f₂ ∘ (c i).coordinates.symm)
    (v₁' v₂' : V) (htrace₁ : T v₁' = T φ₁) (htrace₂ : T v₂' = T φ₂)
    (hweak₁ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₁ ρ v₁'.val w.val = 0)
    (hweak₂ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₂ ρ v₂'.val w.val = 0) :
    ∃ v₁ v₂ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂ ∧
      (∀ i, (W1p.value (v₁'.1 i) : ChartPlane → ℝ)
        =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₁ ∘ (c i).coordinates.symm) ∧
      (∀ i, (W1p.value (v₂'.1 i) : ChartPlane → ℝ)
        =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₂ ∘ (c i).coordinates.symm) ∧
      ∀ {u₁ u₂ : M → ℝ}, (∀ x, u₁ x = s₁ x * v₁ x) → (∀ x, u₂ x = s₂ x * v₂ x) →
      (∑ k, ∫ q in ((c k).domain : Set ChartPlane),
          ρ k ((c k).coordinates.symm q) *
            ((chartPotential N s₁ k q - chartPotential N s₂ k q) *
              u₁ ((c k).coordinates.symm q) * u₂ ((c k).coordinates.symm q))) =
        -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
          ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
            (u₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
              u₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) /
              s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
              ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                  surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
                (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                  surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0)) := by
  have hC₁s := hC₁.isSmooth hc hN hs₁
  have hC₂s := hC₂.isSmooth hc hN hs₂
  obtain ⟨v₁, hv₁, hrep₁, hdiv₁⟩ := surfaceDensity_weakSolution_smooth hc horient hcover C₁ hC₁s
    ρ hρ hf₁ φ₁ v₁' hφ₁ htrace₁ hweak₁
  obtain ⟨v₂, hv₂, hrep₂, hdiv₂⟩ := surfaceDensity_weakSolution_smooth hc horient hcover C₂ hC₂s
    ρ hρ hf₂ φ₂ v₂' hφ₂ htrace₂ hweak₂
  exact ⟨v₁, v₂, hv₁, hv₂, hrep₁, hrep₂, fun hu₁ hu₂ =>
    boundaryMeasureIdentity hc horient hcover root hroot N hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂
      hDN ρ hρ hv₁ hv₂ v₁' v₂' hrep₁ hrep₂ hweak₁ hweak₂ hdiv₁ hdiv₂ hu₁ hu₂⟩

end Main

end PLaplaceGenus

#print axioms PLaplaceGenus.chartDivergence_conformalProduct
#print axioms PLaplaceGenus.boundaryMeasureIdentity
#print axioms PLaplaceGenus.boundaryMeasureIdentity_of_weak
