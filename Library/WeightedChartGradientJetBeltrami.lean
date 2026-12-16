import WeightedChartBeltramiBounds
import ConjugateChartWirtinger
import QuadraticGradientJet
import NaturalizedFactoredFlux
import WeightedChartFluxFactor

open Filter Set Function Complex Matrix
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Gradient Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

private theorem weakChartCoordinateNorm_le (v : E) : ‖WithLp.ofLp v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => ?_
  rw [← EuclideanSpace.basisFun_inner]
  simpa using norm_inner_le_norm (𝕜 := ℝ) (e i) v

private theorem chartDifferential_eq_ofLp_gradient (u : E → ℝ) (x : E) :
    chartDifferential u x = WithLp.ofLp (∇ u x) := by
  funext i
  change fderiv ℝ u x (e i) = _
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    real_inner_comm, EuclideanSpace.basisFun_inner]

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A symmetric first jet of the weak gradient with vanishing
differentiated flux trace satisfies the pointwise weak Beltrami
inequality. A smooth quadratic with the same first jet permits
using the exact coordinate coefficient identity at this point. -/
theorem chartGradientJet_beltrami_bound_of_fluxTrace_zero
    {p : ℝ} (hp : 2 ≤ p) {W : Set E} (hW : IsOpen W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A W) (hpos : ∀ y ∈ W, (A y).PosDef)
    {x : E} (hx : x ∈ W) {a : E} (ha : a ≠ 0)
    {T D : M} (hT : ∀ v w, ⟪T v, w⟫_ℝ = ⟪v, T w⟫_ℝ)
    (hD : (fderiv ℝ (radialGradientPower ((p - 2) / 2)) a).comp T = D)
    (hTrace :
      let s := (p - 2) / 2
      let L := pChartFluxFactor ∘ A
      (∑ i, ⟪e i, ((fderiv ℝ (naturalizedFactoredFlux s)
        (L x, radialGradientPower s a)).comp ((fderiv ℝ L x).prod D)) (e i)⟫_ℝ) = 0)
    {k d : ℝ} (hd : 0 ≤ d)
    (hBnd : let v := WithLp.ofLp a
      let B := pChartPrincipal p (A x) v
      let μ := gradientBeltramiCoeff B
      ‖μ‖ + ‖conj μ‖ ≤ k ∧
      |(∑ i, pChartDrift p (A x) (fderiv ℝ A x (e i)) v i) / (B 0 0 + B 1 1)| ≤ d * ‖v‖) :
    ‖chartDerivativeBarZ T‖ ≤ k * ‖chartDerivativeZ T‖ + d * ‖conjugateChartIso a‖ := by
  let u := quadraticPotentialJet x a T
  let V := ∇ u
  let s := (p - 2) / 2
  let L := pChartFluxFactor ∘ A
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hV : V = fun y => a + T (y - x) := gradient_quadraticPotentialJet x a T hT
  have hVx : V x = a := by rw [hV]; simp
  have hVT : HasFDerivAt V T x := by
    rw [hV]
    simpa only [ContinuousLinearMap.comp_id, Function.comp_apply, id_eq] using
      (T.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).const_add a
  have hL : ContDiffOn ℝ 1 L W := contDiffOn_pChartFluxFactor.comp hA fun y hy =>
    ⟨(hpos y hy).diag_pos, (hpos y hy).det_pos⟩
  have hL' := ((hL.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)).hasFDerivAt
  have hN : HasFDerivAt (radialGradientPower s ∘ V) D x := by
    have h := ((contDiff_one_radialGradientPower hs).differentiable one_ne_zero
      (V x)).hasFDerivAt.comp x hVT
    rwa [hVx, hD] at h
  let F := fun y => WithLp.toLp 2 (pChartFlux p (A y) (chartDifferential u y))
  let DF := (fderiv ℝ (naturalizedFactoredFlux s) (L x, radialGradientPower s a)).comp
    ((fderiv ℝ L x).prod D)
  have hF : HasFDerivAt F DF x := by
    have hq := (contDiff_one_naturalizedFactoredFlux hs).differentiable one_ne_zero
      (L x, radialGradientPower s (V x))
    have h := hq.hasFDerivAt.comp x (hL'.prodMk hN)
    rw [hVx] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [(show ∀ᶠ y in 𝓝 x, y ∈ W from hW.mem_nhds hx)] with y hy
    change WithLp.toLp 2 (pChartFlux p (A y) (chartDifferential u y)) =
      naturalizedFactoredFlux s (L y, radialGradientPower s (V y))
    rw [chartDifferential_eq_ofLp_gradient, naturalizedFactoredFlux_radialGradientPower (by linarith : -1 < s),
      show 2 * s = p - 2 by dsimp only [s]; ring]
    exact (factoredGradientFlux_pChartFluxFactor p (hpos y hy) (V y)).symm
  let P := fun i : Fin 2 => EuclideanSpace.proj i (𝕜 := ℝ)
  have hcoord (i : Fin 2) : HasFDerivAt (fun q => pChartFlux p (A q) (chartDifferential u q) i)
      ((P i).comp DF) x := (P i).hasFDerivAt.comp x hF
  have hDiv : coordinateDivergence F x = 0 := by
    rw [coordinateDivergence_eq_sum]
    trans ∑ i, ⟪e i, DF (e i)⟫_ℝ
    · apply Finset.sum_congr rfl
      intro i hi
      change fderiv ℝ (fun q => pChartFlux p (A q) (chartDifferential u q) i) x (e i) = _
      rw [(hcoord i).fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.basisFun_inner]
      rfl
    · exact hTrace
  have hvEq : chartDifferential u x = WithLp.ofLp a := by
    rw [chartDifferential_eq_ofLp_gradient, show ∇ u x = V x from rfl, hVx]
  have hv : chartDifferential u x ≠ 0 := by
    rw [hvEq]
    exact fun h => ha (WithLp.ofLp_injective 2 h)
  have hBel := weightedChart_complexGradientBeltrami_of_flux_divergence_zero
    (by linarith : 1 < p) ((hA.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx))
    (hpos x hx) ((contDiff_quadraticPotentialJet x a T).contDiffAt) hv
    (fun i => (hcoord i).differentiableAt) hDiv
  have hFder : fderiv ℝ (chartComplexGradient u) x = conjugateChartIso.toContinuousLinearMap.comp T := by
    rw [show chartComplexGradient u = conjugateChartIso ∘ V from
      funext (chartComplexGradient_eq_conjugateChartIso_gradient u)]
    exact (conjugateChartIso.toContinuousLinearMap.hasFDerivAt.comp x hVT).fderiv
  have hZ : chartWirtingerZ (chartComplexGradient u) x = chartDerivativeZ T := by
    rw [chartWirtingerZ, hFder]
    rfl
  have hB : chartWirtingerBarZ (chartComplexGradient u) x = chartDerivativeBarZ T := by
    rw [chartWirtingerBarZ, hFder]
    rfl
  obtain ⟨_, hb⟩ := hBel
  let B := pChartPrincipal p (A x) (WithLp.ofLp a)
  let μ := gradientBeltramiCoeff B
  let d₀ := (∑ i, pChartDrift p (A x) (fderiv ℝ A x (e i)) (WithLp.ofLp a) i) /
    (B 0 0 + B 1 1)
  have hEq : chartDerivativeBarZ T =
      μ * chartDerivativeZ T + conj μ * conj (chartDerivativeZ T) - ((d₀ : ℝ) : ℂ) := by
    change chartWirtingerBarZ (chartComplexGradient u) x =
      gradientBeltramiCoeff (pChartPrincipal p (A x) (chartDifferential u x)) *
          chartWirtingerZ (chartComplexGradient u) x +
        conj (gradientBeltramiCoeff (pChartPrincipal p (A x) (chartDifferential u x))) *
          conj (chartWirtingerZ (chartComplexGradient u) x) -
        ((pChartScalarDrift p A u x /
          (pChartPrincipal p (A x) (chartDifferential u x) 0 0 +
            pChartPrincipal p (A x) (chartDifferential u x) 1 1) : ℝ) : ℂ) at hb
    simpa only [pChartScalarDrift, hvEq, hZ, hB, μ, B, d₀] using hb
  have h₀ : ‖μ‖ + ‖conj μ‖ ≤ k := hBnd.1
  have h₁ : |d₀| ≤ d * ‖WithLp.ofLp a‖ := hBnd.2
  calc
    ‖chartDerivativeBarZ T‖ ≤
        (‖μ‖ + ‖conj μ‖) * ‖chartDerivativeZ T‖ + |d₀| := by
      rw [hEq]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, add_mul]
      gcongr
      exact (norm_add_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_conj])
    _ ≤ k * ‖chartDerivativeZ T‖ + d * ‖a‖ := by
      gcongr
      exact h₁.trans (mul_le_mul_of_nonneg_left (weakChartCoordinateNorm_le a) hd)
    _ = _ := by rw [conjugateChartIso.norm_map]

end PLaplaceGenus

#print axioms PLaplaceGenus.chartGradientJet_beltrami_bound_of_fluxTrace_zero
