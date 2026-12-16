import RadialChartDerivative
import WeightedChartBeltramiBounds
import WeightedChartPFluxRegularity
import ChartWeakDivergenceStrong
import RadialGradientSmoothness

open Filter Set Function MeasureTheory TopologicalSpace Complex Matrix TauCeti
open scoped ENNReal ContDiff ComplexConjugate InnerProductSpace Gradient Distributions Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev M := E →L[ℝ] E

/-- Uniform ellipticity of the planar first-order inequality controls the
first coordinate derivative by the second coordinate derivative and the drift. -/
theorem normal_chart_derivative_le_of_beltrami {D : M} {k d r : ℝ}
    (hk : 0 ≤ k) (hk₁ : k < 1)
    (h : ‖chartDerivativeBarZ D‖ ≤ k * ‖chartDerivativeZ D‖ + d * r) :
    ‖D (e 0)‖ ≤ ((1 + k) * ‖D (e 1)‖ + 2 * d * r) / (1 - k) := by
  have hz : ‖chartDerivativeZ D‖ ≤ (‖D (e 0)‖ + ‖D (e 1)‖) / 2 := by
    rw [chartDerivativeZ, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [norm_mul, Complex.norm_I, one_mul, conjugateChartIso.norm_map] using
      norm_sub_le (conjugateChartIso (D (e 0))) (Complex.I * conjugateChartIso (D (e 1)))
  have ha : conjugateChartIso (D (e 0)) = chartDerivativeZ D + chartDerivativeBarZ D := by
    simp only [chartDerivativeZ, chartDerivativeBarZ]
    ring
  have hn : ‖D (e 0)‖ ≤ ‖chartDerivativeZ D‖ + ‖chartDerivativeBarZ D‖ := by
    rw [← conjugateChartIso.norm_map (D (e 0)), ha]
    exact norm_add_le _ _
  apply (le_div_iff₀ (sub_pos.mpr hk₁)).2
  nlinarith [mul_le_mul_of_nonneg_left hz hk]

private theorem chartDifferential_eq_gradient_coords (u : E → ℝ) (x : E) :
    chartDifferential u x = WithLp.ofLp (∇ u x) := by
  funext i
  change fderiv ℝ u x (e i) = _
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
    real_inner_comm, EuclideanSpace.basisFun_inner]

private theorem chartWirtinger_gradient_eq {u : E → ℝ} {x : E}
    (hG : DifferentiableAt ℝ (∇ u) x) :
    chartWirtingerZ (chartComplexGradient u) x = chartDerivativeZ (fderiv ℝ (∇ u) x) ∧
    chartWirtingerBarZ (chartComplexGradient u) x = chartDerivativeBarZ (fderiv ℝ (∇ u) x) := by
  have hF : fderiv ℝ (chartComplexGradient u) x =
      conjugateChartIso.toContinuousLinearMap.comp (fderiv ℝ (∇ u) x) := by
    rw [show chartComplexGradient u = conjugateChartIso ∘ (∇ u) from
      funext (chartComplexGradient_eq_conjugateChartIso_gradient u)]
    exact (conjugateChartIso.toContinuousLinearMap.hasFDerivAt.comp x hG.hasFDerivAt).fderiv
  constructor
  · rw [chartWirtingerZ, hF]
    rfl
  · rw [chartWirtingerBarZ, hF]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- On a noncritical patch of the actual smooth representative, the original
weighted weak equation bounds the normal derivative of its natural gradient
uniformly by its tangential derivative and its value. -/
theorem exists_normal_naturalGradient_bound_of_weighted_weakFlux
    {p : ℝ} (hp : 2 ≤ p) {S W : Opens E} {K : Set E}
    (hK : IsCompact K) (hKn : K.Nonempty) (hSK : (S : Set E) ⊆ K) (hKW : K ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u S) (hn : ∀ x ∈ S, ∇ u x ≠ 0)
    (hweak : ∀ φ : 𝓓(S, ℝ), ∫ x in (S : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ u x)))) = 0) :
    let N := radialGradientPower ((p - 2) / 2) ∘ (∇ u)
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ x ∈ S,
      ‖fderiv ℝ N x (e 0)‖ ≤ C * ‖fderiv ℝ N x (e 1)‖ + B * ‖N x‖ := by
  intro N
  let s := (p - 2) / 2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have hSW : (S : Set E) ⊆ W := hSK.trans hKW
  let J := fun y => WithLp.toLp 2 (pChartFlux p (A y) (chartDifferential u y))
  have hnc (x : E) (hx : x ∈ S) : chartDifferential u x ≠ 0 := by
    rw [chartDifferential_eq_gradient_coords]
    exact fun h => hn x hx (WithLp.ofLp_injective 2 h)
  have hJ : ContDiffOn ℝ 1 J S :=
    contDiffOn_pChartFlux_chartDifferential S.isOpen (hA.mono hSW)
      (fun x hx => hpos x (hSW hx)) hu hnc
  have hdiv := coordinateDivergence_eq_zero_of_smooth_tests S.isOpen
    (hJ.differentiableOn one_ne_zero)
    (continuousOn_coordinateDivergence_of_contDiffOn S.isOpen hJ) ?_
  rotate_left
  · intro φ hφ hφc hφS
    let ψ : 𝓓(S, ℝ) := ⟨φ, hφ, hφc, hφS⟩
    have he : (ψ : E → ℝ) = φ := rfl
    simpa only [he, J, chartDifferential_eq_gradient_coords] using hweak ψ
  let dA := fun i : Fin 2 => fun x => fderiv ℝ A x (e i)
  have dAc (i : Fin 2) : ContinuousOn (dA i) K :=
    (ContinuousLinearMap.apply ℝ Mat₂ (e i)).continuous.comp_continuousOn
      ((hA.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).mono hKW)
  obtain ⟨k, d, hk, hk₁, hd, hBnd⟩ :=
    exists_uniform_weightedChartBeltrami_bounds (by linarith : 1 < p) hK hKn
      (hA.continuousOn.mono hKW) (fun x hx => hpos x (hKW hx)) dAc
  obtain ⟨κ, B, hκ, hκ₁, hB, hI⟩ := exists_radial_wirtinger_ellipticity_constants hs hk hk₁ hd
  have hκd : 0 < 1 - κ := sub_pos.mpr hκ₁
  refine ⟨(1 + κ) / (1 - κ), 2 * B / (1 - κ), by positivity, by positivity, ?_⟩
  intro x hx
  let a := ∇ u x
  let T := fderiv ℝ (∇ u) x
  let D := fderiv ℝ N x
  let P := pChartPrincipal p (A x) (chartDifferential u x)
  let μ := gradientBeltramiCoeff P
  let δ := pChartScalarDrift p A u x / (P 0 0 + P 1 1)
  have hG : DifferentiableAt ℝ (∇ u) x := by
    have hG₁ := (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen S.isOpen (m := 1) (by norm_num))
    exact (hG₁.contDiffAt (S.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hF (i : Fin 2) : DifferentiableAt ℝ
      (fun y => pChartFlux p (A y) (chartDifferential u y) i) x :=
    (((contDiffOn_piLp (2 : ℝ≥0∞)).mp hJ i).contDiffAt (S.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hBel := (weightedChart_complexGradientBeltrami_of_flux_divergence_zero
    (by linarith : 1 < p)
    ((hA.contDiffAt (W.isOpen.mem_nhds (hSW hx))).differentiableAt one_ne_zero)
    (hpos x (hSW hx)) (hu.contDiffAt (S.isOpen.mem_nhds hx))
    (hnc x hx) hF (hdiv x hx)).2
  obtain ⟨hz, hb⟩ := chartWirtinger_gradient_eq hG
  change chartWirtingerBarZ (chartComplexGradient u) x =
    μ * chartWirtingerZ (chartComplexGradient u) x +
      conj μ * conj (chartWirtingerZ (chartComplexGradient u) x) - (δ : ℂ) at hBel
  rw [hz, hb] at hBel
  have hBounds : ‖μ‖ + ‖conj μ‖ ≤ k ∧ |δ| ≤ d * ‖WithLp.ofLp a‖ := by
    dsimp only [μ, δ, P, pChartScalarDrift, a]
    simp only [chartDifferential_eq_gradient_coords]
    exact hBnd x (hSK hx) _ (by rw [← chartDifferential_eq_gradient_coords]; exact hnc x hx)
  have hcoord : ‖WithLp.ofLp a‖ ≤ ‖a‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun i => ?_
    rw [← EuclideanSpace.basisFun_inner]
    simpa using norm_inner_le_norm (𝕜 := ℝ) (e i) a
  have hT : ‖chartDerivativeBarZ T‖ ≤ k * ‖chartDerivativeZ T‖ + d * ‖conjugateChartIso a‖ := by
    change ‖chartDerivativeBarZ (fderiv ℝ (∇ u) x)‖ ≤ _
    rw [hBel, conjugateChartIso.norm_map]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hSum : ‖μ * chartDerivativeZ T + conj μ * conj (chartDerivativeZ T)‖ ≤
        (‖μ‖ + ‖conj μ‖) * ‖chartDerivativeZ T‖ :=
      (norm_add_le _ _).trans_eq (by simp only [norm_mul, Complex.norm_conj, add_mul])
    exact add_le_add (hSum.trans (mul_le_mul_of_nonneg_right hBounds.1 (norm_nonneg _)))
      (hBounds.2.trans (mul_le_mul_of_nonneg_left hcoord hd))
  have ha : a ≠ 0 := hn x hx
  have haz : conjugateChartIso a ≠ 0 := fun hz => ha
    (conjugateChartIso.injective (hz.trans conjugateChartIso.map_zero.symm))
  have hD : (fderiv ℝ (radialGradientPower s) a).comp T = D :=
    (((contDiff_one_radialGradientPower hs).differentiable one_ne_zero a).hasFDerivAt.comp
      x hG.hasFDerivAt).fderiv.symm
  have hI₀ := hI (conjugateChartIso a) (chartDerivativeZ T) (chartDerivativeBarZ T) haz hT
  dsimp only at hI₀
  rw [← chartDerivativeZ_radial_comp s ha T, ← chartDerivativeBarZ_radial_comp s ha T, hD,
    ← conjugateChartIso_radialGradientPower, conjugateChartIso.norm_map] at hI₀
  have hFinal := normal_chart_derivative_le_of_beltrami hκ hκ₁ hI₀
  change ‖D (e 0)‖ ≤ ((1 + κ) * ‖D (e 1)‖ + 2 * B * ‖N x‖) / (1 - κ) at hFinal
  change ‖D (e 0)‖ ≤ (1 + κ) / (1 - κ) * ‖D (e 1)‖ + 2 * B / (1 - κ) * ‖N x‖
  convert hFinal using 1
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.normal_chart_derivative_le_of_beltrami
#print axioms PLaplaceGenus.exists_normal_naturalGradient_bound_of_weighted_weakFlux
