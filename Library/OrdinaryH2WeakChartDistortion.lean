import WeakHessianWirtingerReadout
import ChartBeltramiCriticalExtension
import WeightedChartPFluxRegularity
import WeightedChartBeltramiBounds
import ChartWeakDivergenceStrong

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex Matrix
open scoped ENNReal ContDiff Gradient InnerProductSpace Distributions ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem restrict_chart_flux_test {U V : Opens E} (hUV : U ≤ V) {J : E → E}
    (hweak : ∀ φ : 𝓓(V, ℝ), ∫ x in (V : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0)
    (φ : 𝓓(U, ℝ)) : ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0 := by
  let φ' : 𝓓(V, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUV⟩
  let f x := fderiv ℝ (φ : E → ℝ) x (J x)
  have h0 x (hx : x ∉ (U : Set E)) : f x = 0 := by
    unfold f
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (φ.tsupport_subset hs)), zero_apply]
  have hh := hweak φ'
  change (∫ x in (V : Set E), f x) = 0 at hh
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => h0 x (fun h => hx (hUV h)))] at hh
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h0).trans hh

set_option maxHeartbeats 7000000 in
/-- The ordinary H² jet of a weighted p-solution obeys the uniform
weak gradient distortion inequality up to the edge of the chart patch.
The compact coefficient set can cross the flat face. -/
theorem exists_ordinaryH2_chart_distortion
    {p : ℝ} (hp : 1 < p) {U : Opens E} (w : Wkp Vol U 2 2)
    {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKn : K.Nonempty)
    (hUK : (U : Set E) ⊆ K) (hKO : K ⊆ O)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A O) (hpos : ∀ x ∈ K, (A x).PosDef)
    {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (hv₂ : ContDiffOn ℝ 2 v {x | x ∈ (U : Set E) ∧ chartDifferential v x ≠ 0})
    (hval : (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] v)
    (hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient (Wkp.firstOrder 1 w) x)))) = 0) :
    ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧
      ∀ᵐ x ∂(Vol).restrict (U : Set E),
        ‖chartDerivativeBarZ (Wkp.iteratedGradient 1 w x)‖ ≤
          k * ‖chartDerivativeZ (Wkp.iteratedGradient 1 w x)‖ +
            d * ‖conjugateChartIso (W1p.gradient (Wkp.firstOrder 1 w) x)‖ := by
  let f := chartComplexGradient v
  let P : Set E := {x | x ∈ (U : Set E) ∧ chartDifferential v x ≠ 0}
  have hfC : ContinuousOn f U := continuousOn_chartComplexGradient_of_contDiffOn_one U.isOpen hv
  have hoP : IsOpen P := by
    rw [show P = (U : Set E) ∩ f ⁻¹' ({0} : Set ℂ)ᶜ by
      ext x; simp [P, f, chartComplexGradient_eq_zero_iff]]
    exact hfC.isOpen_inter_preimage U.isOpen isOpen_compl_singleton
  let V : Opens E := ⟨P, hoP⟩
  have hVU : V ≤ U := fun _ hx => hx.1
  have hPK : P ⊆ K := fun _ hx => hUK hx.1
  have hPO : P ⊆ O := hPK.trans hKO
  have hC (i : Fin 2) : ContinuousOn (fun x => fderiv ℝ A x (e i)) K :=
    ((hA.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const).mono hKO
  obtain ⟨k, d, hk, hk₁, hd, hB⟩ := exists_uniform_weightedChartBeltrami_bounds hp hK hKn
    (hA.continuousOn.mono hKO) hpos hC
  have hGrad := W1p.gradient_ae_eq_of_contDiffOn (Wkp.firstOrder 1 w) hv
    (show (W1p.value (Wkp.firstOrder 1 w) : E → ℝ) =ᵐ[_] v by rw [Wkp.value_firstOrder]; exact hval)
  have hDiff (x : E) : WithLp.ofLp (∇ v x) = chartDifferential v x := by
    funext j
    change (∇ v x) j = fderiv ℝ v x (e j)
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm, EuclideanSpace.basisFun_inner]
  let J := fun x => WithLp.toLp 2 (pChartFlux p (A x) (chartDifferential v x))
  have hJ : ContDiffOn ℝ 1 J P := contDiffOn_pChartFlux_chartDifferential hoP (hA.mono hPO)
    (fun x hx => hpos x (hPK hx)) hv₂ (fun _ hx => hx.2)
  have hD := continuousOn_coordinateDivergence_of_contDiffOn hoP hJ
  have hdiv := coordinateDivergence_eq_zero_of_smooth_tests hoP (hJ.differentiableOn one_ne_zero) hD
    (fun φ hφ hφK hφP => by
      let ψ : 𝓓(V, ℝ) := ⟨φ, hφ, hφK, hφP⟩
      refine (integral_congr_ae ?_).trans (restrict_chart_flux_test hVU hweak ψ)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU hGrad] with x hx
      dsimp only [J]
      rw [hx, hDiff]
      rfl)
  have hI (x : E) (hx : x ∈ P) :
      ‖chartWirtingerBarZ f x‖ ≤ k * ‖chartWirtingerZ f x‖ + d * ‖f x‖ := by
    let B := pChartPrincipal p (A x) (chartDifferential v x)
    let μ := gradientBeltramiCoeff B
    let S := (pChartScalarDrift p A v x / (B 0 0 + B 1 1) : ℝ)
    let z := chartWirtingerZ f x
    have hF (i : Fin 2) : DifferentiableAt ℝ (fun q => pChartFlux p (A q) (chartDifferential v q) i) x :=
      (((contDiffOn_piLp (2 : ℝ≥0∞)).mp hJ i).contDiffAt (hoP.mem_nhds hx)).differentiableAt one_ne_zero
    have hEq := (weightedChart_complexGradientBeltrami_of_flux_divergence_zero hp
      (((hA.contDiffAt (hO.mem_nhds (hPO hx)))).differentiableAt one_ne_zero) (hpos x (hPK hx))
      (hv₂.contDiffAt (hoP.mem_nhds hx)) hx.2 hF (hdiv x hx)).2
    have hS : |S| ≤ d * ‖chartDifferential v x‖ := (hB x (hPK hx) _ hx.2).2
    have hμ : ‖μ‖ + ‖conj μ‖ ≤ k := (hB x (hPK hx) _ hx.2).1
    rw [show chartWirtingerBarZ f x = μ * z + conj μ * conj z - (S : ℂ) from hEq]
    calc
      ‖μ * z + conj μ * conj z - (S : ℂ)‖ ≤ (‖μ * z‖ + ‖conj μ * conj z‖) + ‖(S : ℂ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = (‖μ‖ + ‖conj μ‖) * ‖z‖ + |S| := by
        simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, add_mul]
      _ ≤ k * ‖z‖ + d * ‖f x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hμ (norm_nonneg _))
          (hS.trans (mul_le_mul_of_nonneg_left (norm_chartDifferential_le_norm_chartComplexGradient v x) hd))
  obtain ⟨a, b, hab, hz, hbar⟩ := exists_weakChartWirtinger_of_H2 w
  have hf : weakChartComplexField a b =ᵐ[(Vol).restrict (U : Set E)] f := by
    filter_upwards [hab, hGrad] with x hx hy
    rw [hx, hy]
    exact (chartComplexGradient_eq_conjugateChartIso_gradient v x).symm
  obtain ⟨hZV, hBV⟩ := ae_weakChartWirtinger_eq_chartWirtinger_on_contDiff hVU a b
    (contDiffOn_chartComplexGradient hoP hv₂) (ae_restrict_of_ae_restrict_of_subset hVU hf)
  have hOff : ∀ᵐ x ∂(Vol), x ∈ P →
      weakChartWirtingerZ a b x = chartWirtingerZ f x ∧ weakChartWirtingerBarZ a b x = chartWirtingerBarZ f x :=
    (ae_restrict_iff' hoP.measurableSet).1 (hZV.and hBV)
  refine ⟨k, d, hk, hk₁, hd, ?_⟩
  filter_upwards [hz, hbar, hab, hf, ae_restrict_of_ae hOff, weakChartWirtinger_ae_zero_on_zero a b,
    ae_restrict_mem (μ := Vol) U.isOpen.measurableSet] with x hxZ hxB hxAB hfx hOffx hZero hxU
  rw [← hxZ, ← hxB, ← hxAB]
  by_cases hxF : weakChartComplexField a b x = 0
  · rw [(hZero hxF).1, (hZero hxF).2, hxF, norm_zero, mul_zero, mul_zero, add_zero]
  · have hfne : chartComplexGradient v x ≠ 0 := by
      change f x ≠ 0
      rwa [← hfx]
    have hxP : x ∈ P := ⟨hxU, (chartComplexGradient_eq_zero_iff v x).not.mp hfne⟩
    rw [(hOffx hxP).1, (hOffx hxP).2, hfx]
    exact hI x hxP

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_ordinaryH2_chart_distortion
