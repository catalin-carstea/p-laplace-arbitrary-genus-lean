import WeakNaturalGradientComplexData
import NaturalGradientContinuousRepresentative

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped ENNReal NNReal Topology ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E

local notation "Vol" => (volume : Measure E)
local notation "CVol" => (volume : Measure ℂ)

/-- The measured equation is for the actual weak natural gradient,
conjugated in value and transported using the ordered chart coordinates. -/
theorem weakNaturalGradient_exists_complex_beltrami
    {Ω : Opens E} {N : E → E} {D : E → M}
    (h : HasWeakFDerivOn Vol Ω N D) (hN : MemLp N 2 ((Vol).restrict (Ω : Set E)))
    (hD : MemLp D 2 ((Vol).restrict (Ω : Set E))) {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hI : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (N x)‖) :
    let O := chartComplexOpens Ω
    let ν := (CVol).restrict (O : Set ℂ)
    let f := conjugateChartIso ∘ N ∘ chartComplexIso.symm
    let a := chartDerivativeZ ∘ D ∘ chartComplexIso.symm
    let b := chartDerivativeBarZ ∘ D ∘ chartComplexIso.symm
    MemWkpLoc 2 (O : Set ℂ) 1 f ∧ MemLpLoc 2 (O : Set ℂ) b ∧
    HasWeakFDerivOn CVol O f (fun z => wirtingerPartsCLM (a z) (b z)) ∧
    ∃ m γ : ℂ → ℂ, Measurable m ∧ Measurable γ ∧
      ∀ᵐ z ∂ν, ‖m z‖ ≤ k ∧ ‖γ z‖ ≤ d ∧ b z = m z * a z + γ z * f z := by
  intro O ν f a b
  obtain ⟨hf, ha, hb, hJ⟩ := memLp_two_chartComplex_gradient_jet hN hD
  have hCD := hasWeakFDerivOn_conjugateChartIso h
  have hLpLoc {F : Type} [NormedAddCommGroup F] {g : ℂ → F} (hg : MemLp g 2 ν) :
      MemLpLoc 2 (O : Set ℂ) g := memLpLoc_iff.2 fun K hK hKc =>
    hg.mono_measure (Measure.restrict_mono_set _ hK)
  refine ⟨memWkpLoc_succ_iff_of_isOpen.2 ⟨hLpLoc hf, ?_⟩, hLpLoc hb, hCD, ?_⟩
  · let J := conjugateChartDerivative ∘ D ∘ chartComplexIso.symm
    refine ⟨J, hCD.congr_ae_deriv (Eventually.of_forall fun z => ?_), hLpLoc hJ⟩
    exact (conjugateChartDerivative_eq (D (chartComplexIso.symm z))).symm
  · exact exists_measurable_beltrami_factors_of_ae_inequality hf.aestronglyMeasurable
      ha.aestronglyMeasurable hb.aestronglyMeasurable hk hd
      ((measurePreserving_chartComplexIso_symm Ω).quasiMeasurePreserving.ae hI)

set_option maxHeartbeats 6000000 in
/-- Interior continuity across the actual zero set of a weak
natural gradient with the Beltrami inequality. -/
theorem exists_continuous_ae_eq_of_weakNaturalGradient_beltrami
    {Ω : Opens E} {N : E → E} {D : E → M}
    (h : HasWeakFDerivOn Vol Ω N D) (hN : MemLp N 2 ((Vol).restrict (Ω : Set E)))
    (hD : MemLp D 2 ((Vol).restrict (Ω : Set E))) {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hd : 0 ≤ d) (hI : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (N x)‖)
    {x : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall x r ⊆ Ω) :
    ∃ N' : E → E, Continuous N' ∧ N =ᵐ[(Vol).restrict (ball x (r / 2))] N' := by
  let c := chartComplexIso x
  let U : Opens E := ⟨ball x (r / 2), isOpen_ball⟩
  have hK : closedBall c r ⊆ chartComplexOpens Ω := by
    intro z hz
    apply hBall
    rw [mem_closedBall] at hz ⊢
    exact (by simpa only [← chartComplexIso.dist_map, LinearIsometryEquiv.apply_symm_apply] using hz)
  obtain ⟨hf, hb, hW, m, γ, hm, hγ, hEq⟩ :=
    weakNaturalGradient_exists_complex_beltrami h hN hD hk hd hI
  have hk' : (⟨k, hk⟩ : ℝ≥0) < 1 := hk₁
  obtain ⟨q, _, _, S, hS, hsEq, _⟩ := exists_local_continuous_of_weakBeltrami_with_bounded_lower_term
    hr hK hf hb hW hk' hd hm.aestronglyMeasurable hγ.aestronglyMeasurable
    (hEq.mono fun _ hz => hz.1) (hEq.mono fun _ hz => hz.2.1) (hEq.mono fun _ hz => hz.2.2)
  let N' := conjugateChartIso.symm ∘ S ∘ chartComplexIso
  have hcb : (chartComplexOpens U : Set ℂ) = ball c (r / 2) := by
    ext z
    change chartComplexIso.symm z ∈ ball x (r / 2) ↔ z ∈ ball c (r / 2)
    rw [mem_ball, mem_ball, ← chartComplexIso.dist_map, LinearIsometryEquiv.apply_symm_apply]
  have hT : MeasurePreserving chartComplexIso.symm
      ((CVol).restrict (ball c (r / 2))) ((Vol).restrict (ball x (r / 2))) := by
    have hh := measurePreserving_chartComplexIso_symm U
    rw [hcb] at hh
    exact hh
  have hTi := hT.symm chartComplexIso.symm.toMeasurableEquiv
  refine ⟨N', conjugateChartIso.symm.continuous.comp (hS.comp chartComplexIso.continuous), ?_⟩
  filter_upwards [hTi.quasiMeasurePreserving.ae_eq_comp hsEq] with y hy
  apply conjugateChartIso.injective
  change _ = conjugateChartIso (conjugateChartIso.symm (S (chartComplexIso y)))
  rw [LinearIsometryEquiv.apply_symm_apply]
  change conjugateChartIso (N (chartComplexIso.symm (chartComplexIso y))) = S (chartComplexIso y) at hy
  simpa only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hy

end PLaplaceGenus

#print axioms PLaplaceGenus.weakNaturalGradient_exists_complex_beltrami
#print axioms PLaplaceGenus.exists_continuous_ae_eq_of_weakNaturalGradient_beltrami
