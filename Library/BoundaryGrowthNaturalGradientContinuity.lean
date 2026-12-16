import BoundaryInhomogeneousBeltramiContinuity
import WeakNaturalGradientContinuity

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped ENNReal NNReal Topology ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E

local notation "Vol" => (volume : Measure E)
local notation "CVol" => (volume : Measure ℂ)

set_option maxHeartbeats 3000000 in
/-- Continuity of a conjugated planar weak jet under an additive-growth
Beltrami inequality, in the original Euclidean chart. -/
theorem exists_continuous_ae_eq_of_weakNaturalGradient_growth_beltrami
    {Ω : Opens E} {N : E → E} {D : E → M}
    (h : HasWeakFDerivOn Vol Ω N D) (hN : MemLp N 2 ((Vol).restrict (Ω : Set E)))
    (hD : MemLp D 2 ((Vol).restrict (Ω : Set E))) {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hd : 0 ≤ d) (hI : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * (1 + ‖conjugateChartIso (N x)‖))
    {x : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall x r ⊆ Ω) :
    ∃ N' : E → E, Continuous N' ∧ N =ᵐ[(Vol).restrict (ball x (r / 2))] N' := by
  let c := chartComplexIso x
  let O := chartComplexOpens Ω
  let ν := (CVol).restrict (O : Set ℂ)
  let f := conjugateChartIso ∘ N ∘ chartComplexIso.symm
  let a := chartDerivativeZ ∘ D ∘ chartComplexIso.symm
  let b := chartDerivativeBarZ ∘ D ∘ chartComplexIso.symm
  let J := conjugateChartDerivative ∘ D ∘ chartComplexIso.symm
  let U : Opens E := ⟨ball x (r / 2), isOpen_ball⟩
  have hK : closedBall c r ⊆ O := by
    intro z hz
    apply hBall
    rw [mem_closedBall] at hz ⊢
    exact (by simpa only [← chartComplexIso.dist_map, LinearIsometryEquiv.apply_symm_apply] using hz)
  obtain ⟨hf, ha, hb, hJ⟩ := memLp_two_chartComplex_gradient_jet hN hD
  have hW := hasWeakFDerivOn_conjugateChartIso h
  have hLpLoc {F : Type} [NormedAddCommGroup F] {g : ℂ → F} (hg : MemLp g 2 ν) :
      MemLpLoc 2 (O : Set ℂ) g := memLpLoc_iff.2 fun K hKO _ =>
    hg.mono_measure (Measure.restrict_mono_set _ hKO)
  have hfLoc : MemWkpLoc 2 (O : Set ℂ) 1 f := by
    refine memWkpLoc_succ_iff_of_isOpen.2 ⟨hLpLoc hf, J, ?_, hLpLoc hJ⟩
    refine hW.congr_ae_deriv (Eventually.of_forall fun z => ?_)
    exact (conjugateChartDerivative_eq (D (chartComplexIso.symm z))).symm
  have hk' : (⟨k, hk⟩ : ℝ≥0) < 1 := hk₁
  have hI' : ∀ᵐ z ∂ν, ‖b z‖ ≤ k * ‖a z‖ + d * (1 + ‖f z‖) :=
    (measurePreserving_chartComplexIso_symm Ω).quasiMeasurePreserving.ae hI
  obtain ⟨q, _, _, S, hS, hsEq, _⟩ := exists_local_continuous_of_weakBeltrami_growth_inequality
    hr hK hfLoc (hLpLoc hb) hW hk' hd
    hf.aestronglyMeasurable ha.aestronglyMeasurable hb.aestronglyMeasurable hI'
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

#print axioms PLaplaceGenus.exists_continuous_ae_eq_of_weakNaturalGradient_growth_beltrami
