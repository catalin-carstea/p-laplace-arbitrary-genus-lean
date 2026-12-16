import BoundaryChartPairGrowthContinuity
import BoundaryNaturalDistortionComplex

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal InnerProductSpace ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem conjugateChartIso_boundaryPair (a b : ℝ) :
    conjugateChartIso (boundaryPairToChart a b) = Complex.mk a (-b) := by
  rw [conjugateChartIso_apply]
  rfl

set_option maxHeartbeats 1000000 in
private theorem boundaryPairChartDerivative {Ω : Opens E} (U V : W1p Vol Ω 2) (x : E) :
    let D := boundaryPairToChartL.comp ((innerSL ℝ (W1p.gradient U x)).prod (innerSL ℝ (W1p.gradient V x)))
    (chartDerivativeZ D, chartDerivativeBarZ D) =
      boundaryNaturalWirtinger (chartToNormalPlane (W1p.gradient U x)) (chartToNormalPlane (W1p.gradient V x)) := by
  intro D
  have h i : conjugateChartIso (D (e i)) =
      Complex.mk (W1p.gradient U x i) (-(W1p.gradient V x i)) := by
    have h₀ (w : E) : inner ℝ w (e i) = w i := by
      rw [real_inner_comm, EuclideanSpace.basisFun_inner]
    change conjugateChartIso (boundaryPairToChart (inner ℝ (W1p.gradient U x) (e i))
      (inner ℝ (W1p.gradient V x) (e i))) = _
    rw [conjugateChartIso_boundaryPair, h₀, h₀]
  unfold chartDerivativeZ chartDerivativeBarZ boundaryNaturalWirtinger
  rw [h 0, h 1]
  rfl

set_option maxHeartbeats 2000000 in
/-- A reflected chart pair with signed distortion has a continuous vector
representative on a smaller full ball crossing the original flat face. -/
theorem exists_continuous_boundaryChartPair_of_distortion
    {Ω : Opens E} (U V : W1p Vol Ω 2) {x : E} {r K C : ℝ}
    (hr : 0 < r) (hBall : closedBall x r ⊆ Ω) (hK : 0 < K) (hC : 0 ≤ C)
    (hI : ∀ᵐ z ∂(Vol).restrict (Ω : Set E),
      boundaryNaturalDistortion K C (W1p.value U z) (W1p.value V z)
        (chartToNormalPlane (W1p.gradient U z)) (chartToNormalPlane (W1p.gradient V z))) :
    ∃ N : E → E, Continuous N ∧
      (fun z => boundaryPairToChart (W1p.value U z) (W1p.value V z)) =ᵐ[(Vol).restrict (ball x (r / 2))] N := by
  obtain ⟨hD, hN₂, hD₂⟩ := boundaryPair_hasWeakFDerivOn U V
  obtain ⟨k, d, hk, hk', hd, hdist⟩ := exists_boundaryNaturalDistortion_wirtinger_bound hK hC
  refine exists_continuous_ae_eq_of_weakNaturalGradient_growth_beltrami hD hN₂ hD₂ hk hk' hd ?_ hr hBall
  filter_upwards [hI] with z hz
  have hPart := boundaryPairChartDerivative U V z
  have hZ := congrArg Prod.fst hPart
  have hBar := congrArg Prod.snd hPart
  dsimp only at hZ hBar
  rw [hZ, hBar, conjugateChartIso_boundaryPair]
  exact hdist _ _ _ _ hz

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_continuous_boundaryChartPair_of_distortion
