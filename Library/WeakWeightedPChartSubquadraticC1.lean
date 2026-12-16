import PChartWeakDualStream
import WeakWeightedPChartInteriorC1

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal NNReal Topology ContDiff Distributions Gradient Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
local notation "Vol" => (volume : Measure E)

theorem weakChartQuarterTurn_square (v : E) :
    weakChartQuarterTurn (weakChartQuarterTurn v) = -v := by
  apply WithLp.ofLp_injective 2
  rw [weakChartQuarterTurn_eq_mulVec, weakChartQuarterTurn_eq_mulVec]
  simp only [pChartQuarterTurnMatrix_mulVec]
  funext i
  fin_cases i <;> simp

/-- The pointwise weighted chart current is continuous including the
zero-gradient locus for every p>1 and positive metric. -/
theorem continuousOn_weightedPChartFlux_comp {p : ℝ} (hp : 1 < p)
    {S : Set E} {A : E → Mat₂} {a : E → E}
    (hA : ContinuousOn A S) (hpos : ∀ x ∈ S, (A x).PosDef) (ha : ContinuousOn a S) :
    ContinuousOn (fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (a x)))) S := by
  let L := pChartFluxFactor ∘ A
  have hLC : ContinuousOn L S := (contDiffOn_pChartFluxFactor (n := 1)).continuousOn.comp hA
    (fun x hx => ⟨(hpos x hx).diag_pos, (hpos x hx).det_pos⟩)
  have hR : ContinuousOn (fun x => radialGradientPower (p - 2) (L x (a x))) S :=
    (continuous_radialGradientPower (by linarith : -1 < p - 2)).comp_continuousOn (hLC.clm_apply ha)
  have hLAdj : ContinuousOn (fun x => (L x).adjoint) S :=
    ContinuousLinearMap.adjoint.continuous.comp_continuousOn hLC
  exact (hLAdj.clm_apply hR).congr fun x hx =>
    (factoredGradientFlux_pChartFluxFactor p (hpos x hx) (a x)).symm

set_option maxHeartbeats 9500000 in
/-- Interior C¹ regularity in the singular range follows from the
superquadratic dual stream and the pointwise conjugate flux identity.
The resulting ordinary potential and gradient are the actual Sobolev
ones, also across the critical set. -/
theorem exists_contDiffOn_one_of_weak_weightedPChartFlux_subquadratic
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let V := ball z (r / 512)
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict V] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict V] ∇ v := by
  intro V
  let O : Opens E := ⟨V, isOpen_ball⟩
  let U : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
  let q := p / (p - 1)
  let B := pChartDualMatrix ∘ A
  have hq : 2 < q := (lt_div_iff₀ (sub_pos.mpr hp)).2 (by linarith)
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  obtain ⟨v, hweak_v, hvFlux⟩ := exists_weak_pChart_dual_stream hp hA hpos u hweak hr hBall
  have hUΩ : U ≤ Ω := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith : r / 8 ≤ r)).trans hBall)
  have hOU : O ≤ U := ball_subset_ball (by linarith)
  have hBU : closedBall z (r / 16) ⊆ U := closedBall_subset_ball (by linarith)
  have hB : ContDiffOn ℝ 1 B U := (contDiffOn_pChartDualMatrix_comp hA
    (fun x hx => (hpos x hx).det_pos.ne')).mono hUΩ
  have hBpos (x : E) (hx : x ∈ U) : (B x).PosDef := pChartDualMatrix_posDef (hpos x (hUΩ hx))
  have hreg := exists_contDiffOn_one_of_weak_weightedPChartFlux hq.le hB hBpos v hweak_v
    (by linarith : 0 < r / 16) hBU
  dsimp only at hreg
  rw [show r / 16 / 32 = r / 512 by ring] at hreg
  obtain ⟨w, hwc, _, hwgrad⟩ := hreg
  let J := fun x => WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (∇ w x)))
  let a₀ := fun x => -weakChartQuarterTurn (J x)
  have hwC : ContinuousOn (∇ w) V := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hwc.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hJc : ContinuousOn J V := continuousOn_weightedPChartFlux_comp (by linarith : 1 < q)
    (hB.continuousOn.mono hOU) (fun x hx => hBpos x (hOU hx)) hwC
  have ha₀ : ContinuousOn a₀ V := (weakChartQuarterTurn.continuous.comp_continuousOn hJc).neg
  have hEq : (W1p.gradient u : E → E) =ᵐ[(Vol).restrict V] a₀ := by
    filter_upwards [ae_mono (Measure.restrict_mono_set Vol hOU) hvFlux, hwgrad] with x hx hgrad
    change _ = -weakChartQuarterTurn (J x)
    change WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (W1p.gradient v x))) = weakChartQuarterTurn (W1p.gradient u x) at hx
    rw [hgrad] at hx
    change J x = weakChartQuarterTurn (W1p.gradient u x) at hx
    rw [hx, weakChartQuarterTurn_square, neg_neg]
  have hOrd : HasWeakFDerivOn Vol O (W1p.value u) (fun x => innerSL ℝ (a₀ x)) :=
    ((W1p.hasWeakFDerivOn u).mono (hOU.trans hUΩ)).congr_ae_deriv
      (hEq.mono fun x hx => congrArg (innerSL ℝ) hx)
  obtain ⟨f, hf, hfV, hfD⟩ := hOrd.exists_contDiffOn_one_ae_eq
    ((innerSL ℝ).continuous.comp_continuousOn ha₀)
  refine ⟨f, hf, hfV, ?_⟩
  filter_upwards [hEq, ae_restrict_mem (μ := Vol) (isOpen_ball.measurableSet : MeasurableSet V)]
    with x hx hxV
  rw [hx, gradient, (hfD x hxV).fderiv]
  exact ((InnerProductSpace.toDual ℝ E).symm_apply_apply (a₀ x)).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_one_of_weak_weightedPChartFlux_subquadratic
