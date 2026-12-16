import WeakWeightedPChartActualOffCriticalC3
import DualPChartFluxOffCritical
import WeakWeightedPChartSubquadraticC1
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal Topology ContDiff Distributions Gradient InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 3000000 in
/-- Transfer off-critical C³ regularity from the actual conjugate
superquadratic Sobolev solution to the subquadratic potential. -/
theorem exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux_subquadratic
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let V : Opens E := ⟨ball z (r / 512), isOpen_ball⟩
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (V : Set E)] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (V : Set E)] ∇ v ∧
      ContDiffOn ℝ 3 v ((V : Set E) ∩ {x | ∇ v x ≠ 0}) := by
  intro V
  let U : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
  let q := p / (p - 1)
  let B := pChartDualMatrix ∘ A
  have hq : 2 < q := (lt_div_iff₀ (sub_pos.mpr hp)).2 (by linarith)
  let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  have hUΩ : U ≤ Ω := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith : r / 8 ≤ r)).trans hBall)
  have hVU : V ≤ U := ball_subset_ball (by linarith)
  have hBU : closedBall z (r / 16) ⊆ U := closedBall_subset_ball (by linarith)
  have hB : ContDiffOn ℝ 3 B U := (contDiffOn_pChartDualMatrix_comp hA
    (fun x hx => (hpos x hx).det_pos.ne')).mono hUΩ
  have hBpos (x : E) (hx : x ∈ U) : (B x).PosDef := pChartDualMatrix_posDef (hpos x (hUΩ hx))
  obtain ⟨v, hv, hval, hvgrad⟩ :=
    exists_contDiffOn_one_of_weak_weightedPChartFlux_subquadratic hp hp₂ (hA.of_le (by norm_num)) hpos u hweak hr hBall
  obtain ⟨w, hweak_w, hwFlux⟩ := exists_weak_pChart_dual_stream hp (hA.of_le (by norm_num)) hpos u hweak hr hBall
  have hW := exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux hq.le hB hBpos w hweak_w
    (by linarith : 0 < r / 16) hBU
  dsimp only at hW
  rw [show r / 16 / 32 = r / 512 by ring] at hW
  obtain ⟨w₀, hwc, _, hwgrad, hwC3⟩ := hW
  let J := fun x => WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (∇ w₀ x)))
  let J' := fun x => weakChartQuarterTurn (∇ v x)
  have hwGradC : ContinuousOn (∇ w₀) V := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hwc.continuousOn_fderiv_of_isOpen V.isOpen le_rfl)
  have hvGradC : ContinuousOn (∇ v) V := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hv.continuousOn_fderiv_of_isOpen V.isOpen le_rfl)
  have hJc : ContinuousOn J V := continuousOn_weightedPChartFlux_comp (by linarith : 1 < q)
    (hB.continuousOn.mono hVU) (fun x hx => hBpos x (hVU hx)) hwGradC
  have hJc' : ContinuousOn J' V := weakChartQuarterTurn.continuous.comp_continuousOn hvGradC
  have hEq : J' =ᵐ[(Vol).restrict (V : Set E)] J := by
    filter_upwards [ae_mono (Measure.restrict_mono_set Vol hVU) hwFlux, hwgrad, hvgrad] with x hx hxw hxv
    change WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (W1p.gradient w x))) = weakChartQuarterTurn (W1p.gradient u x) at hx
    rw [hxw, hxv] at hx
    exact hx.symm
  have hPoint : EqOn J' J V := Measure.eqOn_open_of_ae_eq hEq V.isOpen hJc' hJc
  have hDual := contDiffOn_succ_offCritical_of_dual_pChartFlux (n := (2 : ℕ∞ω)) (by simp) hVU
    (hB.of_le (by norm_num)) hBpos hv (hwC3.of_le (by norm_num)) hPoint
  exact ⟨v, hv, hval, hvgrad, hDual.of_le (by norm_num)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux_subquadratic
