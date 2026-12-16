import PChartWeakStream
import PChartDualMatrixSmoothness
import WeightedPChartNaturalGradient

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal NNReal Topology ContDiff Distributions Gradient Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 8500000 in
/-- A genuine local weak p-solution has a Sobolev stream that solves
the exact rotated dual equation. Its dual current is the rotated
original gradient, including at zeros. -/
theorem exists_weak_pChart_dual_stream
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal (p / (p - 1)))]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω) (hpos : ∀ x ∈ Ω, (A x).PosDef)
    (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let U : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
    let q := p / (p - 1)
    let B := pChartDualMatrix ∘ A
    ∃ v : W1p Vol U (ENNReal.ofReal q),
      (∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (W1p.gradient v x)))) = 0) ∧
      (fun x => WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (W1p.gradient v x)))) =ᵐ[
        (Vol).restrict (U : Set E)] (fun x => weakChartQuarterTurn (W1p.gradient u x)) := by
  intro U q B
  let W : Opens E := ⟨ball z r, isOpen_ball⟩
  let K := closedBall z r
  let L := pChartFluxFactor ∘ A
  let a := (W1p.gradient u : E → E)
  let J := fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (a x)))
  have hWΩ : W ≤ Ω := ball_subset_closedBall.trans hBall
  have hCW : closedBall z (r / 2) ⊆ W := closedBall_subset_ball (by linarith)
  have hUΩ : U ≤ Ω := (ball_subset_ball (by linarith : r / 8 ≤ r)).trans hWΩ
  have hL : ContDiffOn ℝ 1 L Ω := contDiffOn_pChartFluxFactor.comp hA fun x hx =>
    ⟨(hpos x hx).diag_pos, (hpos x hx).det_pos⟩
  obtain ⟨m, M, hm, hM, hLM⟩ := exists_pChartFluxFactor_positive_bounds (isCompact_closedBall z r)
    ⟨z, mem_closedBall_self hr.le⟩ (hA.continuousOn.mono hBall) (fun x hx => hpos x (hBall hx))
  have hJ : MemLp J (ENNReal.ofReal q) ((Vol).restrict (W : Set E)) := by
    have hfm := memLp_factoredGradientFlux_of_le hp
      ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set _ hWΩ))
      ((hL.continuousOn.mono hWΩ).aestronglyMeasurable W.isOpen.measurableSet)
      hM (ae_restrict_of_forall_mem W.isOpen.measurableSet fun x hx => (hLM x (ball_subset_closedBall hx)).1)
    apply hfm.ae_eq
    filter_upwards [ae_restrict_mem (μ := Vol) W.isOpen.measurableSet] with x hx
    exact factoredGradientFlux_pChartFluxFactor p (hpos x (hWΩ hx)) (a x)
  have weak_restrict {O : Opens E} (hO : O ≤ Ω) (F : E → E)
      (hF : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (F x) = 0)
      (φ : 𝓓(O, ℝ)) : ∫ x in (O : Set E), fderiv ℝ (φ : E → ℝ) x (F x) = 0 := by
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hO⟩
    have hf (x : E) (hx : x ∉ (O : Set E)) : fderiv ℝ (φ : E → ℝ) x (F x) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    have hLocal := hF ψ
    change (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (F x)) = 0 at hLocal
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hf x (fun hh => hx (hO hh)))] at hLocal
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero hf]
  have hvExists := exists_W1p_gradient_quarterTurn_of_weakFlux ENNReal.ofReal_ne_top hJ
    (weak_restrict hWΩ J hweak) (by linarith : 0 < r / 2) hCW
  have hU_eq : (⟨ball z ((r / 2) / 4), isOpen_ball⟩ : Opens E) = U := by
    dsimp only [U]
    rw [show r / 2 / 4 = r / 8 by ring]
  dsimp only at hvExists
  rw [hU_eq] at hvExists
  obtain ⟨v, hv⟩ := hvExists
  let F := fun x => WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (W1p.gradient v x)))
  have hFlux : F =ᵐ[(Vol).restrict (U : Set E)] fun x => weakChartQuarterTurn (a x) := by
    filter_upwards [hv, ae_restrict_mem (μ := Vol) U.isOpen.measurableSet] with x hx hxU
    change WithLp.toLp 2 (pChartFlux q (B x) (WithLp.ofLp (W1p.gradient v x))) = _
    rw [hx, weakChartQuarterTurn_eq_mulVec]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, weakChartQuarterTurn_eq_mulVec]
    exact pChartFlux_dual_quarterTurn hp (hpos x (hUΩ hxU)) _
  refine ⟨v, ?_, hFlux⟩
  intro φ
  calc
    (∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x (F x)) =
        ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x (weakChartQuarterTurn (a x)) :=
      integral_congr_ae (hFlux.mono fun x hx => congrArg (fderiv ℝ (φ : E → ℝ) x) hx)
    _ = 0 := weak_restrict hUΩ (fun x => weakChartQuarterTurn (a x))
      (integral_weakChartQuarterTurn_gradient_test_eq_zero (W1p.hasWeakFDerivOn u)) φ

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weak_pChart_dual_stream
