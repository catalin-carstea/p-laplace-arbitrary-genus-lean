import WeakWeightedPChartInteriorC3
import WeakWeightedPChartInteriorC1

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal Topology ContDiff Distributions Gradient Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
private abbrev M := E →L[ℝ] E
local notation "Vol" => (volume : Measure E)

theorem exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A Ω)
    (hpos : ∀ x ∈ Ω, (A x).PosDef) (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ Ω) :
    let V := ball z (r / 32)
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v V ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict V] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict V] ∇ v ∧
      ContDiffOn ℝ 3 v (V ∩ {x | ∇ v x ≠ 0}) := by
  intro V
  let W : Opens E := ⟨V, isOpen_ball⟩
  have hWΩ : W ≤ Ω := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith : r / 32 ≤ r)).trans hBall)
  obtain ⟨v, hv, hvEq, hgrad, D, k, d, hk, hk₁, hd, hD, hN, hDLp, hI⟩ :=
    exists_contDiffOn_one_and_weakNaturalGradient_jet_of_weak_weightedPChartFlux hp
      (hA.of_le (by norm_num)) hpos u hweak hr hBall
  have hweak_v (φ : 𝓓(W, ℝ)) : (∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ v x))))) = 0 := by
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hWΩ⟩
    let F := fun x => fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x))))
    have hF (x : E) (hx : x ∉ (W : Set E)) : F x = 0 := by
      unfold F
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    have h := hweak ψ
    change (∫ x in (Ω : Set E), F x) = 0 at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun hh => hx (hWΩ hh)))] at h
    refine (integral_congr_ae ?_).trans ((setIntegral_eq_integral_of_forall_compl_eq_zero hF).trans h)
    filter_upwards [hgrad] with x hx
    unfold F
    rw [hx]
  let S := V ∩ {x | ∇ v x ≠ 0}
  have hGradC : ContinuousOn (∇ v) V :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen W.isOpen le_rfl)
  have hS : IsOpen S := hGradC.isOpen_inter_preimage W.isOpen isOpen_compl_singleton
  refine ⟨v, hv, hvEq, hgrad, fun x hx => ?_⟩
  obtain ⟨ρ, hρ, hρS⟩ := nhds_basis_closedBall.mem_iff.mp (hS.mem_nhds hx)
  have hρW : closedBall x ρ ⊆ W := hρS.trans inter_subset_left
  have hρNZ : ∀ y ∈ closedBall x (ρ / 4), ∇ v y ≠ 0 := fun y hy =>
    (hρS (closedBall_subset_closedBall (by linarith) hy)).2
  have hC3 := contDiffOn_three_of_weak_weighted_pChartFlux_offCritical
    (by linarith : 1 < p) (hA.mono hWΩ) (fun y hy => hpos y (hWΩ hy)) hv hweak_v
    hk hk₁ hd hD hN hDLp hI hρ hρW hρNZ
  exact (hC3.contDiffAt (ball_mem_nhds x (by linarith))).contDiffWithinAt

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux
