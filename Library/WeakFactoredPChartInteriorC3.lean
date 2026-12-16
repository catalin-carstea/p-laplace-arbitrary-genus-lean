import WeakFactoredPChartInteriorC2
import WeakQuasilinearSchauderC3

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 8000000 in
/-- The actual weak factored equation is C³ on the noncritical
subball, via the Hölder Hessian and differentiated Schauder bootstrap. -/
theorem contDiffOn_three_of_weak_factored_pChartFlux_offCritical
    {W : Opens E} {p : ℝ} (hp : 1 < p)
    {L : E → M} (hL : ContDiffOn ℝ 3 L W)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (hweak : ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (factoredGradientFlux (p - 2) (L x) (∇ u x)) = 0)
    {D : E → M} {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d)
    (hD : HasWeakFDerivOn Vol W (radialGradientPower ((p - 2) / 2) ∘ ∇ u) D)
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ ∇ u) 2 ((Vol).restrict (W : Set E)))
    (hDLp : MemLp D 2 ((Vol).restrict (W : Set E)))
    (hI : ∀ᵐ x ∂(Vol).restrict (W : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (radialGradientPower ((p - 2) / 2) (∇ u x))‖)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ W)
    (hNonzero : ∀ x ∈ closedBall z (r / 4), ∇ u x ≠ 0)
    {m : ℝ} (hm : 0 < m)
    (hLower : ∀ x ∈ closedBall z (r / 4), ∀ v : E, m * ‖v‖ ≤ ‖L x v‖) :
    ContDiffOn ℝ 3 u (ball z (r / 128)) := by
  obtain ⟨hu₂, α, C, hα, hα₁, hH⟩ :=
    contDiffOn_two_and_holder_gradientDerivative_of_weak_factored_pChartFlux_offCritical hp
      (hL.of_le (by norm_num)) hu hweak hk hk₁ hd hD hN hDLp hI hr hBall hNonzero hm hLower
  let W₂ : Opens E := ⟨ball z (r / 8), isOpen_ball⟩
  let K := closedBall z (r / 16)
  let Ω : Opens E := ⟨ball z (r / 32), isOpen_ball⟩
  let U : Opens E := ⟨ball z (r / 64), isOpen_ball⟩
  let V : Opens E := ⟨ball z (r / 128), isOpen_ball⟩
  let G := fun w : M × E => factoredGradientFlux (p - 2) w.1 w.2
  let S := {w : M × E | w.1 w.2 ≠ 0}
  have hW₂ : W₂ ≤ W := ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hBall)
  have hKW₂ : K ⊆ W₂ := closedBall_subset_ball (by linarith)
  have hWin : (W₂ : Set E) ⊆ closedBall z (r / 4) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hΩW : Ω ≤ W := (ball_subset_ball (by linarith : r / 32 ≤ r / 8)).trans hW₂
  have hS : IsOpen S := isOpen_ne_fun (continuous_fst.clm_apply continuous_snd) continuous_const
  have hMaps : MapsTo (fun x => (L x, ∇ u x)) W₂ S := by
    intro x hx
    change L x (∇ u x) ≠ 0
    apply norm_pos_iff.mp
    exact (mul_pos hm (norm_pos_iff.mpr (hNonzero x (hWin hx)))).trans_le (hLower x (hWin hx) _)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKn : K.Nonempty := ⟨z, mem_closedBall_self (by linarith)⟩
  have ha : ContinuousOn (∇ u) W₂ :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      ((hu.mono hW₂).continuousOn_fderiv_of_isOpen W₂.isOpen le_rfl)
  have hc := exists_factoredGradientFlux_fderiv_quadratic_lower_of_compact hK hKn
    (hL.continuousOn.mono (hKW₂.trans hW₂)) (ha.mono hKW₂) (by linarith : -1 < p - 2)
    (fun x hx => hMaps (hKW₂ hx)) hm (fun x hx => hLower x (hWin (hKW₂ hx)))
  have hLaw (φ : 𝓓(Ω, ℝ)) : (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (G (L x, ∇ u x))) = 0 := by
    let ψ : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩW⟩
    let g := fun x => fderiv ℝ (φ : E → ℝ) x (G (L x, ∇ u x))
    have hg (x : E) (hx : x ∉ (Ω : Set E)) : g x = 0 := by
      unfold g
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    have h := hweak ψ
    change (∫ x in (W : Set E), g x) = 0 at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x (fun hh => hx (hΩW hh)))] at h
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hg).trans h
  have hδ : thickening (r / 128) (V : Set E) ⊆ U := by
    exact (thickening_ball z _ _).trans (ball_subset_ball (by linarith))
  have hKΩ : closedBall z (r / 32) ⊆ interior K :=
    (closedBall_subset_ball (by linarith : r / 32 < r / 16)).trans ball_subset_interior_closedBall
  exact contDiffOn_three_of_weak_quasilinear_flux_of_holderHessian
    (ball_subset_ball (by linarith) : U ≤ Ω) (ball_subset_ball (by linarith) : V ≤ U)
    rfl rfl (by linarith) (by linarith) (by linarith) hδ hK hKW₂ hKΩ hα hα₁
    (hL.mono hW₂) hu₂ (hH.mono hKW₂) hS (contDiffOn_factoredGradientFlux_off_zero p) hMaps hc hLaw

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_three_of_weak_factored_pChartFlux_offCritical
