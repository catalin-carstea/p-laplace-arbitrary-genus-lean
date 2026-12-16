import WeakWeightedPChartSubquadraticOffCriticalC3
import WolffTraceNonvanishingTransfer

noncomputable section

set_option maxHeartbeats 2000000

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ENNReal Topology ContDiff Distributions Gradient Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

/-- The literal C¹ representative becomes C³ on its open noncritical
set. The local Sobolev potential and its gradients are the given
representative's exact weak reads. -/
theorem contDiffOn_three_offCritical_of_weightedChartTests
    {p : ℝ} (hp : 1 < p)
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) = 0) :
    ContDiffOn ℝ 3 f ((Ω : Set E) ∩ {x | ∇ f x ≠ 0}) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le⟩
  intro z hz
  obtain ⟨r, hr, hBall⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hz.1)
  let W : Opens E := ⟨ball z r, isOpen_ball⟩
  have hW : W ≤ Ω := ball_subset_closedBall.trans hBall
  have hfg : ContinuousOn (∇ f) Ω := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  have hfLp : MemLp f (ENNReal.ofReal p) ((Vol).restrict W) :=
    (hf.continuousOn.mono hBall).memLp_restrict_of_subset_isCompact (isCompact_closedBall z r)
      W.isOpen.measurableSet ball_subset_closedBall _
  have hgLp : MemLp (∇ f) (ENNReal.ofReal p) ((Vol).restrict W) :=
    (hfg.mono hBall).memLp_restrict_of_subset_isCompact (isCompact_closedBall z r)
      W.isOpen.measurableSet ball_subset_closedBall _
  obtain ⟨w, hw, hwn⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (hf.mono hW) hfLp hgLp
  have hWeakW (φ : 𝓓(W, ℝ)) : ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient w x)))) = 0 := by
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hW⟩
    let F (x : E) := fderiv ℝ (φ : E → ℝ) x (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x))))
    have hF (x : E) (hx : x ∉ (W : Set E)) : F x = 0 := by
      unfold F
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    calc
      _ = ∫ x in (W : Set E), F x := by
        apply integral_congr_ae
        filter_upwards [hwn] with x he
        rw [he]
      _ = ∫ x, F x := setIntegral_eq_integral_of_forall_compl_eq_zero hF
      _ = ∫ x in (Ω : Set E), F x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun hh => hx (hW hh)))).symm
      _ = 0 := hWeak ψ
  have hSmall : closedBall z (r / 2) ⊆ W := closedBall_subset_ball (by linarith)
  have hLift : ∃ (V : Opens E) (v : E → ℝ), z ∈ V ∧ V ≤ W ∧
      ContDiffOn ℝ 1 v V ∧ W1p.value w =ᵐ[(Vol).restrict V] v ∧
      ContDiffOn ℝ 3 v ((V : Set E) ∩ {x | ∇ v x ≠ 0}) := by
    by_cases hp₂ : 2 ≤ p
    · obtain ⟨v, hv, hval, _, hC⟩ :=
        exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux
          hp₂ (hA.mono hW) (fun x hx => hPos x (hW hx)) w hWeakW (by linarith : 0 < r / 2) hSmall
      exact ⟨⟨ball z (r / 2 / 32), isOpen_ball⟩, v, mem_ball_self (by linarith),
        ball_subset_ball (by linarith), hv, hval, hC⟩
    · obtain ⟨v, hv, hval, _, hC⟩ :=
        exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux_subquadratic
          hp (lt_of_not_ge hp₂) (hA.mono hW) (fun x hx => hPos x (hW hx)) w hWeakW
            (by linarith : 0 < r / 2) hSmall
      exact ⟨⟨ball z (r / 2 / 512), isOpen_ball⟩, v, mem_ball_self (by linarith),
        ball_subset_ball (by linarith), hv, hval, hC⟩
  obtain ⟨V, v, hzV, hVW, hv, hval, hC⟩ := hLift
  have he : EqOn v f V := Measure.eqOn_open_of_ae_eq
    (hval.symm.trans (ae_mono (Measure.restrict_mono_set Vol hVW) hw)) V.isOpen hv.continuousOn
      (hf.continuousOn.mono (hVW.trans hW))
  have heLoc : v =ᶠ[nhds z] f := by
    filter_upwards [V.isOpen.mem_nhds hzV] with x hx
    exact he hx
  have hGradz : ∇ v z = ∇ f z := by
    unfold gradient
    rw [heLoc.fderiv_eq]
  have hvGrad : ContinuousOn (∇ v) V :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen V.isOpen le_rfl)
  have hNZOpen : IsOpen ((V : Set E) ∩ {x | ∇ v x ≠ 0}) :=
    hvGrad.isOpen_inter_preimage V.isOpen isOpen_compl_singleton
  have hzNZ : z ∈ (V : Set E) ∩ {x | ∇ v x ≠ 0} := by
    refine ⟨hzV, ?_⟩
    change ∇ v z ≠ 0
    rw [hGradz]
    exact hz.2
  exact (((hC z hzNZ).contDiffAt (hNZOpen.mem_nhds hzNZ)).congr_of_eventuallyEq
    heLoc.symm).contDiffWithinAt

#print axioms contDiffOn_three_offCritical_of_weightedChartTests
end PLaplaceGenus.Wolff
