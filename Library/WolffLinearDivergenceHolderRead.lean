import WolffOffCriticalDifferentiatedTests
import LinearizedGradientSchauder
import LinearDivergenceSchauderStep

noncomputable section

set_option maxHeartbeats 2300000

open Filter Function Set MeasureTheory TopologicalSpace TauCeti TauCeti.PDE Matrix Metric
open scoped ContDiff Topology Distributions Gradient ENNReal NNReal InnerProductSpace Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "L" => E →L[ℝ] E
local notation "Vol" => (volume : Measure E)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

/-- A classical C¹ potential in the tested linear divergence equation
has a Hölder gradient on the smaller ball at the same representative. -/
theorem holderGradient_ball_of_linearDivergence
    {W : Opens E} {z : E} {r : ℝ} (hr : 0 < r) (hW : closedBall z (2 * r) ⊆ W)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {A : E → L} {lo hi : ℝ}
    (hEll : UniformlyEllipticOn (closedBall z (2 * r)) (linearDivergenceMatrix ∘ A) lo hi)
    (hA : ContDiffOn ℝ 1 A W) {G : E → E} (hG : ContDiffOn ℝ 1 G W)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (hTest : ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E),
      fderiv ℝ (φ : E → ℝ) x (A x (∇ u x) - G x) = 0) :
    ∃ K : ℝ≥0, HolderOnWith K α (∇ u) (ball z r) := by
  let Ω : Opens E := ⟨ball z (2 * r), isOpen_ball⟩
  let V : Opens E := ⟨ball z r, isOpen_ball⟩
  let a := linearDivergenceMatrix ∘ A
  have hΩW : Ω ≤ W := ball_subset_closedBall.trans hW
  have hVΩ : V ≤ Ω := ball_subset_ball (by linarith)
  have hTh : thickening r (V : Set E) ⊆ Ω := by
    change thickening r (ball z r) ⊆ ball z (2 * r)
    exact (thickening_ball z _ _).trans (ball_subset_ball (by linarith))
  have hSub : (V : Set E) ⊆ closedBall z (2 * r) := fun _ hx => ball_subset_closedBall (hVΩ hx)
  have hCompact := isCompact_closedBall z (2 * r)
  let B : L →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)) (innerSL ℝ))
  have hB : ContDiffOn ℝ 1 (fun x => matrixBilinearForm (a x)) W := by
    refine (B.contDiff.comp_contDiffOn hA).congr ?_
    intro x hx
    ext v w
    rw [matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM]
    rw [show a x = linearDivergenceMatrix (A x) from rfl, toEuclideanCLM_linearDivergenceMatrix]
    change ⟪v, A x w⟫_ℝ = ⟪A x w, v⟫_ℝ
    exact real_inner_comm _ _
  obtain ⟨kA, hkA⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hCompact W.isOpen hW hB
  obtain ⟨kG, hkG⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁.le hCompact W.isOpen hW hG
  have hg : ContinuousOn (∇ u) W := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hu.continuousOn_fderiv_of_isOpen W.isOpen le_rfl)
  have huLp : MemLp u 2 ((Vol).restrict Ω) :=
    (hu.continuousOn.mono hW).memLp_restrict_of_subset_isCompact hCompact
      Ω.isOpen.measurableSet ball_subset_closedBall _
  have hgLp : MemLp (∇ u) 2 ((Vol).restrict Ω) :=
    (hg.mono hW).memLp_restrict_of_subset_isCompact hCompact Ω.isOpen.measurableSet ball_subset_closedBall _
  obtain ⟨w, hw, hwGrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (hu.mono hΩW) huLp hgLp
  let F (x : E) := A x (∇ u x)
  have hL (φ : 𝓓(Ω, ℝ)) : (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (F x - G x)) = 0 := by
    let t : 𝓓(W, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩW⟩
    let H (x : E) := fderiv ℝ (φ : E → ℝ) x (F x - G x)
    have hZero (x : E) (hx : x ∉ (Ω : Set E)) : H x = 0 := by
      unfold H
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hZero).trans
      ((setIntegral_eq_integral_of_forall_compl_eq_zero (s := (W : Set E))
        (fun x hx => hZero x (fun h => hx (hΩW h)))).symm.trans (hTest t))
  have hFLp : MemLp F 2 ((Vol).restrict Ω) :=
    (((hA.continuousOn.clm_apply hg).mono hW).memLp_restrict_of_subset_isCompact hCompact
      Ω.isOpen.measurableSet ball_subset_closedBall _)
  have hGLp : MemLp G 2 ((Vol).restrict Ω) :=
    (hG.continuousOn.mono hW).memLp_restrict_of_subset_isCompact hCompact
      Ω.isOpen.measurableSet ball_subset_closedBall _
  have hEnergy (φ : 𝓓(Ω, ℝ)) :
      energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ (Vol) Ω 2 φ) =
        ∫ x in (Ω : Set E), ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ := by
    let ψ := W1p.ofTestFunctionₗ (Vol) Ω 2 φ
    have hψ : (W1p.gradient ψ : E → E) =ᵐ[(Vol).restrict Ω] ∇ (φ : E → ℝ) := by
      rw [show W1p.gradient ψ = _ from W1p.gradient_ofTestFunctionₗ φ]
      exact gradientTestFunctionLp_apply_ae (mu := Vol) 2 φ
    have hφ := (Lp.memLp (W1p.gradient ψ)).ae_eq hψ
    have hInt (g : E → E) (hg : MemLp g 2 ((Vol).restrict Ω)) :
        Integrable (fun x => ⟪g x, ∇ (φ : E → ℝ) x⟫_ℝ) ((Vol).restrict Ω) :=
      memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hg hφ)
    have hPair : energyFormH1 a 0 0 w ψ =
        ∫ x in (Ω : Set E), ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      apply integral_congr_ae
      filter_upwards [hwGrad, hψ] with x hx hxφ
      rw [hx, hxφ, matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM]
      rw [show a x = linearDivergenceMatrix (A x) from rfl, toEuclideanCLM_linearDivergenceMatrix,
        real_inner_comm]
    have hSplit : (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (F x - G x)) =
        (∫ x in (Ω : Set E), ⟪F x, ∇ (φ : E → ℝ) x⟫_ℝ) -
          ∫ x in (Ω : Set E), ⟪G x, ∇ (φ : E → ℝ) x⟫_ℝ := by
      rw [← integral_sub (hInt F hFLp) (hInt G hGLp)]
      apply integral_congr_ae
      filter_upwards with x
      rw [← inner_sub_left, real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    exact hPair.trans (sub_eq_zero.1 (hSplit.symm.trans (hL φ)))
  obtain ⟨v, hv, hval, _, K, hK⟩ := exists_contDiffOn_one_and_holderGradient_of_divergenceForm_holder
    hVΩ hr hTh hα hα₁ (hEll.mono_set hSub) (hkA.mono (hTh.trans ball_subset_closedBall))
      (hkG.mono (hTh.trans ball_subset_closedBall)) w hEnergy
  have hAEval : (W1p.value w : E → ℝ) =ᵐ[(Vol).restrict V] u :=
    ae_mono (Measure.restrict_mono_set Vol hVΩ) hw
  have hEq : EqOn u v V := Measure.eqOn_open_of_ae_eq
    (hAEval.symm.trans hval) V.isOpen
    (hu.continuousOn.mono (hVΩ.trans hΩW)) hv.continuousOn
  exact ⟨K, holderOnWith_congr_eqOn hK (fun x hx =>
    (hEq.eventuallyEq_of_mem (V.isOpen.mem_nhds hx)).gradient_eq)⟩

#print axioms holderGradient_ball_of_linearDivergence
end PLaplaceGenus.Wolff
