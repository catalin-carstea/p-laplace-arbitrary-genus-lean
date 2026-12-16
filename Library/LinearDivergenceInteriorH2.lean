import HolderCompactComposition
import WolffUniformBallInteriorH2
import WolffWeakMixedEquation
import ChartStrongWeakDivergence
import TauCeti.Analysis.PDE.Ellipticity.Extension

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 7500000 in
/-- A weak linear equation with C¹ principal coefficients and a C¹
divergence datum has its exact W²,² lift on the smaller ball. -/
theorem exists_W2p_of_weak_linear_divergence_contDiffOn_one
    {W Ω V : Opens E} (hVΩ : V ≤ Ω) {x : E} {r R : ℝ}
    (hV : (V : Set E) = ball x r) (hΩ : (Ω : Set E) = ball x R)
    (hr : 0 ≤ r) (hrR : r < R)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (hKΩ : closedBall x R ⊆ interior K)
    {A : E → Mat} {lo hi : ℝ} (hell : UniformlyEllipticOn K A lo hi)
    (hA : ContDiffOn ℝ 1 A W) {G : E → E} (hG : ContDiffOn ℝ 1 G W)
    (u : W1p Vol Ω 2)
    (hTest : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ Vol Ω 2 φ) =
      ∫ y in (Ω : Set E), ⟪G y, ∇ (φ : E → ℝ) y⟫_ℝ) :
    ∃ U : Wkp Vol V 2 2, Wkp.lowerOrder 1 U = W1p.restrictL hVΩ u := by
  let S : Opens E := ⟨interior K, isOpen_interior⟩
  have hLS : ContDiffOn ℝ 1 (fun y => matrixBilinearForm (A y)) W :=
    (matrixBilinearFormLinear (n := Fin 2)).contDiff.comp_contDiffOn hA
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffOn_compact hK W.isOpen hKW hLS
  obtain ⟨B, LB, M, O, hKO, _, hellB, hLB, hB, hEq⟩ :=
    hell.exists_lipschitzWith_eqOn_inter (U := S) (T := univ)
      hL (fun y hy => interior_subset hy.2) (isCompact_closedBall x R) hKΩ
  have hΩc : (Ω : Set E) ⊆ closedBall x R := hΩ ▸ ball_subset_closedBall
  have hΩK := hΩc.trans (hKΩ.trans interior_subset)
  have hΩW := hΩK.trans hKW
  have hEqΩ : EqOn B A Ω := fun y hy => hEq ⟨hΩK hy, hKO (hΩc hy)⟩
  have hM := (norm_nonneg _).trans (hB x)
  obtain ⟨C, _, hEst⟩ := Wolff.exists_W2pInteriorEstimate_ball_uniform hVΩ hV hΩ hr hrR
    (μ := Vol) (hi := hi) (K := LB) hell.pos hM
  let f := coordinateDivergence G
  have hfC : ContinuousOn f W := by
    rw [show f = (fun y => ∑ i : Fin 2, fderiv ℝ (fun z => G z i) y
        (EuclideanSpace.basisFun (Fin 2) ℝ i)) from funext (coordinateDivergence_eq_sum G)]
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    let proj : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : ContDiffOn ℝ 1 (fun z => G z i) W :=
      proj.contDiff.comp_contDiffOn hG
    exact (hi.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).clm_apply continuousOn_const
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn (hfC.mono hKW)
  let _ : IsFiniteMeasure ((Vol).restrict (Ω : Set E)) := isFiniteMeasure_restrict.2
    ((measure_mono hΩK).trans_lt hK.measure_lt_top).ne
  have hf₂ : MemLp f 2 ((Vol).restrict (Ω : Set E)) := MemLp.of_bound
    ((hfC.mono hΩW).aestronglyMeasurable Ω.isOpen.measurableSet) Mf
    ((ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet).mono fun y hy => hMf y (hΩK hy))
  have hF : MemLp (-f) 2 ((Vol).restrict (Ω : Set E)) := hf₂.neg
  let F := hF.toLp (-f)
  have hBc : ContinuousOn B (closure (Ω : Set E)) :=
    (hA.continuousOn.mono ((closure_minimal hΩc isClosed_closedBall).trans ((hKΩ.trans interior_subset).trans hKW))).congr
      fun y hy => hEq
        ⟨interior_subset (hKΩ (closure_minimal hΩc isClosed_closedBall hy)),
          hKO (closure_minimal hΩc isClosed_closedBall hy)⟩
  have hcoeff : MemLp (fun y => energyIntegrand (B y) 0 0) ⊤ ((Vol).restrict (Ω : Set E)) :=
    memLp_energyIntegrand_of_continuousOn
    ((isCompact_closedBall x R).of_isClosed_subset isClosed_closure (closure_minimal hΩc isClosed_closedBall))
    hBc (b := fun _ => 0) (c := fun _ => 0) continuousOn_const continuousOn_const
  have hBTest (φ : 𝓓(Ω, ℝ)) :
      energyFormH1 B 0 0 u (W1p.ofTestFunctionₗ Vol Ω 2 φ) =
        ∫ y in (Ω : Set E), F y * φ y := by
    have hBA : energyFormH1 B 0 0 u (W1p.ofTestFunctionₗ Vol Ω 2 φ) =
        energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ Vol Ω 2 φ) := by
      rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
      exact integral_congr_ae ((ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet).mono
        fun y hy => by simp only [hEqΩ hy])
    rw [hBA, hTest φ]
    calc
      _ = ∫ y in (Ω : Set E), fderiv ℝ (φ : E → ℝ) y (G y) := by
        apply integral_congr_ae
        filter_upwards with y
        rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      _ = -(∫ y in (Ω : Set E), φ y * f y) := setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence
        Ω.isOpen ((hG.differentiableOn one_ne_zero).mono hΩW) (hfC.mono hΩW)
        (fun _ _ => rfl) (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
      _ = _ := by
        rw [← integral_neg]
        exact integral_congr_ae (hF.coeFn_toLp.mono fun y hy => by
          change - (φ y * f y) = F y * φ y
          rw [hy, Pi.neg_apply]
          ring)
  have hBW := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff F u).2 hBTest
  let d : Wkp Vol Ω 2 1 := u
  let f₀ : Wkp Vol Ω 2 0 := F
  have hd : Wkp.firstOrder 0 d = u := Wkp.firstOrder_zero d
  have hf₀ : Wkp.value 0 f₀ = F := Wkp.value_zero f₀
  obtain ⟨U, hU, _⟩ := hEst hellB hB hLB d f₀ (by
    rw [hd, hf₀]
    exact hBW)
  have hRestrict : Wkp.restrictL (mu := Vol) (p := 2) hVΩ 1 = W1p.restrictL hVΩ :=
    Wkp.restrictL_one hVΩ
  rw [hRestrict] at hU
  exact ⟨U, hU⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_W2p_of_weak_linear_divergence_contDiffOn_one
