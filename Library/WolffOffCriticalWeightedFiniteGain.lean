import WolffFiniteQuasilinearGain
import WolffOffCriticalBootstrap
import WolffOffCriticalLinearizedData

noncomputable section

set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti TauCeti.PDE Matrix Metric
open scoped ContDiff Topology Distributions Gradient InnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "L" => E →L[ℝ] E

/-- The actual weighted chart law gains one classical derivative on
an open noncritical set at every finite order at least three. -/
theorem contDiffOn_finite_gain_of_weightedChartTests_offCritical
    {k : ℕ} (hk : 2 ≤ k) {W : Opens E} {p : ℝ} (hp : 1 < p) {Q : E → Mat₂} (hQ : ContDiffOn ℝ ∞ Q W)
    (hPos : ∀ x ∈ W, (Q x).PosDef) {u : E → ℝ} (hu : ContDiffOn ℝ (k + 1 : ℕ) u W)
    (hNZ : ∀ x ∈ W, ∇ u x ≠ 0)
    (hWeak : ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (Q x) (WithLp.ofLp (∇ u x)))) = 0) :
    ContDiffOn ℝ (k + 2 : ℕ) u W := by
  intro z hz
  obtain ⟨R, hR, hRball⟩ := nhds_basis_closedBall.mem_iff.mp (W.isOpen.mem_nhds hz)
  let r := R / 4
  have hr : 0 < r := div_pos hR (by norm_num)
  have hW : closedBall z (4 * r) ⊆ W := by
    rw [show 4 * r = R from by dsimp [r]; ring]
    exact hRball
  let K := closedBall z (4 * r)
  let T := pChartFluxFactor ∘ Q
  let F (w : L × E) := factoredGradientFlux (p - 2) w.1 w.2
  let Z (x : E) := (T x, ∇ u x)
  let P (x : E) := quasilinearPrincipal F (Z x)
  let S : Set (L × E) := {w | w.1 w.2 ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun (continuous_fst.clm_apply continuous_snd) continuous_const
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKne : K.Nonempty := ⟨z, mem_closedBall_self (by linarith)⟩
  obtain ⟨hT, hF, hEq, c, hc, hLower⟩ :=
    weightedChartFlux_offCritical_linearizedData hp hQ hPos (hu.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
      hK hKne hW (fun x hx => hNZ x (hW hx))
  change ContDiffOn ℝ ∞ T W at hT
  change ContDiffOn ℝ ∞ F S at hF
  change ∀ x ∈ W, F (T x, ∇ u x) =
    WithLp.toLp 2 (pChartFlux p (Q x) (WithLp.ofLp (∇ u x))) at hEq
  have hMaps : MapsTo Z (W : Set E) S := by
    intro x hx
    obtain ⟨m, _, hm, _, hBound⟩ := exists_pChartFluxFactor_positive_bounds
      (K := {x}) isCompact_singleton (singleton_nonempty x) (hQ.continuousOn.mono (by simpa))
      (fun y hy => by have he : y = x := mem_singleton_iff.mp hy; simpa [he] using hPos x hx)
    exact norm_pos_iff.mp ((mul_pos hm (norm_pos_iff.mpr (hNZ x hx))).trans_le
      ((hBound x (mem_singleton x)).2 _))
  have hZ : ContDiffOn ℝ 2 Z W :=
    (hT.of_le (by simp)).prodMk
      ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hu.fderiv_of_isOpen W.isOpen (by exact_mod_cast (show 2 + 1 ≤ k + 1 by omega))))
  have hP : ContinuousOn P W := by
    have hDF : ContinuousOn (fderiv ℝ F) S :=
      (hF.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuousOn_fderiv_of_isOpen hS le_rfl
    exact (hDF.comp hZ.continuousOn hMaps).clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ L E))
  have hRead (x : E) (hx : x ∈ W) : P x =
      fderiv ℝ (fun v => F (T x, v)) (∇ u x) := by
    have hD := ((hF _ (hMaps hx)).contDiffAt (hS.mem_nhds (hMaps hx))).differentiableAt (by simp)
    have hIn : HasFDerivAt (fun v => (T x, v)) (ContinuousLinearMap.inr ℝ L E) (∇ u x) := by
      convert (hasFDerivAt_const (T x) (∇ u x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (∇ u x)) using 1
      · rfl
      · ext v <;> simp
    exact (hD.hasFDerivAt.comp (∇ u x) hIn).fderiv.symm
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (hP.mono hW)
  have hEll : UniformlyEllipticOn K (linearDivergenceMatrix ∘ P) c (max c N) := by
    refine ⟨hc, le_max_left _ _, fun x hx => ⟨fun v => ?_, fun v w => ?_⟩⟩
    · rw [← matrixBilinearForm_self, matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM,
        Function.comp_apply, toEuclideanCLM_linearDivergenceMatrix, hRead x (hW hx)]
      exact hLower x hx v
    · rw [← Matrix.inner_toEuclideanCLM, Function.comp_apply, toEuclideanCLM_linearDivergenceMatrix]
      calc
        _ ≤ ‖v‖ * ‖P x w‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * (max c N * ‖w‖) := mul_le_mul_of_nonneg_left
          ((P x).le_of_opNorm_le ((hN x hx).trans (le_max_right _ _)) _) (norm_nonneg _)
        _ = _ := by ring
  have hLaw (φ : 𝓓(W, ℝ)) : ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (F (T x, ∇ u x)) = 0 := by
    refine (integral_congr_ae ?_).trans (hWeak φ)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) W.isOpen.measurableSet] with x hx
    rw [hEq x hx]
  have hC := contDiffOn_finite_gain_of_weak_quasilinearFlux hk hr hW (hT.of_le (by simp)) hu hS
    (hF.of_le (by simp)) hMaps hEll hLaw
  exact (hC.contDiffAt (ball_mem_nhds z (by linarith))).contDiffWithinAt

#print axioms contDiffOn_finite_gain_of_weightedChartTests_offCritical
/-- Close the finite-order regularity input of the noncritical
neighborhood theorem for every exponent p > 1. -/
theorem weightedChartOffCriticalStep_of_exponent {p : ℝ} (hp : 1 < p) :
    WeightedChartOffCriticalStep p := by
  intro n hn W A u hA hPos hu hNZ hWeak
  have hN : n - 1 + 1 = n := by omega
  have hu' : ContDiffOn ℝ (n - 1 + 1 : ℕ) u W := by rw [hN]; exact hu
  have hGain := contDiffOn_finite_gain_of_weightedChartTests_offCritical
    (k := n - 1) (by omega) hp hA hPos hu' hNZ hWeak
  rwa [show n - 1 + 2 = n + 1 by omega] at hGain

#print axioms weightedChartOffCriticalStep_of_exponent
end PLaplaceGenus.Wolff
