import ComplexDensityWirtinger
import SmoothBeltramiHomeomorph
import WirtingerInverse
import SmoothConductivityReadings
import Mathlib.Analysis.Calculus.BumpFunction.Basic

noncomputable section

set_option maxHeartbeats 3400000

open Complex Filter Function Matrix Metric Set TauCeti
open scoped NNReal ContDiff Topology Matrix

namespace PLaplaceGenus

/-- A strictly elliptic coefficient that is C¹ on a ball has a globally
C¹, compactly supported extension on a smaller concentric ball. -/
theorem exists_beltramiCoefficient_cutoff {μ : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hμ : ContDiffOn ℝ 1 μ (ball c r))
    (hk : ∀ z ∈ ball c r, ‖μ z‖ < 1) :
    ∃ s > 0, s ≤ r ∧ ∃ (K : ℝ≥0) (μ₀ : ℂ → ℂ), K < 1 ∧
      ContDiff ℝ 1 μ₀ ∧ (∀ z, ‖μ₀ z‖ ≤ (K : ℝ)) ∧
      support μ₀ ⊆ closedBall c (r / 2) ∧ EqOn μ₀ μ (ball c s) := by
  let b : ContDiffBump c :=
    ⟨r / 4, r / 2, by linarith, by linarith⟩
  let μ₀ : ℂ → ℂ := fun z => b z • μ z
  have hs : closedBall c (r / 2) ⊆ ball c r := closedBall_subset_ball (by linarith)
  obtain ⟨x, hx, hxMax⟩ := (isCompact_closedBall c (r / 2)).exists_isMaxOn
    ⟨c, mem_closedBall_self (by linarith)⟩ (hμ.continuousOn.mono hs).norm
  let K : ℝ≥0 := ‖μ x‖₊
  have hK : K < 1 := by exact_mod_cast hk x (hs hx)
  have hzero : ∀ z ∉ closedBall c (r / 2), μ₀ z = 0 := by
    intro z hz
    have hb : b z = 0 := b.zero_of_le_dist (le_of_lt (not_le.mp hz))
    rw [show μ₀ z = b z • μ z from rfl, hb, zero_smul]
  have hc : ContDiff ℝ 1 μ₀ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball c r
    · exact b.contDiffAt.smul (hμ.contDiffAt (isOpen_ball.mem_nhds hz))
    · have hz' : z ∉ closedBall c (r / 2) := fun h => hz (hs h)
      have hNear : ∀ᶠ w in 𝓝 z, w ∉ closedBall c (r / 2) :=
        isClosed_closedBall.isOpen_compl.mem_nhds hz'
      exact contDiffAt_const.congr_of_eventuallyEq (hNear.mono hzero)
  refine ⟨r / 4, by linarith, by linarith, K, μ₀, hK, hc, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ closedBall c (r / 2)
    · change ‖b z • μ z‖ ≤ ‖μ x‖
      rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hxMax hz)
    · rw [hzero z hz, norm_zero]
      exact K.coe_nonneg
  · intro z hz
    by_contra h
    exact hz (hzero z h)
  · intro z hz
    change b z • μ z = μ z
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

/-- The determinant-one conductivity coefficient is C¹ on the positive
locus of C¹ matrix entries. -/
theorem contDiffOn_beltramiCoefficient_of_posDef {s : Set ℂ} {A : ℂ → Mat₂}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z => A z i j) s)
    (hPos : ∀ z ∈ s, (A z).PosDef) :
    ContDiffOn ℝ 1 (fun z => beltramiCoefficient (A z)) s := by
  have hR {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f s) :
      ContDiffOn ℝ 1 (fun z => (f z : ℂ)) s :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hden (z : ℂ) (hz : z ∈ s) : ((A z 0 0 + A z 1 1 + 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < A z 0 0 + A z 1 1 + 2 from by
      have h₀ : 0 < A z 0 0 := (hPos z hz).diag_pos
      have h₁ : 0 < A z 1 1 := (hPos z hz).diag_pos
      linarith).ne'
  have hImag : ContDiffOn ℝ 1 (fun z => ((-2 * A z 0 1 : ℝ) : ℂ)) s :=
    hR ((contDiffOn_const (c := (-2 : ℝ))).mul (hA 0 1))
  have hNum := (hR ((hA 1 1).sub (hA 0 0))).add (hImag.mul (contDiffOn_const (c := Complex.I)))
  have hDen := hR (((hA 0 0).add (hA 1 1)).add (contDiffOn_const (c := (2 : ℝ))))
  refine (hNum.mul (hDen.inv hden)).congr fun z _ => ?_
  have himag : Complex.mk (A z 1 1 - A z 0 0) (-2 * A z 0 1) =
      (↑(A z 1 1 - A z 0 0 : ℝ) : ℂ) + (↑(-2 * A z 0 1 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [beltramiCoefficient, div_eq_mul_inv, himag]
  rfl

/-- A C¹ positive determinant-one conductivity is transformed to the
identity near each interior point by an orientation-preserving C¹
coordinate with C¹ inverse. -/
theorem exists_normalizedConductivityChart_of_contDiffOn {A : ℂ → Mat₂}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun z => A z i j) (ball c r))
    (hPos : ∀ z ∈ ball c r, (A z).PosDef)
    (hdet : ∀ z ∈ ball c r, (A z).det = 1) :
    ∃ s > 0, s ≤ r ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      ∀ z ∈ ball c s, let P := complexRealJacobian (fderiv ℝ e z)
        0 < P.det ∧ P.det⁻¹ • (P * A z * Pᵀ) = 1 := by
  obtain ⟨s, hs, hsr, K, μ, hK, hμ, hμK, hμsupp, hμeq⟩ :=
    exists_beltramiCoefficient_cutoff hr (contDiffOn_beltramiCoefficient_of_posDef hA hPos)
      fun z hz => norm_beltramiCoefficient_lt_one (hPos z hz) (hdet z hz)
  let R : ℝ≥0 := ⟨r / 2, by linarith⟩
  obtain ⟨e, a, _, _, he, he', _, _, _, ha, _, _, _, hD, _, _, _⟩ :=
    exists_smooth_normalized_Beltrami_homeomorph hμ hK hμK (r := R) hμsupp
  refine ⟨s, hs, hsr, e, he, he', fun z hz => ?_⟩
  have hzr := ball_subset_ball hsr hz
  have hD₀ := (hD z).fderiv
  have hnorm : ‖μ z * a z‖ < ‖a z‖ := by
    rw [norm_mul]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (ha z))
      ((hμK z).trans_lt (by exact_mod_cast hK))
  have hsum : 0 < ‖a z‖ + ‖μ z * a z‖ :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (ha z)) (norm_nonneg _)
  have hJ : 0 < (complexRealJacobian (fderiv ℝ e z)).det := by
    rw [complexRealJacobian_eq_toMatrix, LinearMap.det_toMatrix]
    change 0 < (fderiv ℝ e z).det
    rw [hD₀, det_wirtingerPartsCLM, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith [mul_pos (sub_pos.mpr hnorm) hsum]
  apply beltramiDerivative_push_density (hPos z hzr) (hdet z hzr) hJ.ne'
  have hW : wirtingerDeriv e z 1 = a z := by
    simpa only [wirtingerDeriv_apply, hD₀, ContinuousLinearMap.fderiv] using
      wirtingerDeriv_wirtingerPartsCLM_apply_one (a z) (μ z * a z) z
  have hW' : conjWirtingerDeriv e z 1 = μ z * a z := by
    simpa only [conjWirtingerDeriv_apply, hD₀, ContinuousLinearMap.fderiv] using
      conjWirtingerDeriv_wirtingerPartsCLM_apply_one (a z) (μ z * a z) z
  rw [doubledWirtinger_complexRealJacobian, doubledWirtingerBar_complexRealJacobian,
    hW, hW', hμeq hz]
  ring

/-- Local isothermal coordinates for a positive C¹ planar metric. The
factor is the original area density divided by the coordinate Jacobian. -/
theorem exists_localIsothermalChart_of_contDiffOn {G : ℂ → Mat₂}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hG : ∀ i j, ContDiffOn ℝ 1 (fun z => G z i j) (ball c r))
    (hPos : ∀ z ∈ ball c r, (G z).PosDef) :
    ∃ s > 0, s ≤ r ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      ∀ z ∈ ball c s, let P := complexRealJacobian (fderiv ℝ e z)
        0 < P.det ∧ P⁻¹ᵀ * G z * P⁻¹ = (Real.sqrt (G z).det / P.det) • (1 : Mat₂) := by
  let A (z : ℂ) := normalizedDensity (G z)⁻¹
  have hA : ∀ i j, ContDiffOn ℝ 1 (fun z => A z i j) (ball c r) := by
    intro i j
    have hD (z : ℂ) (hz : z ∈ ball c r) : (G z).det ≠ 0 := (hPos z hz).det_pos.ne'
    exact (((contDiffOn_det_two hG).sqrt hD).mul
      (contDiffOn_inv_two_entry hG hD i j)).congr (fun z _ => by
        rw [show A z = normalizedDensity (G z)⁻¹ from rfl,
          normalizedDensity_inv_eq_metricDensity]
        rfl)
  have hApos (z : ℂ) (hz : z ∈ ball c r) : (A z).PosDef := by
    rw [show A z = normalizedDensity (G z)⁻¹ from rfl, normalizedDensity_inv_eq_metricDensity]
    exact (hPos z hz).inv.smul (Real.sqrt_pos.2 (hPos z hz).det_pos)
  obtain ⟨s, hs, hsr, e, he, he', hE⟩ :=
    exists_normalizedConductivityChart_of_contDiffOn hr hA hApos
      (fun z hz => normalizedDensity_det (hPos z hz).inv)
  refine ⟨s, hs, hsr, e, he, he', fun z hz => ?_⟩
  have ⟨hP, hP'⟩ := hE z hz
  exact ⟨hP, transformedMetric_eq_smul_one_of_normalizedDensity hP
    (hPos z (ball_subset_ball hsr hz)) hP'⟩

#print axioms exists_beltramiCoefficient_cutoff
#print axioms exists_normalizedConductivityChart_of_contDiffOn
#print axioms exists_localIsothermalChart_of_contDiffOn

end PLaplaceGenus
