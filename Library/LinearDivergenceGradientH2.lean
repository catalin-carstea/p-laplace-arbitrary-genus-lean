import LinearDivergenceInteriorH2
import WeakGradientSchauderC2

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Metric Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 8500000 in
/-- Extract the actual weak Hessian on an inner ball of a classical C¹
solution of a tested linear divergence-form equation. -/
theorem exists_hasWeakFDerivOn_gradient_of_weak_linear_divergence_contDiffOn_one
    {W Ω V : Opens E} (hVΩ : V ≤ Ω) {x : E} {r R : ℝ}
    (hV : (V : Set E) = ball x r) (hΩ : (Ω : Set E) = ball x R)
    (hr : 0 ≤ r) (hrR : r < R)
    {K : Set E} (hK : IsCompact K) (hKW : K ⊆ W)
    (hKΩ : closedBall x R ⊆ interior K)
    {A : E → Mat} {lo hi : ℝ} (hell : UniformlyEllipticOn K A lo hi)
    (hA : ContDiffOn ℝ 1 A W) {G : E → E} (hG : ContDiffOn ℝ 1 G W)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (hTest : ∀ φ : 𝓓(Ω, ℝ), ∫ y in (Ω : Set E), fderiv ℝ (φ : E → ℝ) y
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (∇ u y) - G y) = 0) :
    ∃ D : E → E →L[ℝ] E, HasWeakFDerivOn Vol V (∇ u) D ∧
      MemLp D 2 ((Vol).restrict (V : Set E)) := by
  let ν := (Vol).restrict (Ω : Set E)
  have hΩK : (Ω : Set E) ⊆ K := (show (Ω : Set E) ⊆ closedBall x R from hΩ ▸ ball_subset_closedBall).trans
    (hKΩ.trans interior_subset)
  have hΩW := hΩK.trans hKW
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
    ((measure_mono hΩK).trans_lt hK.measure_lt_top).ne
  have hMem {F : Type} [NormedAddCommGroup F] {f : E → F} (hf : ContinuousOn f W) :
      MemLp f 2 ν := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hf.mono hKW)
    exact MemLp.of_bound ((hf.mono hΩW).aestronglyMeasurable Ω.isOpen.measurableSet) B
      ((ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet).mono fun y hy => hB y (hΩK hy))
  have hDc := hu.continuousOn_fderiv_of_isOpen W.isOpen le_rfl
  have hGc : ContinuousOn (∇ u) W :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn hDc
  have hJc : ContinuousOn (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (∇ u y)) W := by
    let read : Mat →L[ℝ] E →L[ℝ] E :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
    exact (read.continuous.comp_continuousOn hA.continuousOn).clm_apply hGc
  obtain ⟨w, hwVal, hwgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (hMem hu.continuousOn) (hMem hDc) (hu.mono hΩW).hasWeakFDerivOn_fderiv
  have hWg : (W1p.gradient w : E → E) =ᵐ[ν] ∇ u := hwgrad
  have hEnergy (φ : 𝓓(Ω, ℝ)) : energyFormH1 A 0 0 w (W1p.ofTestFunctionₗ Vol Ω 2 φ) =
      ∫ y in (Ω : Set E), ⟪G y, ∇ (φ : E → ℝ) y⟫_ℝ := by
    let J := fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (∇ u y)
    let ψ := W1p.ofTestFunctionₗ Vol Ω 2 φ
    have hψ : (W1p.gradient ψ : E → E) =ᵐ[ν] ∇ (φ : E → ℝ) := by
      rw [show W1p.gradient ψ = _ from W1p.gradient_ofTestFunctionₗ φ]
      exact gradientTestFunctionLp_apply_ae (mu := Vol) 2 φ
    have hφ : MemLp (∇ (φ : E → ℝ)) 2 ν := (Lp.memLp (W1p.gradient ψ)).ae_eq hψ
    have hInt (g : E → E) (hg : MemLp g 2 ν) :
        Integrable (fun y => ⟪g y, ∇ (φ : E → ℝ) y⟫_ℝ) ν :=
      memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hg hφ)
    have hAE : energyFormH1 A 0 0 w ψ = ∫ y in (Ω : Set E), ⟪J y, ∇ (φ : E → ℝ) y⟫_ℝ := by
      rw [energyFormH1_zero_zero_eq_setIntegral]
      apply integral_congr_ae
      filter_upwards [hWg, hψ] with y hy hyφ
      rw [hy, hyφ, matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM, real_inner_comm]
    have hSplit : (∫ y in (Ω : Set E), fderiv ℝ (φ : E → ℝ) y (J y - G y)) =
        (∫ y in (Ω : Set E), ⟪J y, ∇ (φ : E → ℝ) y⟫_ℝ) -
          ∫ y in (Ω : Set E), ⟪G y, ∇ (φ : E → ℝ) y⟫_ℝ := by
      rw [← integral_sub (hInt J (hMem hJc)) (hInt G (hMem hG.continuousOn))]
      apply integral_congr_ae
      filter_upwards with y
      rw [← inner_sub_left, real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    exact hAE.trans (sub_eq_zero.1 (hSplit.symm.trans (hTest φ)))
  obtain ⟨U, hU⟩ := exists_W2p_of_weak_linear_divergence_contDiffOn_one hVΩ hV hΩ hr hrR
    hK hKW hKΩ hell hA hG w hEnergy
  have hUV : (W1p.gradient (Wkp.lowerOrder 1 U) : E → E) =ᵐ[(Vol).restrict (V : Set E)] ∇ u := by
    rw [hU]
    exact (W1p.gradient_restrictL_ae hVΩ w).trans
      (hWg.filter_mono (ae_mono (Measure.restrict_mono_set Vol hVΩ)))
  have hWeak := Wkp.hasWeakFDerivOn_iteratedGradient 0 U
  rw [Wkp.iteratedGradient_zero] at hWeak
  exact ⟨Wkp.iteratedGradient 1 U, hWeak.congr_ae hUV, Lp.memLp _⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_hasWeakFDerivOn_gradient_of_weak_linear_divergence_contDiffOn_one
