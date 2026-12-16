import WeakDerivativeBoundedChain
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped NNReal ENNReal Topology ContDiff

noncomputable section

namespace PLaplaceGenus

/-- Multiply a locally C¹ map by a smooth cutoff to get a globally
C¹ compactly supported map with exactly the same first jet near the
given compact set. -/
theorem exists_contDiff_one_hasCompactSupport_eventuallyEq_of_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ 1 g U) :
    ∃ G : E → F, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ ∀ y ∈ K, G =ᶠ[𝓝 y] g := by
  obtain ⟨χ, hχ, _, hχ1, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let G := fun y => χ y • g y
  have hGc : HasCompactSupport G := hχc.smul_right
  have hG : ContDiff ℝ 1 G := by
    apply contDiff_iff_contDiffAt.2
    intro y
    by_cases hy : y ∈ U
    · exact ((hχ.of_le (by simp)).contDiffAt).smul (hg.contDiffAt (hU.mem_nhds hy))
    · have hyt : y ∉ tsupport χ := fun hh => hy (hχU hh)
      have hNear : ∀ᶠ z in 𝓝 y, z ∈ (tsupport χ)ᶜ := (isClosed_tsupport χ).isOpen_compl.mem_nhds hyt
      have he : G =ᶠ[𝓝 y] fun _ => (0 : F) := hNear.mono fun z hz => by
        change χ z • g z = 0
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hEqual (y : E) (hy : y ∈ K) : G =ᶠ[𝓝 y] g :=
    (hχ1 y hy).mono fun z hz => by change χ z • g z = g z; rw [hz, one_smul]
  exact ⟨G, hG, hGc, hEqual⟩

/-- A C¹ map is Lipschitz on a compact subset of its open domain.
The cutoff supplies a global derivative bound without a convexity
assumption on the compact set. -/
theorem exists_lipschitzOnWith_of_contDiffOn_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ 1 g U) :
    ∃ M : ℝ≥0, LipschitzOnWith M g K := by
  obtain ⟨G, hG, hGc, he⟩ := exists_contDiff_one_hasCompactSupport_eventuallyEq_of_compact hK hU hKU hg
  obtain ⟨M, hM⟩ := (hGc.fderiv ℝ).exists_bound_of_continuous (hG.continuous_fderiv one_ne_zero)
  have hLip : LipschitzWith M.toNNReal G :=
    lipschitzWith_of_nnNorm_fderiv_le (hG.differentiable one_ne_zero)
      (fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hM x).trans (Real.le_coe_toNNReal _))
  refine ⟨M.toNNReal, fun x hx y hy => ?_⟩
  rw [← (he x hx).self_of_nhds, ← (he y hy).self_of_nhds]
  exact hLip x y

set_option maxHeartbeats 4000000 in
/-- A C¹ outer function on an open neighborhood of the compact
essential range gives the exact weak chain rule. An L² first
derivative remains L² even when the outer map is singular elsewhere. -/
theorem hasWeakFDerivOn_comp_of_contDiffOn_compact_range
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure] {Ω : Opens X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → E} {D : X → X →L[ℝ] E}
    (h : HasWeakFDerivOn μ Ω f D) (hf : AEStronglyMeasurable f (μ.restrict (Ω : Set X)))
    (hD : MemLp D 2 (μ.restrict (Ω : Set X)))
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hRange : ∀ᵐ x ∂μ.restrict (Ω : Set X), f x ∈ K)
    {g : E → F} (hg : ContDiffOn ℝ 1 g U) :
    HasWeakFDerivOn μ Ω (g ∘ f) (fun x => (fderiv ℝ g (f x)).comp (D x)) ∧
    MemLp (fun x => (fderiv ℝ g (f x)).comp (D x)) 2 (μ.restrict (Ω : Set X)) := by
  let ν := μ.restrict (Ω : Set X)
  obtain ⟨G, hG, hGc, hEqual⟩ :=
    exists_contDiff_one_hasCompactSupport_eventuallyEq_of_compact hK hU hKU hg
  obtain ⟨M, hM⟩ := (hGc.fderiv ℝ).exists_bound_of_continuous (hG.continuous_fderiv one_ne_zero)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hDG := hasWeakFDerivOn_contDiff_comp_of_bounded_fderiv h hG (M := M.toNNReal)
    (fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hM x).trans (Real.le_coe_toNNReal _))
  have hGD₂ : MemLp (fun x => (fderiv ℝ G (f x)).comp (D x)) 2 ν := by
    refine (hD.norm.const_mul M).of_le ?_ (Eventually.of_forall fun x => ?_)
    · exact (ContinuousLinearMap.compL ℝ X E F).continuous₂.comp_aestronglyMeasurable₂
        ((hG.continuous_fderiv one_ne_zero).comp_aestronglyMeasurable hf) hD.aestronglyMeasurable
    · change ‖(fderiv ℝ G (f x)).comp (D x)‖ ≤ ‖M * ‖D x‖‖
      rw [Real.norm_of_nonneg (mul_nonneg hM₀ (norm_nonneg _))]
      exact ((fderiv ℝ G (f x)).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hEq : G ∘ f =ᵐ[ν] g ∘ f :=
    hRange.mono fun x hx => (hEqual (f x) hx).self_of_nhds
  have hEqD : (fun x => (fderiv ℝ G (f x)).comp (D x)) =ᵐ[ν]
      fun x => (fderiv ℝ g (f x)).comp (D x) :=
    hRange.mono fun x hx => congrArg (fun T : E →L[ℝ] F => T.comp (D x)) (hEqual (f x) hx).fderiv_eq
  exact ⟨(hDG.congr_ae hEq).congr_ae_deriv hEqD, hGD₂.ae_eq hEqD⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_comp_of_contDiffOn_compact_range
