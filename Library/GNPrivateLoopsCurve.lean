import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Subpath

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.PeriodTopology

section Curve

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) 1 X]

/-- A differentiable real curve in a manifold of dimension at least two has
image with empty interior. -/
theorem interior_range_eq_empty_of_mdifferentiable (hE : 1 < finrank ℝ E) {f : ℝ → X}
    (hf : MDifferentiable 𝓘(ℝ) 𝓘(ℝ,E) f) : interior (range f) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  let e := extChartAt 𝓘(ℝ,E) p
  let S := f ⁻¹' (chartAt E p).source
  have hd : DifferentiableOn ℝ (e ∘ f) S := fun t ht => by
    have h2 := ((mdifferentiableAt_iff_target_of_mem_source (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,E)) ht).mp
      (hf t)).2
    exact (mdifferentiableAt_iff_differentiableAt.mp h2).differentiableWithinAt
  have hdense : Dense (e ∘ f '' S)ᶜ := by
    refine hd.dense_compl_image_of_dimH_lt_finrank ?_
    calc dimH S ≤ dimH (univ : Set ℝ) := dimH_mono (subset_univ _)
      _ = 1 := Real.dimH_univ
      _ < finrank ℝ E := by exact_mod_cast hE
  let V := e.target ∩ e.symm ⁻¹' interior (range f)
  have hV : IsOpen V := (continuousOn_extChartAt_symm p).isOpen_inter_preimage
    (isOpen_extChartAt_target p) isOpen_interior
  have hpV : e p ∈ V := ⟨mem_extChartAt_target p, by
    simp only [mem_preimage, e, extChartAt_to_inv]; exact hp⟩
  obtain ⟨z, hzV, hz⟩ := hdense.inter_open_nonempty V hV ⟨e p, hpV⟩
  obtain ⟨t, ht⟩ := interior_subset hzV.2
  apply hz
  have hsrc : e.symm z ∈ e.source := e.map_target hzV.1
  refine ⟨t, ?_, ?_⟩
  · show f t ∈ (chartAt E p).source
    rw [ht]; simpa [e, extChartAt_source] using hsrc
  · simp only [comp_apply, ht]
    exact e.right_inv hzV.1

theorem isNowhereDense_range_of_contMDiff (hE : 1 < finrank ℝ E) {f : ℝ → X}
    (hf : ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) 1 f) (hc : IsClosed (range f)) : IsNowhereDense (range f) :=
  (hc.isNowhereDense_iff).mpr
    (interior_range_eq_empty_of_mdifferentiable hE (hf.mdifferentiable one_ne_zero))

end Curve

section Transition

theorem expNegInvGlue_strictMonoOn : StrictMonoOn expNegInvGlue (Ici 0) := by
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with h | h
  · subst h
    rw [expNegInvGlue.zero]
    exact expNegInvGlue.pos_of_pos hxy
  · have hy' : 0 < y := h.trans hxy
    simp only [expNegInvGlue, not_le.mpr h, not_le.mpr hy', ↓reduceIte]
    refine Real.exp_lt_exp.mpr ?_
    have : y⁻¹ < x⁻¹ := inv_strictAnti₀ h hxy
    linarith

theorem smoothTransition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc 0 1) := by
  intro x hx y hy hxy
  simp only [Real.smoothTransition]
  have ha : expNegInvGlue x < expNegInvGlue y :=
    expNegInvGlue_strictMonoOn hx.1 (hx.1.trans hxy.le) hxy
  have hb : expNegInvGlue (1 - y) ≤ expNegInvGlue (1 - x) :=
    expNegInvGlue.monotone (by linarith)
  have hb0 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith [hy.2])
  have ha0 := expNegInvGlue.nonneg x
  have hb1 := expNegInvGlue.nonneg (1 - y)
  rw [div_lt_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  nlinarith [mul_le_mul_of_nonneg_left hb ha0, mul_lt_mul_of_pos_right ha hb0]

theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  simp only [Real.smoothTransition]
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h]
  have hp : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  field_simp
  ring

end Transition

section Concat

variable {X : Type*} [TopologicalSpace X]

theorem range_concat_subset {n : ℕ} (z : Fin (n + 1) → X)
    (Q : (k : Fin n) → Path (z k.castSucc) (z k.succ)) :
    range (Path.concat z Q) ⊆ {z 0} ∪ ⋃ k, range (Q k) := by
  induction n with
  | zero =>
    rw [Path.concat_zero]
    rintro _ ⟨t, rfl⟩
    exact Or.inl rfl
  | succ n ih =>
    have h : range (Path.concat z Q) = range ((Path.concat (z ∘ Fin.castSucc)
        fun k => Q k.castSucc).trans (Q (Fin.last n))) := by
      rw [Path.concat_succ]
      rfl
    rw [h, Path.trans_range]
    rintro x (hx | hx)
    · rcases ih (z ∘ Fin.castSucc) (fun k => Q k.castSucc) hx with h | h
      · exact Or.inl h
      · obtain ⟨k, hk⟩ := mem_iUnion.mp h
        exact Or.inr (mem_iUnion.mpr ⟨k.castSucc, hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨Fin.last n, hx⟩)

end Concat

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.interior_range_eq_empty_of_mdifferentiable
#print axioms PLaplaceGenus.PeriodTopology.smoothTransition_strictMonoOn
#print axioms PLaplaceGenus.PeriodTopology.range_concat_subset
