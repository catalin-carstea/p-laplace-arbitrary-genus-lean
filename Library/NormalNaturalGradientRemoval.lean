import CriticalSetSobolevRemoval
import Mathlib.MeasureTheory.Function.L2Space

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

private theorem opNorm_le_chart_columns {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : E →L[ℝ] F) : ‖D‖ ≤ ‖D (e 0)‖ + ‖D (e 1)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h := congrArg D (e.sum_repr x)
  have hread : D x = x 0 • D (e 0) + x 1 • D (e 1) := by
    simpa only [EuclideanSpace.basisFun_repr, Fin.sum_univ_two, map_add, map_smul] using h.symm
  rw [hread]
  calc
    _ ≤ ‖x 0 • D (e 0)‖ + ‖x 1 • D (e 1)‖ := norm_add_le _ _
    _ = ‖x 0‖ * ‖D (e 0)‖ + ‖x 1‖ * ‖D (e 1)‖ := by simp only [norm_smul]
    _ ≤ ‖x‖ * ‖D (e 0)‖ + ‖x‖ * ‖D (e 1)‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x 1) (norm_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 5000000 in
/-- A pointwise normal-derivative bound, together with tangential Sobolev
control up to the flat face, gives a full (W^{1,2}) field on the patch.
The component value cutoffs remove the critical set from its weak derivative. -/
theorem exists_hasWeakFDerivOn_memLp_of_normal_derivative_bound
    {U : Opens E} [IsFiniteMeasure ((Vol).restrict (U : Set E))]
    {N T : E → E} (hN : ContinuousOn N U)
    (hC : ∀ x ∈ U, N x ≠ 0 → ContDiffAt ℝ 1 N x)
    (hNLp : MemLp N 2 ((Vol).restrict (U : Set E)))
    (hT : HasWeakLineDerivOn Vol U N T (e 1))
    (hTLp : MemLp T 2 ((Vol).restrict (U : Set E)))
    {C B : ℝ} (hC₀ : 0 ≤ C) (hB₀ : 0 ≤ B)
    (hbound : ∀ x ∈ U, N x ≠ 0 →
      ‖fderiv ℝ N x (e 0)‖ ≤ C * ‖fderiv ℝ N x (e 1)‖ + B * ‖N x‖) :
    ∃ D : E → E →L[ℝ] E, HasWeakFDerivOn Vol U N D ∧
      MemLp D 2 ((Vol).restrict (U : Set E)) := by
  let ν := (Vol).restrict (U : Set E)
  let S : Opens E := ⟨(U : Set E) ∩ N ⁻¹' ({0} : Set E)ᶜ,
    hN.isOpen_inter_preimage U.isOpen isOpen_compl_singleton⟩
  have hSU : S ≤ U := inter_subset_left
  have hCS : ContDiffOn ℝ 1 N S := fun x hx =>
    (hC x hx.1 hx.2).contDiffWithinAt
  have htEq : T =ᵐ[(Vol).restrict (S : Set E)] fun x => fderiv ℝ N x (e 1) :=
    (hT.mono hSU).ae_eq (hCS.hasWeakFDerivOn_fderiv.hasWeakLineDerivOn (e 1))
  let G := fun x => (1 + C) * ‖T x‖ + B * ‖N x‖
  have hG : MemLp G 2 ν := (hTLp.norm.const_mul (1 + C)).add (hNLp.norm.const_mul B)
  have hGD : ∀ᵐ x ∂(Vol).restrict (S : Set E), ‖fderiv ℝ N x‖ ≤ G x := by
    filter_upwards [htEq, ae_restrict_mem (μ := Vol) S.isOpen.measurableSet] with x ht hx
    have hh := hbound x hx.1 hx.2
    calc
      _ ≤ ‖fderiv ℝ N x (e 0)‖ + ‖fderiv ℝ N x (e 1)‖ := opNorm_le_chart_columns _
      _ ≤ (C * ‖fderiv ℝ N x (e 1)‖ + B * ‖N x‖) + ‖fderiv ℝ N x (e 1)‖ :=
        add_le_add hh le_rfl
      _ = G x := by rw [← ht]; dsimp [G]; ring
  let L (i : Fin 2) : E →L[ℝ] ℝ := innerSL ℝ (e i)
  let F (i : Fin 2) := L i ∘ N
  let D (i : Fin 2) := {x | F i x ≠ 0}.indicator (fderiv ℝ (F i))
  have hFLp (i : Fin 2) : MemLp (F i) 2 ν := (L i).comp_memLp' hNLp
  have hDLp (i : Fin 2) : MemLp (D i) 2 ν := by
    let V : Set E := (U : Set E) ∩ (F i) ⁻¹' ({0} : Set ℝ)ᶜ
    have hV : IsOpen V :=
      ((L i).continuous.comp_continuousOn hN).isOpen_inter_preimage U.isOpen isOpen_compl_singleton
    have hVU : V ⊆ U := inter_subset_left
    have hVS : V ⊆ S := fun x hx => ⟨hx.1, fun hz => hx.2 (by
      change N x ∈ ({0} : Set E) at hz
      rw [mem_singleton_iff] at hz
      simp [F, hz])⟩
    have hFD (x : E) (hx : x ∈ S) : fderiv ℝ (F i) x = (L i).comp (fderiv ℝ N x) :=
      ((L i).hasFDerivAt.comp x (((hC x hx.1 hx.2).differentiableAt one_ne_zero).hasFDerivAt)).fderiv
    have hmeas : AEStronglyMeasurable (V.indicator (fderiv ℝ (F i))) ν := by
      rw [aestronglyMeasurable_indicator_iff hV.measurableSet, Measure.restrict_restrict hV.measurableSet,
        inter_eq_left.mpr hVU]
      have hFdiff : ContDiffOn ℝ 1 (F i) V := (L i).contDiff.comp_contDiffOn (hCS.mono hVS)
      exact (hFdiff.continuousOn_fderiv_of_isOpen hV le_rfl).aestronglyMeasurable hV.measurableSet
    have hDeq : V.indicator (fderiv ℝ (F i)) =ᵐ[ν] D i := by
      filter_upwards [ae_restrict_mem (μ := Vol) U.isOpen.measurableSet] with x hx
      by_cases hn : F i x = 0
      · rw [indicator_of_notMem (show x ∉ V from fun h => h.2 (by simp [hn])),
          show D i x = 0 from indicator_of_notMem (show x ∉ {y | F i y ≠ 0} from not_not_intro hn) _]
      · rw [indicator_of_mem (show x ∈ V from ⟨hx, hn⟩),
          show D i x = _ from indicator_of_mem (show x ∈ {y | F i y ≠ 0} from hn) _]
    have hGV := hGD.filter_mono (ae_mono (Measure.restrict_mono_set Vol hVS))
    have hGimp := (ae_restrict_iff' hV.measurableSet).1 hGV
    suffices h : MemLp (V.indicator (fderiv ℝ (F i))) 2 ν from h.ae_eq hDeq
    refine hG.mono' hmeas ?_
    filter_upwards [hGimp.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    by_cases hxV : x ∈ V
    · rw [indicator_of_mem hxV, hFD x (hVS hxV)]
      calc
        _ ≤ ‖L i‖ * ‖fderiv ℝ N x‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖fderiv ℝ N x‖ := mul_le_mul_of_nonneg_right
          (by simp [L]) (norm_nonneg _)
        _ ≤ G x := by rw [one_mul]; exact hx hxV
    · rw [indicator_of_notMem hxV, norm_zero]
      dsimp [G]
      positivity
  have hDweak (i : Fin 2) : HasWeakFDerivOn Vol U (F i) (D i) :=
    hasWeakFDerivOn_of_continuousOn_off_zero_integrable ((L i).continuous.comp_continuousOn hN)
      (fun x hx hn => (L i).contDiff.contDiffAt.comp x (hC x hx (fun hz => hn (by simp [F, hz]))))
      ((hFLp i).integrable (by norm_num)) ((hDLp i).integrable (by norm_num))
  let emb (i : Fin 2) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (e i)
  let DD := fun x => ∑ i : Fin 2, (emb i).comp (D i x)
  refine ⟨DD, ?_, ?_⟩
  · have hsum := HasWeakFDerivOn.sum Finset.univ
      (fun i _ => (hDweak i).clm_comp (emb i))
    have hNsum (x : E) : (∑ i : Fin 2, emb i (F i x)) = N x := by
      simpa [emb, F, L, OrthonormalBasis.repr_apply_apply] using e.sum_repr (N x)
    simpa only [DD, hNsum] using hsum
  · have hLi (i : Fin 2) : MemLp (fun x => (emb i).comp (D i x)) 2 ν :=
      ((ContinuousLinearMap.compL ℝ E ℝ E) (emb i)).comp_memLp' (hDLp i)
    simpa only [DD, Fin.sum_univ_two, Pi.add_def] using (hLi 0).add (hLi 1)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_hasWeakFDerivOn_memLp_of_normal_derivative_bound
