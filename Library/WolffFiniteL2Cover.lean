import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

noncomputable section

set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

theorem norm_sq_toLp_eq_integral {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hn : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  change (ENNReal.ofReal ((∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))).toReal ^ 2 = _
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hn]

/-- A finite open-cover localization can glue L² components without paying
a factor for the number of charts: the squared norm is bounded by the sum
of the squared local norms. -/
theorem exists_L2_ae_eq_sq_le_sum_of_subset_iUnion
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [Fintype ι]
    {μ : Measure X} {s : Set X} {U : ι → Set X}
    (hCover : s ⊆ ⋃ i, U i) (f : ∀ i, Lp F 2 (μ.restrict (U i)))
    {g : X → F} (hEq : ∀ i, (f i : X → F) =ᵐ[μ.restrict (U i)] g) :
    ∃ G : Lp F 2 (μ.restrict s), (G : X → F) =ᵐ[μ.restrict s] g ∧
      ‖G‖ ^ 2 ≤ ∑ i, ‖f i‖ ^ 2 := by
  have hM (i : ι) : MemLp g 2 (μ.restrict (U i)) := (Lp.memLp (f i)).ae_eq (hEq i)
  have hS := MemLp.restrict_of_subset_iUnion hCover hM
  refine ⟨hS.toLp g, hS.coeFn_toLp, ?_⟩
  rw [norm_sq_toLp_eq_integral]
  have hfSquare (i : ι) : Integrable (fun x => ‖g x‖ ^ 2) (μ.restrict (U i)) :=
    (hM i).integrable_norm_pow (by norm_num)
  have hSum : Integrable (fun x => ‖g x‖ ^ 2) (∑ i, μ.restrict (U i)) :=
    integrable_finsetSum_measure.2 (fun i _ => hfSquare i)
  have hDom : μ.restrict s ≤ ∑ i, μ.restrict (U i) := by
    have h := (Measure.restrict_mono_set μ hCover).trans
      (Measure.restrict_iUnion_le (μ := μ) (s := U))
    simpa only [Measure.sum_fintype] using h
  have hNorm (i : ι) : ‖f i‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ.restrict (U i) := by
    rw [show f i = (hM i).toLp g from Lp.ext
      ((hEq i).trans (hM i).coeFn_toLp.symm), norm_sq_toLp_eq_integral]
  calc
    _ ≤ ∫ x, ‖g x‖ ^ 2 ∂(∑ i, μ.restrict (U i)) :=
      integral_mono_measure hDom (Eventually.of_forall fun x => sq_nonneg ‖g x‖) hSum
    _ = _ := by
      rw [integral_finsetSum_measure (fun i _ => hfSquare i)]
      exact Finset.sum_congr rfl (fun i _ => (hNorm i).symm)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_L2_ae_eq_sq_le_sum_of_subset_iUnion
