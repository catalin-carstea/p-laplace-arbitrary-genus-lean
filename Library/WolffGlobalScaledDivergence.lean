import WolffAffineFrameRead
import WolffChartRemainderAssembly

noncomputable section
set_option maxHeartbeats 500000
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem chartVector_norm_sq_le_sum {Ω : Opens E} {k : ℕ} (u : ChartVector Ω k) :
    ‖u‖ ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := by
  let D : ℝ := ∑ i, ‖u i‖ ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu : ‖u‖ ≤ Real.sqrt D := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hD]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hu).trans_eq (Real.sq_sqrt hD)

/-- The common physical graph read for the postprocessed radial flux. -/
def physicalAfterFlux {Ω : Opens E} (h p : ℝ) (c : (Fin 2 × Fin 2) → E → ℝ)
    (q : E → ℝ) (u : ChartVector Ω 3) (x : E) : ℝ :=
  q x * ((p - 1) * Wkp.value 3 (u 0) x +
    h * ∑ i, ∑ j, c (i,j) x * chartDirectionalRead 2 (chartAxis j) (u i) x)

/-- In the normalized semiclassical norm the scaled frame divergence,
zeroth-order term and final multiplier send order three to order two.
The physical weak derivative receives its h factor from the affine read. -/
theorem exists_global_afterFlux_of_affine_cover
    {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ} (hh : 0 < h)
    (Q : WolffAffineRemainderCover Ω h ι) (p : ℝ)
    (c : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (B : ∀ i, ChartMultipliers (Q.rescaled i) 2 (Fin 2 × Fin 2) C)
    (M : ∀ i, ChartMultipliers (Q.rescaled i) 2 Unit K)
    (hB : ∀ i t x, (B i).coefficient t x = c t (affineDilation (Q.center i) h x))
    (hM : ∀ i x, (M i).coefficient () x = q (affineDilation (Q.center i) h x))
    (u : ChartVector Ω 3) :
    ∃ v : ChartH Ω 2,
      (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] physicalAfterFlux h p c q u ∧
      normalizedChartNorm h 2 v ≤ Real.sqrt (Q.overlap : ℝ) * (K * (|p - 1| + 4 * C)) *
        Real.sqrt (∑ j, normalizedChartNorm h 3 (u j) ^ 2) := by
  have hRead (j : Fin 2) (i : ι) :=
    exists_affineWkpRead (Q.center i) h hh.ne' (Q.image i) 3 (Wkp.restrictL (Q.phys_le i) 3 (u j))
  choose U hU using hRead
  let V (i : ι) := chartAfterFlux p (B i) (M i) (fun j => U j i)
  let F := physicalAfterFlux h p c q u
  have hVal (i : ι) :
      (Wkp.value 3 (U 0 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Q.rescaled i)]
        (Wkp.value 3 (u 0) : E → ℝ) ∘ affineDilation (Q.center i) h :=
    (hU 0 i).value.trans (eventuallyEq_comp_affineDilation_cover (Q.center i) h hh.ne'
      (Q.image i) (Wkp.value_restrictL_ae (Q.phys_le i) 3 (u 0)))
  have hDir (i : ι) (j k : Fin 2) :
      chartDirectionalRead 2 (chartAxis k) (U j i) =ᵐ[(volume : Measure E).restrict (Q.rescaled i)]
        fun x => h * chartDirectionalRead 2 (chartAxis k) (u j) (affineDilation (Q.center i) h x) := by
    have hg := (hU j i).chartDirectionalRead_ae (chartAxis k)
    have hr := eventuallyEq_comp_affineDilation_cover (Q.center i) h hh.ne' (Q.image i)
      (chartDirectionalRead_restrictL_ae (Q.phys_le i) 2 (chartAxis k) (u j))
    filter_upwards [hg, hr] with x hx hy
    rw [hx]
    exact congrArg (h * ·) hy
  have hDir' (i : ι) : ∀ᵐ x ∂(volume : Measure E).restrict (Q.rescaled i), ∀ j k : Fin 2,
      chartDirectionalRead 2 (chartAxis k) (U j i) x =
        h * chartDirectionalRead 2 (chartAxis k) (u j) (affineDilation (Q.center i) h x) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => hDir i j k
  have hV (i : ι) : (Wkp.value 2 (V i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Q.rescaled i)]
      F ∘ affineDilation (Q.center i) h := by
    filter_upwards [chartAfterFlux_value_ae p (B i) (M i) (fun j => U j i), hVal i, hDir' i]
      with x hx hv hd
    change Wkp.value 2 (chartAfterFlux p (B i) (M i) (fun j => U j i)) x = _
    rw [hx, hM i]
    simp only [F, physicalAfterFlux, Function.comp_apply, hv, hB i, hd, Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hPhys (i : ι) := exists_affineUndilationWkp_semiclassicalNormSq
    (Q.center i) h hh (Q.image i) 2 (V i)
  choose P _ hP hPN using hPhys
  have hPval (i : ι) : (Wkp.value 2 (P i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Q.phys i)] F :=
    eventuallyEq_of_affineDilation_image (Q.center i) h hh (Q.image i)
      ((hP i).value.symm.trans (hV i))
  obtain ⟨v, hv, hnv⟩ := exists_Wkp_of_finiteCover_semiclassical Q.phys Q.covers h 2 P hPval
  refine ⟨v, hv, ?_⟩
  let D := K * (|p - 1| + 4 * C)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hnv' : normalizedChartNorm h 2 v ^ 2 ≤ ∑ i, ‖V i‖ ^ 2 := by
    have H : normalizedChartNorm h 2 v ^ 2 =
        h⁻¹ ^ 2 * semiclassicalWkpNormSq h 2 v := by
      rw [normalizedChartNorm, mul_pow, Real.sq_sqrt (semiclassicalWkpNormSq_nonneg _ _ _)]
    rw [H]
    have h' : semiclassicalWkpNormSq h 2 v ≤ h ^ 2 * ∑ i, ‖V i‖ ^ 2 := by
      simpa only [hPN, Finset.mul_sum] using hnv
    exact (mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq (by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hh.ne', one_pow, one_mul])
  have hVS : ∑ i, ‖V i‖ ^ 2 ≤ D ^ 2 * ∑ j, ∑ i, ‖U j i‖ ^ 2 := by
    calc
      _ ≤ ∑ i, D ^ 2 * ∑ j, ‖U j i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_chartAfterFlux_le p hC hK (B i) (M i) (fun j => U j i)
        have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg _))).mpr h
        refine hsq.trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (chartVector_norm_sq_le_sum _) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have hUS : ∑ j, ∑ i, ‖U j i‖ ^ 2 ≤ (Q.overlap : ℝ) *
      ∑ j, normalizedChartNorm h 3 (u j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sum_normalized_reads_sq hh Q 3 (u j) (U j) (hU j)
  apply (sq_le_sq₀ (normalizedChartNorm_nonneg hh 2 v) (by positivity)).mp
  calc
    _ ≤ D ^ 2 * ((Q.overlap : ℝ) * ∑ j, normalizedChartNorm h 3 (u j) ^ 2) :=
      hnv'.trans (hVS.trans (mul_le_mul_of_nonneg_left hUS (sq_nonneg _)))
    _ = _ := by
      have h₀ : 0 ≤ (Q.overlap : ℝ) := by positivity
      have h₁ : 0 ≤ ∑ j, normalizedChartNorm h 3 (u j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp only [D, mul_pow, Real.sq_sqrt h₀, Real.sq_sqrt h₁]
      ring

#print axioms exists_global_afterFlux_of_affine_cover
end PLaplaceGenus.Wolff
