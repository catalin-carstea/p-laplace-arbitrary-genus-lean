import WolffChartSobolevGraphNorm
import WolffFiniteL2Cover

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The scalar L² value is bounded directly by the semiclassical graph
norm, with no negative power of the scale. -/
theorem sq_norm_value_le_semiclassicalWkpNormSq {Ω : Opens E} (h : ℝ) (k : ℕ)
    (u : AffineSobolevSpace Ω k) : ‖Wkp.value k u‖ ^ 2 ≤ semiclassicalWkpNormSq h k u := by
  induction k with
  | zero => rw [semiclassicalWkpNormSq]
  | succ k ih =>
    rw [semiclassicalWkpNormSq, Wkp.value_succ]
    exact (ih (Wkp.lowerOrder k u)).trans (le_add_of_nonneg_right (by positivity))

/-- Assemble actual chart readings of a single measurable scalar into the
compatible surface Sobolev graph. The measure-preserving conditions are
for adapted coordinate maps restricted to their physical chart patches. -/
theorem exists_surfaceScalarGraph_of_adapted_chart_representatives
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    (Ω : ι → Opens E) (U : ι → Set M) (read : ι → E → M)
    (hCover : (univ : Set M) ⊆ ⋃ i, U i)
    (hMap : ∀ i, MeasurePreserving (read i) ((volume : Measure E).restrict (Ω i))
      (μ.restrict (U i)))
    (J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ read i)
    (h : ℝ) (k : ℕ) (g : M → ℝ) (hg : Measurable g)
    (u : ChartSobolevProduct Ω k)
    (hu : ∀ i, (Wkp.value k (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      g ∘ read i) :
    ∃ v : ChartSobolevGraph Ω k J, (v.val.1 : M → ℝ) =ᵐ[μ] g ∧ v.val.2 = u ∧
      chartSobolevGraphNormSq h v ≤ 2 * ∑ i, semiclassicalWkpNormSq h k (u i) := by
  have hLocal (i : ι) : MemLp g 2 (μ.restrict (U i)) := by
    rw [← (hMap i).map_eq]
    exact (memLp_map_measure_iff hg.aestronglyMeasurable (hMap i).aemeasurable).2
      ((Lp.memLp (Wkp.value k (u i))).ae_eq (hu i))
  let f (i : ι) := (hLocal i).toLp g
  have hS := exists_L2_ae_eq_sq_le_sum_of_subset_iUnion hCover f
    (fun i => (hLocal i).coeFn_toLp)
  rw [Measure.restrict_univ] at hS
  obtain ⟨v, hv, hvN⟩ := hS
  have hJV (i : ι) : Wkp.value k (u i) = J i v := by
    apply Lp.ext
    have hv' : (v : M → ℝ) =ᵐ[μ.restrict (U i)] g :=
      ae_mono (Measure.restrict_le_self) hv
    have hmap : (v : M → ℝ) =ᵐ[Measure.map (read i) ((volume : Measure E).restrict (Ω i))] g := by
      rw [(hMap i).map_eq]
      exact hv'
    have hcomp : (v : M → ℝ) ∘ read i =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ read i :=
      ae_of_ae_map (hMap i).aemeasurable hmap
    exact (hu i).trans (hcomp.symm.trans (hJ v i).symm)
  have hGraph : (v, u) ∈ ChartSobolevGraph Ω k J := mem_chartSobolevGraph_iff.mpr hJV
  refine ⟨⟨(v, u), hGraph⟩, hv, rfl, ?_⟩
  have hNorm (i : ι) : ‖f i‖ ^ 2 = ‖Wkp.value k (u i)‖ ^ 2 := by
    have hC : MemLp (g ∘ read i) 2 ((volume : Measure E).restrict (Ω i)) :=
      (Lp.memLp (Wkp.value k (u i))).ae_eq (hu i)
    have he : Wkp.value k (u i) = hC.toLp (g ∘ read i) :=
      Lp.ext ((hu i).trans hC.coeFn_toLp.symm)
    rw [he, norm_sq_toLp_eq_integral, norm_sq_toLp_eq_integral, ← (hMap i).map_eq,
      integral_map (hMap i).aemeasurable (hg.norm.pow_const 2).aestronglyMeasurable]
    rfl
  have hN : ‖v‖ ^ 2 ≤ ∑ i, semiclassicalWkpNormSq h k (u i) := by
    refine hvN.trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hNorm i]
    exact sq_norm_value_le_semiclassicalWkpNormSq h k (u i)
  unfold chartSobolevGraphNormSq
  change ‖v‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (u i) ≤ _
  linarith

#print axioms exists_surfaceScalarGraph_of_adapted_chart_representatives
end PLaplaceGenus.Wolff
