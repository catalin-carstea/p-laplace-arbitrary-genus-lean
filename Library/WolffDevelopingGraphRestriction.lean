import WolffChartGraphRestriction
import WolffDevelopingScalarAtlas
import WolffSurfaceRemainderGraphBound

noncomputable section

set_option maxHeartbeats 1600000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

/-- Restrict a developing Sobolev graph along matched sheets and a
contractive restriction of the physical L² values. The output includes
the exact Euclidean weak-graph restrictions. The larger chart reads may
come from local interior regularity on a proper subset of its physical
L² domain. -/
theorem exists_developingAtlas_graph_restrict
    {M Y ι : Type*} [MeasurableSpace M] [MeasurableSpace Y] [Fintype ι]
    {μ : Measure M} {ν : Measure Y} {Ω U : ι → Opens E}
    (A : DevelopingScalarAtlas μ Ω) (read : ι → E → Y)
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    {L : ∀ i, Lp ℝ 2 ν →L[ℝ] ChartValue (U i)}
    (hJ : ∀ u i, (J i u : E → ℝ) =ᵐ[(Vol).restrict (Ω i)] (u : M → ℝ) ∘ A.read i)
    (hL : ∀ u i, (L i u : E → ℝ) =ᵐ[(Vol).restrict (U i)] (u : Y → ℝ) ∘ read i)
    (hΩ : ∀ i, Ω i ≤ U i) (f : M → Y)
    (hread : ∀ i, EqOn (read i) (f ∘ A.read i) (Ω i))
    (pull : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ)
    (hpull : ∀ u, ‖pull u‖ ≤ ‖u‖)
    (hvalue : ∀ u, (pull u : M → ℝ) =ᵐ[μ] (u : Y → ℝ) ∘ f)
    (k : ℕ) :
    ∃ R : ChartSobolevGraph U k L →L[ℝ] ChartSobolevGraph Ω k J,
      ∀ u, (R u).val.1 = pull u.val.1 ∧
        (∀ i, (R u).val.2 i = Wkp.restrictL (hΩ i) k (u.val.2 i)) ∧
        ∀ h : ℝ, 0 < h → normalizedSurfaceGraphNorm h (R u) ≤ normalizedSurfaceGraphNorm h u := by
  have hcompat (u : ChartSobolevGraph U k L) (i : ι) :
      Wkp.value k (Wkp.restrictL (hΩ i) k (u.val.2 i)) = J i (pull u.val.1) := by
    apply Lp.ext
    have hw := mem_chartSobolevGraph_iff.mp u.property i
    have hj := Wkp.value_restrictL_ae (hΩ i) k (u.val.2 i)
    rw [hw] at hj
    have hMap : (pull u.val.1 : M → ℝ) =ᵐ[Measure.map (A.read i) ((Vol).restrict (Ω i))]
        (u.val.1 : Y → ℝ) ∘ f := by
      rw [(A.chartMeasure i).map_eq]
      exact ae_mono Measure.restrict_le_self (hvalue u.val.1)
    have hPull : (pull u.val.1 : M → ℝ) ∘ A.read i =ᵐ[(Vol).restrict (Ω i)]
        ((u.val.1 : Y → ℝ) ∘ f) ∘ A.read i :=
      ae_of_ae_map (A.chartMeasure i).aemeasurable hMap
    have hRead : (u.val.1 : Y → ℝ) ∘ read i =ᵐ[(Vol).restrict (Ω i)]
        ((u.val.1 : Y → ℝ) ∘ f) ∘ A.read i :=
      (ae_restrict_mem (Ω i).isOpen.measurableSet).mono fun x hx =>
        congrArg (u.val.1 : Y → ℝ) (hread i hx)
    have hLoc : (L i u.val.1 : E → ℝ) =ᵐ[(Vol).restrict (Ω i)] (u.val.1 : Y → ℝ) ∘ read i :=
      ae_restrict_of_ae_restrict_of_subset (hΩ i) (hL u.val.1 i)
    exact hj.trans (hLoc.trans (hRead.trans (hPull.symm.trans (hJ (pull u.val.1) i).symm)))
  have hex := exists_chartSobolevGraph_restrict hΩ pull hpull hcompat
  refine Exists.elim hex (fun R hR => ⟨R, fun u => ⟨(hR u).1, ?_, ?_⟩⟩)
  · intro i
    apply Wkp.ext k
    exact (mem_chartSobolevGraph_iff.mp (R u).property i).trans
      ((congrArg (J i) (hR u).1).trans (hcompat u i).symm)
  · intro h hh
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((hR u).2 h)) (inv_nonneg.mpr hh.le)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_developingAtlas_graph_restrict
