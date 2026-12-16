import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.Separation.Hausdorff

noncomputable section

open Set Filter MeasureTheory Metric Topology unitInterval
open scoped Topology

namespace PLaplaceGenus.PeriodTopology

variable {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A cycle is represented by a continuous unit-interval loop. Its
parameter measure uses Lebesgue measure on that interval. -/
structure Cycle (K : Type*) [TopologicalSpace K] where
  path : C(I, K)
  closes : path 0 = path 1

namespace Cycle

def extend (g : Cycle K) : C(ℝ, K) := g.path.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

def parameterMeasure (g : Cycle K) : Measure K :=
  Measure.map g.extend (volume.restrict (Icc (0 : ℝ) 1))

instance (g : Cycle K) : IsFiniteMeasure g.parameterMeasure := by
  let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  exact Measure.isFiniteMeasure_map (volume.restrict (Icc (0 : ℝ) 1)) g.extend

omit [MeasurableSpace K] [BorelSpace K] in
theorem extend_mem_range (g : Cycle K) (t : ℝ) : g.extend t ∈ range g.path :=
  ⟨_, rfl⟩

theorem parameterMeasure_null_of_disjoint (g : Cycle K) {U : Set K}
    (hU : IsOpen U) (hdis : Disjoint U (range g.path)) : g.parameterMeasure U = 0 := by
  rw [parameterMeasure, Measure.map_apply g.extend.continuous.measurable hU.measurableSet]
  have hpre : g.extend ⁻¹' U = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro t ht
    exact Set.disjoint_left.mp hdis ht (g.extend_mem_range t)
  rw [hpre, measure_empty]

/-- Every interior parameter maps into the support of the actual
push-forward cycle measure. -/
theorem extend_mem_parameterSupport (g : Cycle K) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    g.extend t ∈ g.parameterMeasure.support := by
  rw [(nhds_basis_opens (g.extend t)).mem_measureSupport]
  rintro U ⟨hUx, hU⟩
  have hpre : g.extend ⁻¹' U ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 t :=
    inter_mem (g.extend.continuous.continuousAt.eventually (hU.mem_nhds hUx))
      (isOpen_Ioo.mem_nhds ht)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  rw [parameterMeasure, Measure.map_apply g.extend.continuous.measurable hU.measurableSet,
    Measure.restrict_apply (g.extend.continuous.measurable hU.measurableSet)]
  have hs : Ioo (t - r) (t + r) ⊆ (g.extend ⁻¹' U) ∩ Icc (0 : ℝ) 1 := by
    intro y hy
    have hball' : y ∈ ball t r := by rwa [Real.ball_eq_Ioo]
    exact ⟨(hball hball').1, Ioo_subset_Icc_self (hball hball').2⟩
  exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith) : 
    0 < volume (Ioo (t - r) (t + r))).trans_le (measure_mono hs)

end Cycle

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.Cycle.extend_mem_parameterSupport
