-- Backport of `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le` from
-- `Mathlib/MeasureTheory/Function/ContinuousMapDense.lean` of Mathlib a7bad5ae (Tau Ceti 66dd4d8).
-- In the project's Mathlib 2ddf59c8 the theorem of the same name carries the extra hypothesis
-- `[NormalSpace α]`, so this version (proof: upstream) is declared under the primed name
-- `MemLp.exists_hasCompactSupport_eLpNorm_sub_le'`, without `NormalSpace`.
module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

open scoped ENNReal NNReal Topology
open MeasureTheory TopologicalSpace Set

namespace MeasureTheory

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
variable {E : Type*} [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} [NormedSpace ℝ E]

/-- From `Mathlib/MeasureTheory/Function/ContinuousMapDense.lean` (Mathlib a7bad5ae), without
`NormalSpace`; primed because the old Mathlib has a `NormalSpace` version of the same name. -/
theorem MemLp.exists_hasCompactSupport_eLpNorm_sub_le'
    [R1Space α] [WeaklyLocallyCompactSpace α] [μ.Regular]
    (hp : p ≠ ∞) {f : α → E} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : α → E, HasCompactSupport g ∧ eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ MemLp g p μ := by
  simp_rw [and_comm (a := HasCompactSupport _), and_assoc]
  refine hf.induction_dense hp _ (fun c t ht htμ ε hε ↦ ?_)
    (fun _ _ ⟨hf, hf', hf''⟩ ⟨hg, hg', hg''⟩ ↦ ⟨hf.add hg, hf'.add hg', hf''.add hg''⟩) hε
  obtain ⟨δ, δpos, hδ⟩ := exists_Lp_half E μ p hε
  obtain ⟨η, ηpos, hη⟩ := exists_eLpNorm_indicator_le (μ := μ) hp c δpos.ne'
  have hη' : (η : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ηpos.ne'
  obtain ⟨s, st, s_compact, s_closed, hs⟩ := ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη'
  obtain ⟨V, sV, V_open, -, hV⟩ :=
    s_closed.measurableSet.exists_isOpen_sdiff_lt (measure_ne_top_of_subset st htμ.ne) hη'
  obtain ⟨g, hgs, hgV, g_support, hg_range⟩ := exists_continuous_one_zero_of_isCompact s_compact
    V_open.isClosed_compl (disjoint_compl_right_iff_subset.mpr sV)
  have gc_cont : Continuous fun x ↦ g x • c := by fun_prop
  have gc_support : HasCompactSupport fun x ↦ g x • c := g_support.smul_right
  have gc_bd x : ‖g x • c - s.indicator (fun _ ↦ c) x‖ ≤ ‖(V \ s).indicator (fun _ ↦ c) x‖ := by
    by_cases hxs : x ∈ s
    · simp [hgs hxs, hxs]
    by_cases hxV : x ∈ V
    · simpa [hxs, hxV, norm_smul, abs_of_nonneg (hg_range x).1] using
        mul_le_of_le_one_left (norm_nonneg c) (hg_range x).2
    · simp [hgV hxV, hxs, hxV]
  have I1 : eLpNorm ((g · • c) - s.indicator fun _ ↦ c) p μ ≤ δ := calc
    _ ≤ eLpNorm ((V \ s).indicator fun x ↦ c) p μ :=
      eLpNorm_mono (by fun_prop (disch := exact s_closed.measurableSet)) gc_bd
    _ ≤ _ := hη _ hV.le (V_open.measurableSet.diff s_closed.measurableSet).nullMeasurableSet
  have I2 : eLpNorm ((s.indicator fun _ ↦ c) - t.indicator fun _ ↦ c) p μ ≤ δ := by
    rw [eLpNorm_sub_comm, ← indicator_sdiff st]
    exact hη _ hs.le (ht.diff s_closed.measurableSet).nullMeasurableSet
  exact ⟨fun x ↦ g x • c, by simpa using (hδ _ _ I1 I2).le,
    gc_cont, gc_cont.memLp_of_hasCompactSupport gc_support, gc_support⟩

end MeasureTheory
