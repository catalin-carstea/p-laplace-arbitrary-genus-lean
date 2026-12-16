import ReflectionCanonicalGraph
open MeasureTheory
open scoped ENNReal
namespace PLaplaceGenus
abbrev P := WithLp 2 (ℝ × ℝ)
noncomputable def normalUnit : P := WithLp.toLp 2 (1,0)
noncomputable def tangentUnit : P := WithLp.toLp 2 (0,1)

/-- A matrix-valued function on the normal-first plane is L² whenever each of its
four coordinate entries is L². -/
theorem memLp_operator_of_four_entries {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (H : X → P →L[ℝ] P)
    (h00 : MemLp (fun x => (H x normalUnit).fst) 2 μ)
    (h01 : MemLp (fun x => (H x tangentUnit).fst) 2 μ)
    (h10 : MemLp (fun x => (H x normalUnit).snd) 2 μ)
    (h11 : MemLp (fun x => (H x tangentUnit).snd) 2 μ) : MemLp H 2 μ := by
  let q0 : P →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let q1 : P →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ
  let A00 : P →L[ℝ] P := q0.smulRight normalUnit
  let A01 : P →L[ℝ] P := q1.smulRight normalUnit
  let A10 : P →L[ℝ] P := q0.smulRight tangentUnit
  let A11 : P →L[ℝ] P := q1.smulRight tangentUnit
  have hm00 := (ContinuousLinearMap.toSpanSingleton ℝ A00).comp_memLp' h00
  have hm01 := (ContinuousLinearMap.toSpanSingleton ℝ A01).comp_memLp' h01
  have hm10 := (ContinuousLinearMap.toSpanSingleton ℝ A10).comp_memLp' h10
  have hm11 := (ContinuousLinearMap.toSpanSingleton ℝ A11).comp_memLp' h11
  have hm := ((hm00.add hm01).add hm10).add hm11
  apply hm.ae_eq
  filter_upwards [] with x
  apply ContinuousLinearMap.ext
  intro v
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · have hv : v = v.fst • normalUnit + v.snd • tangentUnit := by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext <;> simp [normalUnit, tangentUnit]
    have hV : H x v = v.fst • H x normalUnit + v.snd • H x tangentUnit := by
      calc
        H x v = H x (v.fst • normalUnit + v.snd • tangentUnit) := congrArg _ hv
        _ = _ := by rw [map_add, map_smul, map_smul]
    rw [hV]
    simp [A00, A01, A10, A11, q0, q1, normalUnit, tangentUnit, mul_comm]
  · have hv : v = v.fst • normalUnit + v.snd • tangentUnit := by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext <;> simp [normalUnit, tangentUnit]
    have hV : H x v = v.fst • H x normalUnit + v.snd • H x tangentUnit := by
      calc
        H x v = H x (v.fst • normalUnit + v.snd • tangentUnit) := congrArg _ hv
        _ = _ := by rw [map_add, map_smul, map_smul]
    rw [hV]
    simp [A00, A01, A10, A11, q0, q1, normalUnit, tangentUnit, mul_comm]

#print axioms memLp_operator_of_four_entries
end PLaplaceGenus
