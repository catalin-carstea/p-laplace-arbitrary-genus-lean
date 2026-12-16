import SurfaceOrientationForm
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Two alternating area forms give the same orientation when one is a
strictly positive multiple of the other. -/
def SameOrientation (A B : V →L[ℝ] V →L[ℝ] ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ A = a • B

theorem skewForm_basis_expand (b : Module.Basis (Fin 2) ℝ V)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ v w, A v w = -A w v) (v w : V) :
    A v w = (b.repr v 0 * b.repr w 1 - b.repr v 1 * b.repr w 0) * A (b 0) (b 1) := by
  have hdiag (z : V) : A z z = 0 := by linarith [hA z z]
  calc
    A v w = A (∑ i, b.repr v i • b i) (∑ j, b.repr w j • b j) := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hdiag,
        mul_zero, zero_add, add_zero, hA (b 1) (b 0)]
      ring

theorem skewForm_nonzero_pair (b : Module.Basis (Fin 2) ℝ V)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ v w, A v w = -A w v) (hn : A ≠ 0) :
    A (b 0) (b 1) ≠ 0 := by
  intro h
  apply hn
  ext v w
  rw [skewForm_basis_expand b A hA v w, h, mul_zero]
  rfl

theorem sameOrientation_of_mul_pos (b : Module.Basis (Fin 2) ℝ V)
    (A B : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ v w, A v w = -A w v)
    (hB : ∀ v w, B v w = -B w v)
    (hp : 0 < A (b 0) (b 1) * B (b 0) (b 1)) :
    SameOrientation A B := by
  let a := A (b 0) (b 1)
  let c := B (b 0) (b 1)
  refine ⟨a / c, ?_, ?_⟩
  · rcases mul_pos_iff.mp hp with h | h
    · exact div_pos h.1 h.2
    · exact div_pos_of_neg_of_neg h.1 h.2
  · ext v w
    have hc : c ≠ 0 := by
      intro hz
      change 0 < a * c at hp
      simp [hz] at hp
    rw [smul_apply, smul_apply, smul_eq_mul, skewForm_basis_expand b A hA,
      skewForm_basis_expand b B hB]
    change _ * a = a / c * (_ * c)
    field_simp

/-- A nonvanishing continuous real coefficient retains the sign it has at
the initial end of an interval. -/
theorem mul_pos_of_continuousOn_nonzero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hzero : ∀ t ∈ Icc a b, f t ≠ 0) :
    0 < f a * f b := by
  have ha := hzero a (left_mem_Icc.mpr hab)
  have hb := hzero b (right_mem_Icc.mpr hab)
  by_contra! hn
  rcases lt_or_gt_of_ne ha with h | h
  · have hb' : 0 ≤ f b := nonneg_of_mul_nonpos_right hn h
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab hf ⟨h.le, hb'⟩
    exact hzero t ht hz
  · have hb' : f b ≤ 0 := nonpos_of_mul_nonpos_right hn h
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' hab hf ⟨hb', h.le⟩
    exact hzero t ht hz

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.sameOrientation_of_mul_pos
#print axioms PLaplaceGenus.SurfaceDouble.mul_pos_of_continuousOn_nonzero_Icc
