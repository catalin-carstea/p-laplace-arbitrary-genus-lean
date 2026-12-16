import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Group.Basic

open Set Metric Finset

namespace PLaplaceGenus

/-- Local estimates uniform in a neighborhood of each compact-family
parameter give one positive perturbation radius and one estimate. -/
theorem exists_uniform_parameterBranch
    {X P Z : Type*} [MetricSpace X] [MetricSpace P] [NormedAddCommGroup Z]
    {I : Set X} (hI : IsCompact I) (A₀ : P) (z₀ : Z) (Spec : X → P → Z → Prop)
    (hLocal : ∀ x : I, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ y ∈ ball (x : X) r, ∀ A ∈ ball A₀ r,
        ∃ z, Spec y A z ∧ ‖z - z₀‖ ≤ C * dist A A₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ x ∈ I, ∀ A ∈ ball A₀ ε,
      ∃ z, Spec x A z ∧ ‖z - z₀‖ ≤ C * dist A A₀ := by
  classical
  choose r k hr hk hsolve using hLocal
  obtain ⟨s, hs⟩ := hI.elim_finite_subcover (fun x : I => ball (x : X) (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩)
  let R : Finset ℝ := insert 1 (s.image r)
  have hR : R.Nonempty := ⟨1, mem_insert_self ..⟩
  let ε := R.min' hR
  have hε : 0 < ε := by
    have hmem : ε ∈ R := min'_mem R hR
    rcases mem_insert.mp hmem with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨x, _, hx⟩ := mem_image.mp h
      rw [← hx]
      exact hr x
  let C : ℝ := ∑ x ∈ s, k x
  refine ⟨ε, C, hε, sum_nonneg (fun x _ => hk x), ?_⟩
  intro x hx A hA
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his, hxi⟩ := mem_iUnion.mp hi
  have hεi : ε ≤ r i := min'_le R _ (mem_insert_of_mem (mem_image_of_mem _ his))
  obtain ⟨z, hz, hbound⟩ := hsolve i x hxi A (ball_subset_ball hεi hA)
  have hki : k i ≤ C := single_le_sum (fun x _ => hk x) his
  exact ⟨z, hz, hbound.trans (mul_le_mul_of_nonneg_right hki dist_nonneg)⟩

#print axioms exists_uniform_parameterBranch

end PLaplaceGenus
