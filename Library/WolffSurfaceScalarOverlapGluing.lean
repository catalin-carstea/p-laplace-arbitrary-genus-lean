import WolffSurfaceScalarGraphAssembly

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

/-- Almost-everywhere overlap agreement suffices to glue measurable scalar
residuals on finitely many physical chart patches. -/
theorem exists_measurable_surfaceScalar_of_ae_overlaps
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    (U : ι → Set M) (hU : ∀ i, MeasurableSet (U i))
    (f : ι → M → ℝ) (hf : ∀ i, Measurable (f i))
    (he : ∀ i j, f i =ᵐ[μ.restrict (U i ∩ U j)] f j) :
    ∃ g : M → ℝ, Measurable g ∧ ∀ i, g =ᵐ[μ.restrict (U i)] f i := by
  classical
  have h (s : Finset ι) : ∃ g : M → ℝ, Measurable g ∧ ∀ i ∈ s, g =ᵐ[μ.restrict (U i)] f i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, measurable_const, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g, hg, hgi⟩ := ih
      refine ⟨(U i).piecewise (f i) g, (hf i).piecewise (hU i) hg, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with heq | hj
      · subst j
        filter_upwards [ae_restrict_mem (μ := μ) (hU i)] with x hx
        exact Set.piecewise_eq_of_mem _ _ _ hx
      · have hOld := (ae_restrict_iff' (μ := μ) (hU j)).1 (hgi j hj)
        have hNew := (ae_restrict_iff' (μ := μ) ((hU i).inter (hU j))).1 (he i j)
        apply (ae_restrict_iff' (μ := μ) (hU j)).2
        filter_upwards [hOld, hNew] with x hxold hxnew hxj
        by_cases hxi : x ∈ U i
        · rw [Set.piecewise_eq_of_mem _ _ _ hxi]
          exact hxnew ⟨hxi, hxj⟩
        · rw [Set.piecewise_eq_of_notMem _ _ _ hxi]
          exact hxold hxj
  obtain ⟨g, hg, hge⟩ := h Finset.univ
  exact ⟨g, hg, fun i => hge i (Finset.mem_univ i)⟩

#print axioms exists_measurable_surfaceScalar_of_ae_overlaps
end PLaplaceGenus.Wolff
