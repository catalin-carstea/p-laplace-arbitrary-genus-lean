import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Baire.Lemmas

open MeasureTheory Set

namespace PLaplaceGenus

lemma volume_realAxisSegment_eq_zero (a b : ℝ) :
    volume {z : ℂ | z.im = 0 ∧ z.re ∈ Icc a b} = 0 := by
  have h : {z : ℂ | z.im = 0 ∧ z.re ∈ Icc a b} =
      Complex.measurableEquivRealProd ⁻¹' (Icc a b ×ˢ ({0} : Set ℝ)) := by
    ext z
    simp [Complex.measurableEquivRealProd, and_comm]
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

theorem volume_image_Icc_eq_zero_of_differentiableOn {a b : ℝ} {γ : ℝ → ℂ}
    (hγ : DifferentiableOn ℝ γ (Icc a b)) : volume (γ '' Icc a b) = 0 := by
  set g : ℂ → ℂ := fun z => γ z.re with hg
  set S : Set ℂ := {z : ℂ | z.im = 0 ∧ z.re ∈ Icc a b} with hS
  have himg : γ '' Icc a b = g '' S := by
    ext w
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t : ℂ), ⟨by simp, by simpa using ht⟩, by simp [hg]⟩
    · rintro ⟨z, ⟨_, hz⟩, rfl⟩
      exact ⟨z.re, hz, rfl⟩
  have hd : DifferentiableOn ℝ g S := by
    have : DifferentiableOn ℝ (γ ∘ Complex.reCLM) S :=
      hγ.comp Complex.reCLM.differentiableOn (fun z (hz : z ∈ S) => hz.2)
    exact this
  rw [himg]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (volume_realAxisSegment_eq_zero a b)

theorem volume_image_Icc_eq_zero_of_contDiffOn {a b : ℝ} {γ : ℝ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) : volume (γ '' Icc a b) = 0 :=
  volume_image_Icc_eq_zero_of_differentiableOn (hγ.differentiableOn (by simp))

theorem volume_image_Icc_eq_zero_of_contDiff {a b : ℝ} {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ 1 γ) : volume (γ '' Icc a b) = 0 :=
  volume_image_Icc_eq_zero_of_contDiffOn hγ.contDiffOn

theorem interior_countable_union_curves_eq_empty {Z : Set ℂ} (hZ : Z.Countable)
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (γ : ι → ℝ → ℂ)
    (hγ : ∀ i ∈ s, ContDiffOn ℝ 1 (γ i) (Icc (a i) (b i))) :
    interior (Z ∪ ⋃ i ∈ s, γ i '' Icc (a i) (b i)) = ∅ := by
  have hnull : volume (Z ∪ ⋃ i ∈ s, γ i '' Icc (a i) (b i)) = 0 := by
    refine measure_union_null (hZ.measure_zero volume) ?_
    exact (measure_biUnion_null_iff s.countable_toSet).2 fun i hi =>
      volume_image_Icc_eq_zero_of_contDiffOn (hγ i hi)
  by_contra h
  have hpos : 0 < volume (interior (Z ∪ ⋃ i ∈ s, γ i '' Icc (a i) (b i))) :=
    isOpen_interior.measure_pos volume (nonempty_iff_ne_empty.2 h)
  exact hpos.ne' (measure_mono_null interior_subset hnull)

theorem dense_compl_countable_union_curves {Z : Set ℂ} (hZ : Z.Countable)
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (γ : ι → ℝ → ℂ)
    (hγ : ∀ i ∈ s, ContDiffOn ℝ 1 (γ i) (Icc (a i) (b i))) :
    Dense (Z ∪ ⋃ i ∈ s, γ i '' Icc (a i) (b i))ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  exact interior_countable_union_curves_eq_empty hZ s a b γ hγ

theorem dense_preimage_compl_of_isOpenMap {V N : Set ℂ} {f : ℂ → ℂ}
    (hV : IsOpen V) (hf : ∀ U ⊆ V, IsOpen U → IsOpen (f '' U))
    (hN : interior N = ∅) : V ⊆ closure {p | p ∈ V ∧ f p ∉ N} := by
  intro p hp
  rw [mem_closure_iff]
  intro U hU hpU
  have hUV : IsOpen (U ∩ V) := hU.inter hV
  have hopen := hf (U ∩ V) inter_subset_right hUV
  by_contra hne
  have hsub : f '' (U ∩ V) ⊆ N := by
    rintro _ ⟨q, hq, rfl⟩
    by_contra hqN
    exact hne ⟨q, hq.1, hq.2, hqN⟩
  have : f '' (U ∩ V) ⊆ interior N := interior_maximal hsub hopen
  rw [hN] at this
  exact (this ⟨p, ⟨hpU, hp⟩, rfl⟩ : f p ∈ (∅ : Set ℂ))

end PLaplaceGenus

#print axioms PLaplaceGenus.volume_image_Icc_eq_zero_of_contDiffOn
#print axioms PLaplaceGenus.volume_image_Icc_eq_zero_of_contDiff
#print axioms PLaplaceGenus.dense_compl_countable_union_curves
#print axioms PLaplaceGenus.dense_preimage_compl_of_isOpenMap
