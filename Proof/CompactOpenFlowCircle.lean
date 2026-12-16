import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Connected.Clopen

noncomputable section

open Set Function
open scoped Topology

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [PreconnectedSpace M] [Nontrivial M]

/-- A continuous real flow with open orbit maps on a compact connected
space realizes that space as the circle obtained by dividing time by
the positive fundamental period. -/
theorem exists_circleHomeomorph_of_open_flow (Φ : Flow ℝ M)
    (hopen : ∀ x : M, IsOpenMap (fun t => Φ t x)) (x : M) :
    ∃ p : ℝ, 0 < p ∧ ∃ e : AddCircle p ≃ₜ M, ∀ t : ℝ, e t = Φ t x := by
  let f (t : ℝ) := Φ t x
  have hf : Continuous f := Φ.continuous continuous_id continuous_const
  have htranslate (s t : ℝ) : Φ (s+t) x = Φ s (Φ t x) := Φ.map_add' s t x
  have hdiff (s t : ℝ) (he : Φ s x = Φ t x) : Φ (s-t) x = x := by
    rw [sub_eq_add_neg, add_comm s, htranslate, he, ← htranslate, neg_add_cancel, Φ.map_zero_apply]
  have hOrb (y : M) : IsOpen (range (fun t : ℝ => Φ t y)) := (hopen y).isOpen_range
  have hcomp : (range f)ᶜ = ⋃ y : ((range f)ᶜ : Set M), range (fun t : ℝ => Φ t y) := by
    ext y
    constructor
    · intro hy
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨0, Φ.map_zero_apply _⟩⟩
    · rintro hy
      obtain ⟨z,t,rfl⟩ := mem_iUnion.mp hy
      intro he
      obtain ⟨s,hs⟩ := he
      apply z.property
      refine ⟨-t+s, ?_⟩
      change Φ s x = Φ t z at hs
      change Φ (-t+s) x = z
      rw [htranslate, hs, ← Φ.map_add', neg_add_cancel, Φ.map_zero_apply]
  have hco : IsOpen (range f)ᶜ := by
    rw [hcomp]
    exact isOpen_iUnion fun y => hOrb y
  have hfull : range f = univ :=
    (show IsClopen (range f) from ⟨isOpen_compl_iff.mp hco, hOrb x⟩).eq_univ (range_nonempty f)
  have hSurj : Surjective f := range_eq_univ.mp hfull
  let _ := Φ.toAddAction
  let S := AddAction.stabilizer ℝ x
  have hClosed : IsClosed (S : Set ℝ) := isClosed_eq hf continuous_const
  have hDense : ¬ Dense (S : Set ℝ) := by
    intro hdense
    have hc : (S : Set ℝ) = univ := hClosed.closure_eq.symm.trans hdense.closure_eq
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨t,ht⟩ := hSurj y
    have hs : t ∈ S := by change t ∈ (S : Set ℝ); rw [hc]; trivial
    exact hy (ht.symm.trans hs)
  have hBot : S ≠ ⊥ := by
    intro he
    have hInj : Injective f := by
      intro s t hst
      have hs : s-t ∈ S := hdiff s t hst
      rw [he, AddSubgroup.mem_bot] at hs
      exact sub_eq_zero.mp hs
    let e : ℝ ≃ₜ M :=
      (Equiv.ofBijective f ⟨hInj,hSurj⟩).toHomeomorphOfContinuousOpen hf (hopen x)
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) e.symm.compactSpace
  obtain ⟨p,hp,hS⟩ := show ∃ p > (0 : ℝ), S = AddSubgroup.zmultiples p by
    obtain ⟨r,hr⟩ := (S.isAddCyclic_iff_exists_zmultiples_eq).1
      ((S.dense_or_isCyclic).resolve_left hDense)
    replace hr := hr.symm
    have hr0 : r ≠ 0 := fun h => hBot (by simpa [h] using hr)
    rcases lt_or_gt_of_ne hr0 with h | h
    · exact ⟨-r, neg_pos.mpr h, by simpa only [AddSubgroup.zmultiples_neg] using hr⟩
    · exact ⟨r,h,hr⟩
  have hmem : p ∈ S := by
    rw [hS]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩
  have hper : Periodic f p := fun t => by
    change Φ (t+p) x = Φ t x
    rw [htranslate, show Φ p x = x from hmem]
  let _ : Fact (0 < p) := ⟨hp⟩
  let g : AddCircle p → M := hper.lift
  have hgcoe (t : ℝ) : g t = f t := rfl
  have hg : Continuous g := (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hf
  have hgs : Surjective g := fun y => by
    obtain ⟨t,ht⟩ := hSurj y
    exact ⟨t,ht⟩
  have hgi : Injective g := by
    intro y z
    obtain ⟨s,rfl⟩ : ∃ s : ℝ, (s : AddCircle p) = y := QuotientAddGroup.mk_surjective y
    obtain ⟨t,rfl⟩ : ∃ t : ℝ, (t : AddCircle p) = z := QuotientAddGroup.mk_surjective z
    intro he
    have hs : t-s ∈ S := hdiff t s he.symm
    rw [hS] at hs
    exact QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa only [neg_sub] using (AddSubgroup.zmultiples p).neg_mem hs)
  exact ⟨p,hp,(Equiv.ofBijective g ⟨hgi,hgs⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap,hgcoe⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_circleHomeomorph_of_open_flow
