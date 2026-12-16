import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

open Set CategoryTheory Limits Topology Topology.RelCWComplex TauCeti
open scoped BigOperators

universe u

namespace PLaplaceGenus

variable {X ι : Type u} [TopologicalSpace X]

/-- The actual pushout attaching one closed two-disk along each of the
given boundary maps. -/
abbrev AttachDisks (a : ι → C(TopCat.diskBoundary.{u} 2, X)) : TopCat.{u} :=
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  relCWAdjunctionSpace
    (univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
    (sigmaDiskAttachingMap (n := fun _ : ι => 2) a)

def attachDisksBase (a : ι → C(TopCat.diskBoundary.{u} 2, X)) : C(X, AttachDisks a) :=
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  (pushout.inr (relCWBaseInclusion (univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2))))
    (TopCat.ofHom (sigmaDiskAttachingMap (n := fun _ : ι => 2) a))).hom

theorem isClosedEmbedding_attachDisksBase
    (a : ι → C(TopCat.diskBoundary.{u} 2, X)) :
    IsClosedEmbedding (attachDisksBase a) := by
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  exact isClosedEmbedding_pushout_inr_relCWBaseInclusion
    (C := univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
    (a := sigmaDiskAttachingMap (n := fun _ : ι => 2) a)

def attachDisksDisk (a : ι → C(TopCat.diskBoundary.{u} 2, X)) (i : ι) :
    C(TopCat.disk.{u} 2, AttachDisks a) := by
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  let C := (univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
  have hc : Continuous (fun x : TopCat.disk.{u} 2 => (⟨i,x⟩ : Σ _ : ι, TopCat.disk.{u} 2)) :=
    @continuous_sigmaMk ι (fun _ : ι => TopCat.disk.{u} 2) (fun _ => inferInstance) i
  let j : C(TopCat.disk.{u} 2,C) := ⟨fun x => ⟨⟨i,x⟩, mem_univ _, mem_univ _⟩, hc.subtype_mk _⟩
  exact (pushout.inl (relCWBaseInclusion C)
    (TopCat.ofHom (sigmaDiskAttachingMap (n := fun _ : ι => 2) a))).hom.comp j

/-- At a point of the boundary of the indexed disk the pushout makes
exactly the identification prescribed by the supplied attaching map. -/
theorem attachDisksDisk_boundary (a : ι → C(TopCat.diskBoundary.{u} 2, X))
    (i : ι) (s : TopCat.diskBoundary.{u} 2) :
    attachDisksDisk a i (TopCat.diskBoundaryInclusion 2 s) = attachDisksBase a (a i s) := by
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  let C := (univ.sigma fun _ : ι => (univ : Set (TopCat.disk.{u} 2)))
  let H := sigmaDiskAttachingMap (n := fun _ : ι => 2) a
  let q := (sigmaDiskBoundaryHomeomorph (fun _ : ι => 2)).symm ⟨i,s⟩
  have h := ConcreteCategory.congr_hom
    (pushout.condition (f := relCWBaseInclusion C) (g := TopCat.ofHom H)) q
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  have hq : H q = a i s := sigmaDiskAttachingMap_apply a i s
  rw [show (TopCat.ofHom H) q = a i s from hq] at h
  have hv : (relCWBaseInclusion C).hom q =
      (⟨⟨i,TopCat.diskBoundaryInclusion 2 s⟩, mem_univ _, mem_univ _⟩ : C) := by
    apply Subtype.ext
    exact coe_sigmaDiskBoundaryHomeomorph_symm_apply (fun _ : ι => 2) ⟨i,s⟩
  rw [hv] at h
  simpa only [attachDisksDisk, attachDisksBase, ContinuousMap.comp_apply, ContinuousMap.coe_mk, C, H] using h

private theorem support_cwEulerChar_term_finite {Y : Type u} [TopologicalSpace Y]
    (C : Set Y) [CWComplex C] [RelCWComplex.Finite C] :
    (Function.support fun n : ℕ => (-1 : ℤ)^n * Nat.card (cell C n)).Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  apply (finite_Iio N).subset
  intro n hn
  by_contra h
  have : IsEmpty (cell C n) := hN n (le_of_not_gt h)
  exact hn (by simp)

private theorem card_twoCellFiber [Fintype ι] (m : ℕ) :
    Nat.card {_i : ι // (2 : ℕ) = m} = if m = 2 then Fintype.card ι else 0 := by
  split_ifs with h
  · subst m
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ : ι => (2 : ℕ) = 2) (fun _ => rfl))).trans
      Nat.card_eq_fintype_card
  · have : IsEmpty {_i : ι // (2 : ℕ) = m} := ⟨fun i => h i.property.symm⟩
    exact Nat.card_of_isEmpty

/-- One two-dimensional cap per index adds exactly the number of
indices to the Euler characteristic. The base is allowed to have
finite CW type, and the actual attaching maps need only be continuous. -/
theorem exists_finiteCWType_eulerChar_attachDisks [Fintype ι] [FiniteCWType X]
    (a : ι → C(TopCat.diskBoundary.{u} 2, X)) :
    ∃ h : FiniteCWType (AttachDisks a),
      @eulerChar (AttachDisks a) _ h = eulerChar X + Fintype.card ι := by
  classical
  obtain ⟨W,_,_,_,_,⟨e⟩⟩ := FiniteCWType.exists_homotopyEquiv_univ X
  let _ := sigmaDiskRelCWComplex (fun _ : ι => 2)
  obtain ⟨b,hb,_,Φ,_⟩ := e.symm.exists_homotopyEquiv_sigmaDiskAdjunction (n := fun _ : ι => 2) a
  let T := AttachDisks b
  let _ : CWComplex (univ : Set T) := sigmaDiskAdjunctionCWComplex (fun _ : ι => 2) b hb
  let _ : RelCWComplex.Finite (univ : Set T) :=
    finite_sigmaDiskAdjunctionCWComplex (fun _ : ι => 2) b hb
  let _ : T2Space T := inferInstance
  let _ : FiniteCWType T := (Homeomorph.Set.univ T).symm.finiteCWType
  let hcap : FiniteCWType (AttachDisks a) := Φ.symm.finiteCWType
  let _ := hcap
  have hsum (n : ℕ) :
      Nat.card (cell (univ : Set T) n) =
        Nat.card (cell (univ : Set W) n) + if n = 2 then Fintype.card ι else 0 := by
    let _ : Finite (cell (univ : Set W) n) := RelCWComplex.FiniteType.finite_cell n
    rw [Nat.card_congr (sigmaDiskAdjunctionCWComplexCellEquiv (fun _ : ι => 2) b hb n),
      Nat.card_sum, card_twoCellFiber (ι := ι)]
  let f (n : ℕ) : ℤ := (-1 : ℤ)^n * Nat.card (cell (univ : Set W) n)
  let g (n : ℕ) : ℤ := if n = 2 then (Fintype.card ι : ℤ) else 0
  have hf : (Function.support f).Finite := support_cwEulerChar_term_finite _
  have hg : (Function.support g).Finite := (finite_singleton 2).subset fun n hn => by
    by_contra h
    apply hn
    simp [g, show n ≠ 2 from h]
  have hfg : cwEulerChar (univ : Set T) = ∑ᶠ n : ℕ, (f n + g n) := by
    rw [cwEulerChar_def]
    apply finsum_congr
    intro n
    rw [hsum, Nat.cast_add, mul_add]
    by_cases hn : n = 2
    · subst n
      norm_num [f,g]
    · simp [f,g,hn]
  refine ⟨hcap, ?_⟩
  calc
    @eulerChar (AttachDisks a) _ hcap = eulerChar T := Φ.symm.eulerChar_eq
    _ = cwEulerChar (univ : Set T) := eulerChar_eq_cwEulerChar (Homeomorph.Set.univ T).symm.toHomotopyEquiv
    _ = cwEulerChar (univ : Set W) + Fintype.card ι := by
      rw [hfg, finsum_add_distrib hf hg, cwEulerChar_def]
      rw [finsum_eq_single g 2 (fun n hn => by simp [g,hn])]
      rfl
    _ = eulerChar X + Fintype.card ι := by
      rw [eulerChar_eq_cwEulerChar (e.trans (Homeomorph.Set.univ W).symm.toHomotopyEquiv)]

end PLaplaceGenus

#print axioms PLaplaceGenus.isClosedEmbedding_attachDisksBase
#print axioms PLaplaceGenus.attachDisksDisk_boundary
#print axioms PLaplaceGenus.exists_finiteCWType_eulerChar_attachDisks
