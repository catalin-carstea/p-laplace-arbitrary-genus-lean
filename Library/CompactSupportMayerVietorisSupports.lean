import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.Topology.Sets.Compacts
import Mathlib.Topology.Sets.Opens

noncomputable section

open Set CategoryTheory TopologicalSpace Topology

namespace PLaplaceGenus

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Transport a compact support in an open subset to its ambient space. -/
def compactOpenImage (U : Opens X) (K : Compacts U) : Compacts X :=
  K.map Subtype.val continuous_subtype_val

theorem compactOpenImage_subset (U : Opens X) (K : Compacts U) :
    (compactOpenImage U K : Set X) ⊆ U := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem monotone_compactOpenImage (U : Opens X) :
    Monotone (compactOpenImage U) := by
  intro K L hKL z hz
  exact Set.image_mono hKL hz

theorem exists_compactOpenImage_eq (U : Opens X) (K : Compacts X) (hK : (K : Set X) ⊆ U) :
    ∃ K' : Compacts U, compactOpenImage U K' = K := by
  have hr : range (Subtype.val : U → X) = (U : Set X) := Subtype.range_coe
  have hk := (Compacts.range_map (IsEmbedding.subtypeVal (p := (· ∈ U))).isInducing).ge
    (show (K : Set X) ⊆ range (Subtype.val : U → X) from hr.symm ▸ hK)
  exact hk

variable (U V : Opens X)

/-- A pair of compact supports in the two opens, ordered by enlargement. -/
structure CompactSupportPair where
  left : Compacts U
  right : Compacts V

instance : Preorder (CompactSupportPair U V) :=
  Preorder.lift (fun p => (p.left,p.right) : CompactSupportPair U V → Compacts U × Compacts V)

instance : IsDirectedOrder (CompactSupportPair U V) where
  directed a b := ⟨⟨a.left ⊔ b.left,a.right ⊔ b.right⟩,⟨le_sup_left,le_sup_left⟩,
    ⟨le_sup_right,le_sup_right⟩⟩

/-- The compact support of the union term of the relative Mayer–Vietoris
sequence attached to a pair of local supports. -/
def compactSupportUnion (p : CompactSupportPair U V) : Compacts X :=
  compactOpenImage U p.left ⊔ compactOpenImage V p.right

theorem monotone_compactSupportUnion :
    Monotone (compactSupportUnion U V) := by
  intro p p' hp
  exact sup_le_sup (monotone_compactOpenImage U hp.left) (monotone_compactOpenImage V hp.right)

/-- Compactness of supports makes the union of two local support indices
cofinal in the support indices of a two-open cover. -/
theorem final_compactSupportUnion [T2Space X] (hUV : U ⊔ V = ⊤) :
    (monotone_compactSupportUnion U V).functor.Final := by
  apply (Monotone.final_functor_iff _).mpr
  intro K
  have h : (K : Set X) ⊆ (U : Set X) ∪ (V : Set X) := by
    rw [← Opens.coe_sup,hUV,Opens.coe_top]
    exact subset_univ _
  obtain ⟨S,T,hS,hT,hsU,htV,hK⟩ := K.isCompact.binary_compact_cover U.isOpen V.isOpen h
  obtain ⟨s,hs⟩ := exists_compactOpenImage_eq U ⟨S,hS⟩ hsU
  obtain ⟨t,ht⟩ := exists_compactOpenImage_eq V ⟨T,hT⟩ htV
  refine ⟨⟨s,t⟩,le_of_eq ?_⟩
  apply Compacts.ext
  change (K : Set X) = (compactOpenImage U s : Set X) ∪ (compactOpenImage V t : Set X)
  rw [hs,ht]
  exact hK

variable [T2Space X]

private def compactSupportIntersectionAmbient (p : CompactSupportPair U V) : Compacts X :=
  ⟨(compactOpenImage U p.left : Set X) ∩ compactOpenImage V p.right,
    (compactOpenImage U p.left).isCompact.inter_right (compactOpenImage V p.right).isCompact.isClosed⟩

private theorem compactSupportIntersectionAmbient_subset (p : CompactSupportPair U V) :
    (compactSupportIntersectionAmbient U V p : Set X) ⊆ (U ⊓ V : Opens X) :=
  fun _ h => ⟨compactOpenImage_subset U p.left h.1,compactOpenImage_subset V p.right h.2⟩

/-- The support of the intersection term, pulled back to the actual
open intersection of the two pieces. -/
def compactSupportIntersection (p : CompactSupportPair U V) : Compacts (U ⊓ V : Opens X) :=
  (exists_compactOpenImage_eq (U ⊓ V) (compactSupportIntersectionAmbient U V p)
    (compactSupportIntersectionAmbient_subset U V p)).choose

theorem compactOpenImage_compactSupportIntersection (p : CompactSupportPair U V) :
    (compactOpenImage (U ⊓ V) (compactSupportIntersection U V p) : Set X) =
      (compactOpenImage U p.left : Set X) ∩ compactOpenImage V p.right :=
  congrArg (fun K : Compacts X => (K : Set X))
    (exists_compactOpenImage_eq (U ⊓ V) (compactSupportIntersectionAmbient U V p)
      (compactSupportIntersectionAmbient_subset U V p)).choose_spec

theorem monotone_compactSupportIntersection :
    Monotone (compactSupportIntersection U V) := by
  intro p p' hp z hz
  have hi : (z : X) ∈ (compactOpenImage (U ⊓ V) (compactSupportIntersection U V p) : Set X) :=
    ⟨z,hz,rfl⟩
  rw [compactOpenImage_compactSupportIntersection] at hi
  have hj : (z : X) ∈ (compactOpenImage (U ⊓ V) (compactSupportIntersection U V p') : Set X) := by
    rw [compactOpenImage_compactSupportIntersection]
    exact ⟨monotone_compactOpenImage U hp.left hi.1,monotone_compactOpenImage V hp.right hi.2⟩
  obtain ⟨w,hw,hwz⟩ := hj
  exact (Subtype.ext hwz) ▸ hw

/-- Every compact support on the intersection is realized by intersecting
two compact supports in the two pieces. -/
theorem final_compactSupportIntersection :
    (monotone_compactSupportIntersection U V).functor.Final := by
  apply (Monotone.final_functor_iff _).mpr
  intro K
  let L := compactOpenImage (U ⊓ V) K
  have hL := compactOpenImage_subset (U ⊓ V) K
  obtain ⟨s,hs⟩ := exists_compactOpenImage_eq U L (fun x hx => (hL hx).1)
  obtain ⟨t,ht⟩ := exists_compactOpenImage_eq V L (fun x hx => (hL hx).2)
  refine ⟨⟨s,t⟩,?_⟩
  intro z hz
  have hj : (z : X) ∈ (compactOpenImage (U ⊓ V) (compactSupportIntersection U V ⟨s,t⟩) : Set X) := by
    rw [compactOpenImage_compactSupportIntersection]
    change (z : X) ∈ (compactOpenImage U s : Set X) ∩ compactOpenImage V t
    rw [hs,ht,Set.inter_self]
    exact ⟨z,hz,rfl⟩
  obtain ⟨w,hw,hwz⟩ := hj
  exact (Subtype.ext hwz) ▸ hw

end PLaplaceGenus

#print axioms PLaplaceGenus.final_compactSupportUnion
#print axioms PLaplaceGenus.final_compactSupportIntersection
