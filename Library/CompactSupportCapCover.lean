import CompactSupportMayerVietorisSupports
import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative

noncomputable section

set_option maxHeartbeats 1000000

open Set CategoryTheory Limits TopologicalSpace

namespace PLaplaceGenus

universe w v u

variable {X : TopCat.{w}} (U V : Opens X) (S T : Set X)

/-- The open refinement of a two-open cover adapted to the two disjoint
support conditions used in the cap product. -/
def capSupportCover : Fin 3 → Set X :=
  ![(U : Set X) ∩ V, (U : Set X) \ T, (V : Set X) \ S]

theorem capSupportCover_isOpen (hS : IsClosed S) (hT : IsClosed T) :
    ∀ i, IsOpen (capSupportCover U V S T i) := by
  intro i
  fin_cases i
  · exact U.isOpen.inter V.isOpen
  · exact U.isOpen.sdiff hT
  · exact V.isOpen.sdiff hS

theorem capSupportCover_iUnion (hUV : U ⊔ V = ⊤) (hS : S ⊆ U) (hT : T ⊆ V) :
    ⋃ i, capSupportCover U V S T i = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ U ⊔ V := hUV.symm ▸ (show x ∈ (⊤ : Opens X) from trivial)
  change x ∈ U ∨ x ∈ V at hx
  by_cases hxU : x ∈ U
  · by_cases hxV : x ∈ V
    · exact mem_iUnion.2 ⟨0, hxU, hxV⟩
    · exact mem_iUnion.2 ⟨1, hxU, fun ht => hxV (hT ht)⟩
  · exact mem_iUnion.2 ⟨2, hx.resolve_left hxU, fun hs => hxU (hS hs)⟩

/-- Each small simplex lies in the piece for its partial cap, or in the
complement on which the partial cochain vanishes. The same statement
holds for the intersection term. -/
theorem capSupportCover_small (i : Fin 3) :
    (capSupportCover U V S T i ⊆ U ∨ capSupportCover U V S T i ⊆ Sᶜ) ∧
    (capSupportCover U V S T i ⊆ V ∨ capSupportCover U V S T i ⊆ Tᶜ) ∧
    (capSupportCover U V S T i ⊆ (U ⊓ V : Opens X) ∨
      capSupportCover U V S T i ⊆ (S ∩ T)ᶜ) := by
  fin_cases i
  · exact ⟨Or.inl inter_subset_left, Or.inl inter_subset_right, Or.inl Subset.rfl⟩
  · exact ⟨Or.inl sdiff_subset, Or.inr (fun _ hx => hx.2),
      Or.inr (fun _ hx hy => hx.2 hy.2)⟩
  · exact ⟨Or.inr (fun _ hx => hx.2), Or.inl sdiff_subset,
      Or.inr (fun _ hx hy => hx.2 hy.1)⟩

/-- Relative fundamental classes, or any relative classes with support in
the union, can be read in the support-adapted small chain complex. -/
theorem isIso_homologyMap_capSupportCover
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
    (R : C) (hUV : U ⊔ V = ⊤) (hSU : S ⊆ U) (hTV : T ⊆ V)
    (hS : IsClosed S) (hT : IsClosed T) (n : ℕ) :
    let P := TopPair.ofSubset (S ∪ T)ᶜ
    let K := X.smallSingularSubcomplex (capSupportCover U V S T)
    IsIso (SSetPair.homologyMap ((TopPair.toSSetPair.obj P).restrictι K) R n) := by
  let P := TopPair.ofSubset (S ∪ T)ᶜ
  let W : Fin 3 → Set P.fst := capSupportCover U V S T
  have hOpen : ∀ i, IsOpen (W i) := capSupportCover_isOpen U V S T hS hT
  have hCover : (⋃ i, W i) = Set.univ := capSupportCover_iUnion U V S T hUV hSU hTV
  show IsIso (SSetPair.homologyMap
    ((TopPair.toSSetPair.obj P).restrictι (P.smallSingularSubcomplex W)) R n)
  exact TopPair.isIso_homologyMap_restrictι_smallSingularSubcomplex R P W hOpen hCover n

end PLaplaceGenus

#print axioms PLaplaceGenus.isIso_homologyMap_capSupportCover
