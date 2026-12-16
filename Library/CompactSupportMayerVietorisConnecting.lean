import CompactSupportMayerVietorisSupports
import CompactSupportMayerVietorisRelative
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.MayerVietoris

noncomputable section
set_option maxHeartbeats 2000000

open Set CategoryTheory Limits TopologicalSpace Topology Opens

namespace PLaplaceGenus

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{v} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {X : TopCat.{v}} [T2Space X]

omit [T2Space X] in
@[reassoc]
private theorem cohomologyComplRestrict_comp {S T Q : Set X} (hST : S ⊆ T) (hTQ : T ⊆ Q)
    (n : ℕ) :
    TopCat.singularCohomologyComplRestrict R k M hST n ≫
      TopCat.singularCohomologyComplRestrict R k M hTQ n =
      TopCat.singularCohomologyComplRestrict R k M (hST.trans hTQ) n := by
  apply ConcreteCategory.hom_ext
  intro x
  exact TopCat.singularCohomologyComplRestrict_apply_singularCohomologyComplRestrict hST hTQ n x


variable (U V : Opens X)

private abbrev supportPairUnionFunctor : CompactSupportPair U V ⥤ Compacts X :=
  (monotone_compactSupportUnion U V).functor

private abbrev unionDiagram (p : ℕ) :=
  supportPairUnionFunctor U V ⋙ X.compactSupportCohomologyDiagram R k M p

private abbrev intersectionTarget (q : ℕ) :=
  ((Opens.toTopCat X).obj (U ⊓ V)).compactSupportCohomology R k M q

private def connectingOnSupportPair (p q : ℕ) (h : p + 1 = q) (i : CompactSupportPair U V) :
    (unionDiagram R k M U V p).obj i ⟶ intersectionTarget R k M U V q := by
  let K : Compacts ((Opens.toTopCat X).obj (U ⊓ V)) := compactSupportIntersection U V i
  let f : (Opens.toTopCat X).obj (U ⊓ V) ⟶ X := Opens.inclusion' (U ⊓ V)
  have hf : IsOpenEmbedding f := (U ⊓ V).isOpenEmbedding
  let δ := cohomologySupportConnecting (X := X) R k M
    (compactOpenImage U i.left).isCompact.isClosed
    (compactOpenImage V i.right).isCompact.isClosed p q h
  let r := TopCat.singularCohomologyComplRestrict (X := X) R k M
    (compactOpenImage_compactSupportIntersection U V i).ge q
  let exc := TopCat.singularCohomologyComplCompactsMapIso R k M (f := f) hf K q
  let j := TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M)
    (X := (Opens.toTopCat X).obj (U ⊓ V)) q K
  exact δ ≫ r ≫ exc.hom ≫ j

private theorem connectingOnSupportPair_natural (p q : ℕ) (h : p + 1 = q)
    {i j : CompactSupportPair U V} (f : i ⟶ j) :
    (unionDiagram R k M U V p).map f ≫ connectingOnSupportPair R k M U V p q h j =
      connectingOnSupportPair R k M U V p q h i := by
  let S (a : CompactSupportPair U V) := compactOpenImage U a.left
  let T (a : CompactSupportPair U V) := compactOpenImage V a.right
  let K (a : CompactSupportPair U V) := compactSupportIntersection U V a
  have hS : (S i : Set X) ⊆ S j := monotone_compactOpenImage U (leOfHom f).1
  have hT : (T i : Set X) ⊆ T j := monotone_compactOpenImage V (leOfHom f).2
  have hK : K i ≤ K j := monotone_compactSupportIntersection U V (leOfHom f)
  have hA (a : CompactSupportPair U V) :
      (S a : Set X) ∩ T a ⊆ (compactOpenImage (U ⊓ V) (K a) : Set X) :=
    (compactOpenImage_compactSupportIntersection U V a).ge
  have hB : (compactOpenImage (U ⊓ V) (K i) : Set X) ⊆ compactOpenImage (U ⊓ V) (K j) :=
    monotone_compactOpenImage (U ⊓ V) hK
  let fUV : (Opens.toTopCat X).obj (U ⊓ V) ⟶ X := Opens.inclusion' (U ⊓ V)
  have hUV : IsOpenEmbedding fUV := (U ⊓ V).isOpenEmbedding
  let F (a : CompactSupportPair U V) :=
    TopCat.singularCohomologyComplCompactsMapIso R k M (f := fUV) hUV (K a) q
  let J (a : CompactSupportPair U V) :=
    TopCat.compactSupportCohomologyι (R := R) (k := k) (M := M)
      (X := (Opens.toTopCat X).obj (U ⊓ V)) q (K a)
  let δ (a : CompactSupportPair U V) := cohomologySupportConnecting R k M
    (S a).isCompact.isClosed (T a).isCompact.isClosed p q h
  change TopCat.singularCohomologyComplRestrict R k M (union_subset_union hS hT) p ≫
      δ j ≫ TopCat.singularCohomologyComplRestrict R k M (hA j) q ≫ (F j).hom ≫ J j =
    δ i ≫ TopCat.singularCohomologyComplRestrict R k M (hA i) q ≫ (F i).hom ≫ J i
  rw [reassoc_of% (cohomologySupportConnecting_naturality R k M
    (S i).isCompact.isClosed (T i).isCompact.isClosed
    (S j).isCompact.isClosed (T j).isCompact.isClosed hS hT p q h)]
  have hRestrict :
      TopCat.singularCohomologyComplRestrict R k M (inter_subset_inter hS hT) q ≫
        TopCat.singularCohomologyComplRestrict R k M (hA j) q =
      TopCat.singularCohomologyComplRestrict R k M (hA i) q ≫
        TopCat.singularCohomologyComplRestrict R k M hB q := by
    rw [cohomologyComplRestrict_comp,cohomologyComplRestrict_comp]
  rw [reassoc_of% hRestrict]
  have hEx :
      TopCat.singularCohomologyComplRestrict R k M hB q ≫ (F j).hom ≫ J j =
      (F i).hom ≫ TopCat.singularCohomologyComplRestrict R k M hK q ≫ J j :=
    TopCat.singularCohomologyComplCompactsMapIso_hom_naturality_assoc hUV hK q (J j)
  rw [hEx]
  have hι : TopCat.singularCohomologyComplRestrict R k M hK q ≫ J j = J i :=
    TopCat.singularCohomologyMap_comp_compactSupportCohomologyι q hK
  rw [hι]
  rfl

private def connectingCocone (p q : ℕ) (h : p + 1 = q) :
    Cocone (unionDiagram R k M U V p) where
  pt := intersectionTarget R k M U V q
  ι := { app := connectingOnSupportPair R k M U V p q h
         naturality := fun i j f => by
           simp only [Functor.const_obj_map]
           exact connectingOnSupportPair_natural R k M U V p q h f }

private def unionCompactsIsColimit (hUV : U ⊔ V = ⊤) (p : ℕ) :
    IsColimit ((colimit.cocone (X.compactSupportCohomologyDiagram R k M p)).whisker
      (supportPairUnionFunctor U V)) := by
  haveI := final_compactSupportUnion U V hUV
  exact (Functor.Final.isColimitWhiskerEquiv _ _).symm (colimit.isColimit _)

/-- The compact-support Mayer–Vietoris connecting map is the cofinal colimit
of the relative connecting maps on the actual pair of compact supports. -/
def compactSupportMayerVietorisConnecting (hUV : U ⊔ V = ⊤) (p q : ℕ) (h : p + 1 = q) :
    X.compactSupportCohomology R k M p ⟶ intersectionTarget R k M U V q :=
  (unionCompactsIsColimit R k M U V hUV p).desc (connectingCocone R k M U V p q h)

theorem compactSupportCohomologyι_comp_connecting (hUV : U ⊔ V = ⊤)
    (p q : ℕ) (h : p + 1 = q) (i : CompactSupportPair U V) :
    TopCat.compactSupportCohomologyι p (compactSupportUnion U V i) ≫
      compactSupportMayerVietorisConnecting R k M U V hUV p q h =
    connectingOnSupportPair R k M U V p q h i :=
  (unionCompactsIsColimit R k M U V hUV p).fac _ i

end PLaplaceGenus

#print axioms PLaplaceGenus.compactSupportCohomologyι_comp_connecting
