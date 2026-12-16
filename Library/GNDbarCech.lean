import TauCeti.Topology.Sheaves.Cech.Cocycle.Basic
import TauCeti.Topology.Sheaves.Cech.Colimit
import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Analysis.Complex.Basic

/-!
# Vanishing cover-colimit Čech `H¹` splits every cocycle of a point cover

Let `F` be a sheaf of complex vector spaces on `X` whose degree one cover-colimit Čech cohomology
(`TauCeti.Topology.cechCohomology`) is trivial. Then every Čech `1`-cocycle of `F` on a
point-neighbourhood cover `V` is a coboundary on `V` itself: its class dies in the filtered colimit,
hence on some refinement `W` (`Concrete.colimit_rep_eq_zero`), where it is the class of the
restricted cocycle (`CechOne.toHomology_cocyclesMap₁`); refinement is injective in degree one for
a sheaf (`CechOne.exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁`, Forster, Lemma 12.4).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.Topology TauCeti.Topology.CechOne

namespace PLaplaceGenus.GNDbar

/-- **Vanishing Čech `H¹` splits cocycles.** If the degree one cover-colimit Čech cohomology of a
sheaf `F` of complex vector spaces is trivial, every `1`-cocycle of `F` on a point-neighbourhood
cover is a coboundary. -/
theorem exists_d₀₁_eq_of_subsingleton_cechCohomology {X : Type} [TopologicalSpace X]
    (F : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X))
    (hF : Subsingleton ((cechCohomology (TopCat.of X) (ModuleCat.{0} ℂ) 1).obj F.obj))
    (V : PointOpenCover (TopCat.of X)) {c : ∀ i j, F.obj.obj (op (V.opens i ⊓ V.opens j))}
    (hc : c ∈ cocycles₁ F.obj V.opens) : ∃ b, d₀₁ F.obj V.opens b = c := by
  set D := (TauCeti.CategoryTheory.cechCohomologyDiagram (ModuleCat.{0} ℂ)
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 1).flip.obj F.obj with hD
  let x : D.obj V := toHomology F.obj V.opens ⟨c, hc⟩
  have hx : colimit.ι D V x = 0 := @Subsingleton.elim _ hF _ _
  obtain ⟨W, f, hf⟩ := Concrete.colimit_rep_eq_zero ℂ D V x hx
  obtain ⟨φ⟩ := (leOfHom f : V ≤ W)
  have key := TauCeti.CategoryTheory.cechCohomologyDiagram_flip_obj_map
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 1 F.obj f φ
  have h0 : (HomologicalComplex.homologyMap (TauCeti.CategoryTheory.cechComplexMap F.obj φ) 1).hom
      (toHomology F.obj V.opens ⟨c, hc⟩) = 0 := by
    rw [← key]; exact hf
  rw [← toHomology_cocyclesMap₁] at h0
  obtain ⟨b, hb⟩ := (toHomology_eq_zero_iff F.obj W.opens _).1 h0
  exact exists_d₀₁_eq_of_d₀₁_eq_cochainsMap₁ F W.isOpenCover φ hc (b := b) hb

end PLaplaceGenus.GNDbar

#print axioms PLaplaceGenus.GNDbar.exists_d₀₁_eq_of_subsingleton_cechCohomology
