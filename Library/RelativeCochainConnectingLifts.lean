import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Pair
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ModuleCat.Biprod

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace PLaplaceGenus

universe w v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type v) [Ring k] [Linear k C] (M : C)
  {P₁ P₂ P₃ P₄ : SSetPair.{w}} {t : P₁ ⟶ P₂} {l : P₁ ⟶ P₃} {r : P₂ ⟶ P₄}
  {b : P₃ ⟶ P₄}
  (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
  (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right]

private abbrev co (P : SSetPair.{w}) := (P.chainComplex R).linearYonedaObj k M

private abbrev com {P Q : SSetPair.{w}} (f : P ⟶ Q) :=
  SSetPair.cochainComplexMap (R := R) (k := k) (M := M) f

set_option linter.unusedSectionVars false in
/-- The relative Mayer–Vietoris connecting class is represented by the common
coboundary of two partial cochains whose difference represents the input. -/
theorem exists_relative_mayerVietoris_cochain_lifts
    (p q : ℕ) (h : p + 1 = q) (a : (co R k M P₁).homology p)
    (β : (co R k M P₄).cycles q)
    (hβ : SSetPair.mayerVietorisCochainδ R k M sqL sqR p q h a =
      (co R k M P₄).homologyπ q β) :
    ∃ (u : (co R k M P₂).X p) (v : (co R k M P₃).X p)
      (α : (co R k M P₁).cycles p),
      (co R k M P₂).d p q u = (com R k M r).f q ((co R k M P₄).iCycles q β) ∧
      (co R k M P₃).d p q v = (com R k M b).f q ((co R k M P₄).iCycles q β) ∧
      (com R k M t).f p u - (com R k M l).f p v = (co R k M P₁).iCycles p α ∧
      (co R k M P₁).homologyπ p α = a := by
  let H := SSetPair.mayerVietorisCochainShortComplex R k M
    (MorphismProperty.Arrow.Hom.ext sqL.w sqR.w)
  have hH : H.ShortExact := SSetPair.shortExact_mayerVietorisCochainShortComplex R k M sqL sqR
  obtain ⟨x,α,hd,hg,hα⟩ := hH.moduleCat_exists_d_eq_of_δ_eq p q (by simpa using h) a β hβ
  let u := (biprod.fst : co R k M P₂ ⊞ co R k M P₃ ⟶ co R k M P₂).f p x
  let v := (biprod.snd : co R k M P₂ ⊞ co R k M P₃ ⟶ co R k M P₃).f p x
  have h1 := congrArg ((biprod.fst : co R k M P₂ ⊞ co R k M P₃ ⟶ co R k M P₂).f q) hd
  have h2 := congrArg ((biprod.snd : co R k M P₂ ⊞ co R k M P₃ ⟶ co R k M P₃).f q) hd
  change ((biprod.fst : co R k M P₂ ⊞ co R k M P₃ ⟶ co R k M P₂).f q) ((H.X₂.d p q) x) = _ at h1
  change ((biprod.snd : co R k M P₂ ⊞ co R k M P₃ ⟶ co R k M P₃).f q) ((H.X₂.d p q) x) = _ at h2
  rw [← HomologicalComplex.Hom.comm_apply] at h1 h2
  change (co R k M P₂).d p q u = _ at h1
  change (co R k M P₃).d p q v = _ at h2
  change (co R k M P₂).d p q u =
    ((biprod.lift (com R k M r) (com R k M b) ≫ biprod.fst).f q) (H.X₁.iCycles q β) at h1
  change (co R k M P₃).d p q v =
    ((biprod.lift (com R k M r) (com R k M b) ≫ biprod.snd).f q) (H.X₁.iCycles q β) at h2
  rw [biprod.lift_fst] at h1
  rw [biprod.lift_snd] at h2
  change ((biprod.desc (com R k M t) (-com R k M l)).f p) x = _ at hg
  rw [HomologicalComplex.biprod_desc_f_apply, HomologicalComplex.neg_f_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply] at hg
  exact ⟨u,v,α,h1,h2,by simpa only [sub_eq_add_neg] using hg,hα⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_relative_mayerVietoris_cochain_lifts
