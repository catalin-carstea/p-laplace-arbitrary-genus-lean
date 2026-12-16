import TauCeti.AlgebraicTopology.Singular.Subspace
import TauCeti.AlgebraicTopology.Singular.Relative

noncomputable section

open Set CategoryTheory Limits TopologicalSpace
open scoped Simplicial

namespace PLaplaceGenus

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) {X : TopCat.{w}} (U : Opens X)

private abbrev Y := TopCat.toSSet.obj X
private abbrev YU := TopCat.toSSet.obj ((Opens.toTopCat X).obj U)

private abbrev inside {n : ℕ} (σ : (Y (X := X)) _⦋n⦌) :=
  Set.range (X.toSSetObjEquiv _ σ) ⊆ U

open Classical in
/-- Degreewise restriction of a chain to its singular simplices lying
entirely in the open, with all other generators sent to zero. -/
def singularChainClip (n : ℕ) :
    ((Y (X := X)).chainComplex R).X n ⟶ ((YU U).chainComplex R).X n :=
  Sigma.desc fun σ =>
    if h : inside U σ then (YU U).ιChainComplex (TopCat.toSSetObjCodRestrict σ h) else 0

open Classical in
private theorem clip_generator (n : ℕ) (σ : (Y (X := X)) _⦋n⦌) :
    (Y (X := X)).ιChainComplex σ ≫ singularChainClip R U n =
      if h : inside U σ then (YU U).ιChainComplex (TopCat.toSSetObjCodRestrict σ h) else 0 := by
  simp only [SSet.ιChainComplex,singularChainClip,Sigma.ι_comp_desc]

theorem singularChainClip_inclusion (n : ℕ) :
    (SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusion' U)) R).f n ≫
      singularChainClip R U n = 𝟙 _ := by
  let e := TopCat.toSSet.map (Opens.inclusion' U)
  apply (YU U).isColimitChainComplexXCofan R n |>.hom_ext
  intro ⟨τ⟩
  change (YU U).ιChainComplex τ ≫ (SSet.chainComplexMap e R).f n ≫ singularChainClip R U n =
    (YU U).ιChainComplex τ ≫ 𝟙 _
  rw [SSet.ι_chainComplexMap_f_assoc,clip_generator,
    dite_eq_left (TopCat.range_toSSetObjEquiv_toSSet_map_inclusion'_subset τ),
    TopCat.toSSetObjCodRestrict_eq, Category.comp_id]
  rfl

variable (A : Set X)

private abbrev localPair := TopPair.ofSubset (X := (Opens.toTopCat X).obj U) (Subtype.val ⁻¹' A : Set U)

private theorem clip_then_relative_vanishes_on_subspace (n : ℕ) :
    (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))) R).f n ≫
      singularChainClip R U n ≫ ((localPair U A).singularChainComplexπ R).f n = 0 := by
  classical
  let YA := TopCat.toSSet.obj (TopCat.of A)
  let iA := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))
  apply YA.isColimitChainComplexXCofan R n |>.hom_ext
  intro ⟨τ⟩
  change YA.ιChainComplex τ ≫ (SSet.chainComplexMap iA R).f n ≫
    singularChainClip R U n ≫ ((localPair U A).singularChainComplexπ R).f n = YA.ιChainComplex τ ≫ 0
  erw [SSet.ι_chainComplexMap_f_assoc, ← Category.assoc, clip_generator, comp_zero]
  split
  next h =>
    let σ := iA.app (Opposite.op ⦋n⦌) τ
    let σU := TopCat.toSSetObjCodRestrict σ h
    have hA : Set.range (X.toSSetObjEquiv _ σ) ⊆ A :=
      (TopCat.mem_range_toSSet_subtypeVal_iff A _ σ).1 ⟨τ,rfl⟩
    have hUA : Set.range (((Opens.toTopCat X).obj U).toSSetObjEquiv _ σU) ⊆ (Subtype.val ⁻¹' A : Set U) := by
      rintro _ ⟨z,rfl⟩
      change (((Opens.toTopCat X).obj U).toSSetObjEquiv _ σU z).val ∈ A
      unfold σU
      rw [TopCat.coe_toSSetObjEquiv_toSSetObjCodRestrict]
      exact hA ⟨z,rfl⟩
    obtain ⟨σUA,hσUA⟩ := (TopCat.mem_range_toSSet_subtypeVal_iff _ _ σU).2 hUA
    change (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.subtypeVal (Subtype.val ⁻¹' A : Set U)))).app _ σUA = σU at hσUA
    change (YU U).ιChainComplex σU ≫ ((localPair U A).singularChainComplexπ R).f n = 0
    erw [← hσUA, ← SSet.ι_chainComplexMap_f, Category.assoc]
    erw [show (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (Subtype.val ⁻¹' A : Set U)))) R).f n ≫
        ((localPair U A).singularChainComplexπ R).f n = 0 from
        (TopPair.toSSetPair.obj (localPair U A)).chainComplex_condition_f R n, comp_zero]
  next _ => exact zero_comp

private abbrev inclusionPair (A : Set X) : localPair U A ⟶ TopPair.ofSubset A :=
  TopPair.ofSubsetMap (Opens.inclusion' U) fun _ hx => hx

/-- The degreewise relative chain map of the open inclusion with the
pulled-back subspace is a split monomorphism. The retraction on relative
chains is induced by clipping the ambient simplices. -/
theorem isSplitMono_relativeChainMap_open (n : ℕ) :
    IsSplitMono ((TopPair.singularChainComplexMap (inclusionPair U A) R).f n) := by
  let P := TopPair.ofSubset A
  let Q := localPair U A
  let f := (TopPair.singularChainComplexMap (inclusionPair U A) R).f n
  let πP := (P.singularChainComplexπ R).f n
  let πQ := (Q.singularChainComplexπ R).f n
  let C := singularChainClip R U n
  let i := (SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusion' U)) R).f n
  let hπ := (TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX R n
  let Crel := CokernelCofork.IsColimit.desc' hπ (C ≫ πQ)
    (clip_then_relative_vanishes_on_subspace R U A n)
  refine IsSplitMono.mk' {retraction := Crel.val, id := ?_}
  have hCrel : πP ≫ Crel.val = C ≫ πQ := Crel.property
  have hnat : i ≫ πP = πQ ≫ f := by
    exact congrArg (fun g => g.f n)
      (TopPair.singularChainComplexπ_pair_naturality (inclusionPair U A) R)
  erw [← cancel_epi πQ,← Category.assoc, ← hnat, Category.assoc, hCrel, ← Category.assoc,
    singularChainClip_inclusion,Category.id_comp,Category.comp_id]

/-- On simplices subordinate to the open or to the relative subspace,
clipping to the open and pushing back recovers the original relative
chain. -/
theorem singularChainClip_recovers_small_relative
    (K : (TopCat.toSSet.obj X).Subcomplex) (n : ℕ)
    (hK : ∀ σ : (K : SSet) _⦋n⦌,
      Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ U ∨
        Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ A) :
    (SSet.chainComplexMap K.ι R).f n ≫ singularChainClip R U n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusion' U)) R).f n ≫
      ((TopPair.ofSubset A).singularChainComplexπ R).f n =
    (SSet.chainComplexMap K.ι R).f n ≫ ((TopPair.ofSubset A).singularChainComplexπ R).f n := by
  classical
  apply ((K : SSet).isColimitChainComplexXCofan R n).hom_ext
  intro ⟨σ⟩
  let s := K.ι.app (Opposite.op ⦋n⦌) σ
  let i := (SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusion' U)) R).f n
  let π := ((TopPair.ofSubset A).singularChainComplexπ R).f n
  change (K : SSet).ιChainComplex σ ≫ (SSet.chainComplexMap K.ι R).f n ≫
      singularChainClip R U n ≫ i ≫ π =
    (K : SSet).ιChainComplex σ ≫ (SSet.chainComplexMap K.ι R).f n ≫ π
  erw [SSet.ι_chainComplexMap_f_assoc, ← Category.assoc,clip_generator]
  by_cases hs : inside U s
  · erw [dite_eq_left hs, SSet.ι_chainComplexMap_f_assoc,
      TopCat.toSSet_map_inclusion'_toSSetObjCodRestrict, SSet.ι_chainComplexMap_f_assoc]
  · rw [dite_eq_right hs,zero_comp]
    have hsA := (hK σ).resolve_left hs
    obtain ⟨sA,hsA⟩ := (TopCat.mem_range_toSSet_subtypeVal_iff A _ s).2 hsA
    change (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ sA = s at hsA
    have hzero := (TopPair.toSSetPair.obj (TopPair.ofSubset A)).chainComplex_condition_f R n
    symm
    erw [SSet.ι_chainComplexMap_f_assoc]
    change (Y (X := X)).ιChainComplex s ≫ π = 0
    erw [← hsA, ← SSet.ι_chainComplexMap_f, Category.assoc]
    exact (congrArg ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex sA ≫ ·) hzero).trans comp_zero

end PLaplaceGenus

#print axioms PLaplaceGenus.isSplitMono_relativeChainMap_open

#print axioms PLaplaceGenus.singularChainClip_recovers_small_relative
