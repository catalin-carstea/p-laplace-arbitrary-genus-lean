import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

noncomputable section

open CategoryTheory Limits Convexity TopologicalSpace MonoidalCategory AlgebraicTopology Simplicial
open scoped Simplicial

namespace PLaplaceGenus
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
  {R S T M P : C} [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorLeft M)]

private theorem singularFace_range_subset {X : TopCat.{w}} {a b : SimplexCategory}
    (f : a ⟶ b) (σ : (TopCat.toSSet.obj X).obj (Opposite.op b)) :
    Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).map f.op σ)) ⊆
      Set.range (X.toSSetObjEquiv _ σ) := by
  rintro _ ⟨z, rfl⟩
  exact ⟨StdSimplex.map f z, (TopCat.toSSetObjEquiv_naturality_apply f σ z).symm⟩

/-- Capping a small chain with a cochain supported off a subspace factors
through the chains in an open set when each simplex lies in that open
or in the subspace where the cochain vanishes. -/
theorem exists_capChain_factorization_of_small_support
    (X : TopCat.{w}) (U : Opens X) (A : Set X) (K : (TopCat.toSSet.obj X).Subcomplex)
    (t : T ⟶ R ⊗ S) (μ : M ⊗ S ⟶ P) (p q n : ℕ) (h : p + q = n)
    (φ : ((TopCat.toSSet.obj X).chainComplex R).X p ⟶ M)
    (hvanish : (SSet.chainComplexMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))) R).f p ≫ φ = 0)
    (hsmall : ∀ σ : (K : SSet) _⦋n⦌,
      Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ U ∨
      Set.range (X.toSSetObjEquiv _ (K.ι.app _ σ)) ⊆ A) :
    ∃ ψ : ((K : SSet).chainComplex T).X n ⟶
        ((TopCat.toSSet.obj ((Opens.toTopCat X).obj U)).chainComplex P).X q,
      ψ ≫ (SSet.chainComplexMap (TopCat.toSSet.map (Opens.inclusion' U)) P).f q =
        (SSet.chainComplexMap K.ι T).f n ≫ TauCeti.ChainComplex.capChain k
          (X.alexanderWhitneyDiagonal t) ((TopCat.toSSet.obj X).chainComplexPairing μ) p q n h φ := by
  classical
  let Y := TopCat.toSSet.obj X
  let YU := TopCat.toSSet.obj ((Opens.toTopCat X).obj U)
  let iU := TopCat.toSSet.map (Opens.inclusion' U)
  let β := TauCeti.ChainComplex.capChain k
          (X.alexanderWhitneyDiagonal t) (Y.chainComplexPairing μ) p q n h φ
  have hσ (σ : (K : SSet) _⦋n⦌) :
      ∃ f : T ⟶ (YU.chainComplex P).X q,
        f ≫ (SSet.chainComplexMap iU P).f q = Y.ιChainComplex (K.ι.app _ σ) ≫ β := by
    let s := K.ι.app _ σ
    let f₀ := SimplexCategory.subinterval 0 p (by omega : 0 + p ≤ n)
    let f₁ := SimplexCategory.subinterval p q (by omega : p + q ≤ n)
    let s₀ := Y.map f₀.op s
    let s₁ := Y.map f₁.op s
    have hCap :
        Y.ιChainComplex s ≫ β = t ≫ ((Y.ιChainComplex s₀ ≫ φ) ▷ S) ≫ μ ≫
          Y.ιChainComplex s₁ :=
      TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := k) X t μ p q n h φ s
    rcases hsmall σ with hU | hA
    · have hU₁ := (singularFace_range_subset f₁ s).trans hU
      let sU := TopCat.toSSetObjCodRestrict s₁ hU₁
      refine ⟨t ≫ ((Y.ιChainComplex s₀ ≫ φ) ▷ S) ≫ μ ≫ YU.ιChainComplex sU, ?_⟩
      rw [hCap, Category.assoc,Category.assoc,Category.assoc,SSet.ι_chainComplexMap_f,
        TopCat.toSSet_map_inclusion'_toSSetObjCodRestrict]
    · have hA₀ := (singularFace_range_subset f₀ s).trans hA
      obtain ⟨sA,hsA⟩ := (TopCat.mem_range_toSSet_subtypeVal_iff A _ s₀).2 hA₀
      have hf : Y.ιChainComplex s₀ ≫ φ = 0 := by
        change (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal A))).app _ sA = s₀ at hsA
        rw [← hsA, ← SSet.ι_chainComplexMap_f, Category.assoc, hvanish, comp_zero]
      exact ⟨0, by rw [zero_comp, hCap, hf]; simp⟩
  choose f hf using hσ
  refine ⟨Sigma.desc f, ?_⟩
  apply ((K : SSet).isColimitChainComplexXCofan T n).hom_ext
  intro ⟨σ⟩
  change (K : SSet).ιChainComplex σ ≫ Sigma.desc f ≫ (SSet.chainComplexMap iU P).f q =
    (K : SSet).ιChainComplex σ ≫ (SSet.chainComplexMap K.ι T).f n ≫ β
  rw [SSet.ι_chainComplexMap_f_assoc]
  simpa only [SSet.ιChainComplex,Sigma.ι_comp_desc_assoc] using hf σ

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_capChain_factorization_of_small_support
