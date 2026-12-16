import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Homology.ModuleCat.Biprod

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace PLaplaceGenus

universe w v

variable {k : Type v} [Ring k] (L : ModuleCat.{v} k)
  {X₁ X₂ X₃ X₄ : SSet.{w}} [HasCoproducts.{w} (ModuleCat.{v} k)]
  {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
  (sq : IsPushout t l r b) [Mono t]

/-- The Mayer–Vietoris boundary of a cycle split across two pieces is
represented by the boundary of the first piece, read on the intersection. -/
theorem mayerVietorisδ_of_two_chain_lifts (n m : ℕ) (h : m + 1 = n)
    (z₂ : (X₂.chainComplex L).X n) (z₃ : (X₃.chainComplex L).X n)
    (y : (X₁.chainComplex L).cycles m)
    (hd₂ : (X₂.chainComplex L).d n m z₂ =
      (SSet.chainComplexMap t L).f m ((X₁.chainComplex L).iCycles m y))
    (hd₃ : (X₃.chainComplex L).d n m z₃ =
      -(SSet.chainComplexMap l L).f m ((X₁.chainComplex L).iCycles m y)) :
    ∃ z : (X₄.chainComplex L).cycles n,
      (X₄.chainComplex L).iCycles n z =
        (SSet.chainComplexMap r L).f n z₂ + (SSet.chainComplexMap b L).f n z₃ ∧
      SSet.mayerVietorisδ L sq n m h ((X₄.chainComplex L).homologyπ n z) =
        (X₁.chainComplex L).homologyπ m y := by
  let Cᵢ (X : SSet.{w}) := X.chainComplex L
  let t' := SSet.chainComplexMap t L
  let l' := SSet.chainComplexMap l L
  let r' := SSet.chainComplexMap r L
  let b' := SSet.chainComplexMap b L
  let H := ShortComplex.mk (biprod.lift t' (-l')) (biprod.desc r' b')
    (sq.map ((SSet.chainComplexFunctor (ModuleCat.{v} k)).obj L)).shortComplex.zero
  have hH : H.ShortExact := SSet.shortExact_mayerVietoris L sq
  let x := (biprod.inl : Cᵢ X₂ ⟶ Cᵢ X₂ ⊞ Cᵢ X₃).f n z₂ +
      (biprod.inr : Cᵢ X₃ ⟶ Cᵢ X₂ ⊞ Cᵢ X₃).f n z₃
  have hx : H.X₂.d n m x = H.f.f m (H.X₁.iCycles m y) := by
    dsimp only [x]
    rw [map_add, HomologicalComplex.Hom.comm_apply, HomologicalComplex.Hom.comm_apply, hd₂, hd₃,
      map_neg]
    change _ = (biprod.lift t' (-l')).f m (H.X₁.iCycles m y)
    rw [HomologicalComplex.biprod_lift_f_apply, HomologicalComplex.neg_f_apply,
      ModuleCat.hom_neg, LinearMap.neg_apply,map_neg]
  have hcycle : H.X₃.d n m (H.g.f n x) = 0 := by
    rw [HomologicalComplex.Hom.comm_apply, hx, ← ModuleCat.comp_apply,
      ← HomologicalComplex.comp_f, H.zero, HomologicalComplex.zero_f]
    rfl
  let z := H.X₃.moduleCatCyclesMk (H.g.f n x) m (by simp [← h]) hcycle
  have hz : H.X₃.iCycles n z = H.g.f n x := H.X₃.iCycles_moduleCatCyclesMk .. 
  refine ⟨z,?_,?_⟩
  · change H.X₃.iCycles n z = _
    rw [hz]
    change (biprod.desc r' b').f n x = _
    dsimp only [x]
    rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, biprod.inl_desc, biprod.inr_desc]
  · exact hH.moduleCat_δ_homologyπ n m h z x hz.symm y hx.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.mayerVietorisδ_of_two_chain_lifts
