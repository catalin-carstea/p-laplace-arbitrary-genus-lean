import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace PLaplaceGenus

universe w v

variable {k : Type v} [Ring k] (L : ModuleCat.{v} k)
  [HasCoproducts.{w} (ModuleCat.{v} k)] (P : SSetPair.{w})

/-- A relative homology class is represented by an ambient chain whose
boundary is the image of a chain in the subspace. -/
theorem exists_ambientChain_of_relativeHomology (n m : ℕ) (a : ↑((P.chainComplex (C := ModuleCat.{v} k) L).homology n)) :
    ∃ (z : (P.right.chainComplex L).X n) (w : (P.left.chainComplex L).X m)
      (c : (P.chainComplex L).cycles n),
      (P.chainComplex L).homologyπ n c = a ∧
      (P.chainComplexπ L).f n z = (P.chainComplex L).iCycles n c ∧
      (SSet.chainComplexMap P.hom L).f m w = (P.right.chainComplex L).d n m z := by
  let Q := P.chainComplexShortComplex L
  have hQ := P.shortExact_chainComplexShortComplex L
  obtain ⟨c,hc⟩ := moduleCat_homologyπ_surjective (P.chainComplex L) n a
  have : Epi ((P.chainComplexπ L).f n) :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact Q).mp hQ n).epi_g
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective ((P.chainComplexπ L).f n)).mp inferInstance
    ((P.chainComplex L).iCycles n c)
  have hd : (P.chainComplexπ L).f m ((P.right.chainComplex L).d n m z) = 0 := by
    rw [← HomologicalComplex.Hom.comm_apply,hz,← ModuleCat.comp_apply,iCycles_d]
    rfl
  have hm := ((HomologicalComplex.shortExact_iff_degreewise_shortExact Q).mp hQ m).exact
  obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hm ((P.right.chainComplex L).d n m z) hd
  exact ⟨z,w,c,hc,hz,hw⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_ambientChain_of_relativeHomology
