import EuclideanOpenBoxBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Set TopologicalSpace Topology Module

namespace PLaplaceGenus

private def homeomorphPreimage {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (S : Set B) : (e ⁻¹' S : Set A) ≃ₜ S where
  toFun x := ⟨e x.val,x.property⟩
  invFun y := ⟨e.symm y.val, by simpa only [mem_preimage,e.apply_symm_apply] using y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- For an open subset of any finite-dimensional real model, the open
boxes transported from linear coordinates form a basis closed under
intersection. Each nonempty basis member is homeomorphic to the model. -/
theorem exists_modelOpenBoxBasis {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Opens E) :
    ∃ B : Set (Opens W), Opens.IsBasis B ∧ InfClosed B ∧
      ∀ V ∈ B, V = ⊥ ∨ Nonempty (E ≃ₜ V) := by
  let d := finrank ℝ E
  let e : E ≃ₜ (Fin d → ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph
  let W' : Opens (Fin d → ℝ) := e.opensCongr W
  let eW : W ≃ₜ W' := (homeomorphPreimage e.symm (W : Set E)).symm
  let j := eW.opensCongr
  obtain ⟨B',hB',hI',hE'⟩ := exists_euclideanOpenBoxBasis W'
  let B := j ⁻¹' B'
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    have hx' : eW x ∈ j U := by
      change eW.symm (eW x) ∈ U
      simpa only [eW.symm_apply_apply] using hx
    obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp hB' (U := j U) hx'
    refine ⟨j.symm V, ?_, hxV, j.symm.monotone hVU |>.trans_eq (j.symm_apply_apply U)⟩
    change j (j.symm V) ∈ B'
    rwa [j.apply_symm_apply]
  · intro U hU V hV
    change j (U ⊓ V) ∈ B'
    rw [map_inf]
    exact hI' hU hV
  · intro U hU
    rcases hE' (j U) hU with h | hf
    · left
      apply j.injective
      simpa only [map_bot] using h
    · right
      obtain ⟨f⟩ := hf
      let fU : U ≃ₜ j U := (homeomorphPreimage eW.symm (U : Set W)).symm
      exact ⟨e.trans (f.trans fU.symm)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_modelOpenBoxBasis
