import RegularizedFactoredFluxBounds

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A linear isometry sends the factored radially regularized p-current,
including viscosity, to the current of the conjugated coefficients. -/
theorem regularizedFactoredFlux_isometry
    (i : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (s ε δ : ℝ) (a : F) :
    regularizedFactoredFlux s ε δ
        (i.symm.toContinuousLinearMap ∘L A ∘L i.toContinuousLinearMap) (i.symm a) =
      i.symm (regularizedFactoredFlux s ε δ A a) := by
  let L : E →L[ℝ] F := i.toContinuousLinearMap
  let K : F →L[ℝ] E := i.symm.toContinuousLinearMap
  have hL : L.adjoint = K := i.adjoint_eq_symm
  have hK : K.adjoint = L := i.symm.adjoint_eq_symm
  have hAdj : (K ∘L A ∘L L).adjoint = K ∘L A.adjoint ∘L L := by
    rw [adjoint_comp, adjoint_comp, hK, hL, comp_assoc]
  have hA : (K ∘L A ∘L L) (i.symm a) = i.symm (A a) := by
    change i.symm (A (i (i.symm a))) = _
    rw [i.apply_symm_apply]
  have hR : regularizedRadialFlux s ε (i.symm (A a)) =
      i.symm (regularizedRadialFlux s ε (A a)) := by
    rw [regularizedRadialFlux, regularizedRadialFlux, LinearIsometryEquiv.norm_map, map_smul]
  change regularizedFactoredFlux s ε δ (K ∘L A ∘L L) (i.symm a) = _
  rw [regularizedFactoredFlux, hAdj, hA, hR, regularizedFactoredFlux, map_add, map_smul]
  change i.symm (A.adjoint (i (i.symm (regularizedRadialFlux s ε (A a))))) + δ • i.symm a =
    i.symm (A.adjoint (regularizedRadialFlux s ε (A a))) + δ • i.symm a
  rw [i.apply_symm_apply]

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedFactoredFlux_isometry
