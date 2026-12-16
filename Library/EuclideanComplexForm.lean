import PlanarLocalIndexLocal
noncomputable section
set_option maxHeartbeats 4000000
open Complex TauCeti MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace PLaplaceGenus
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
/-- The standard orientation-preserving isometry `(x₀,x₁) ↦ x₀ + i x₁`. -/
def euclideanTwoToComplex : E₂ ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem euclideanTwoToComplex_basis_zero :
    euclideanTwoToComplex (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by
  simp [euclideanTwoToComplex]
theorem euclideanTwoToComplex_basis_one :
    euclideanTwoToComplex (EuclideanSpace.basisFun (Fin 2) ℝ 1) = I := by
  simp [euclideanTwoToComplex]

/-- The ordered Euclidean chart basis maps to `(1,i)`, so the flat exterior
derivative transforms without a sign change. -/
theorem euclideanTwo_extDeriv_pullback (η : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ)
    {x : E₂} (hη : DifferentiableAt ℝ η (euclideanTwoToComplex x)) :
    extDeriv (fun y => (η (euclideanTwoToComplex y)).compContinuousLinearMap
      euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) x
      ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] =
      extDeriv η (euclideanTwoToComplex x) ![1, I] := by
  have h := extDeriv_pullback (f := euclideanTwoToComplex) hη
    (euclideanTwoToComplex.toContinuousLinearEquiv.contDiff.contDiffAt) (by norm_num : minSmoothness ℝ 2 ≤ 2)
  have hd (y : E₂) : fderiv ℝ (fun z : E₂ => euclideanTwoToComplex z) y =
      euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap :=
    euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  simp_rw [hd] at h
  have hv : (fun i : Fin 2 => euclideanTwoToComplex
      (![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] i)) = ![1, I] := by
    funext i
    fin_cases i
    · exact euclideanTwoToComplex_basis_zero
    · exact euclideanTwoToComplex_basis_one
  have he := congrArg (fun v => v ![EuclideanSpace.basisFun (Fin 2) ℝ 0,
    EuclideanSpace.basisFun (Fin 2) ℝ 1]) h
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at he
  change _ = (extDeriv η (euclideanTwoToComplex x)) (fun i => euclideanTwoToComplex
    (![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] i)) at he
  rw [hv] at he
  exact he

/-- Integration through the orientation-preserving isometry preserves the
exterior derivative and the standard volume measure. -/
theorem euclideanTwo_integral_extDeriv_pullback
    (η : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ) (S : Set ℂ)
    (hS : MeasurableSet S) (hη : ∀ z ∈ S, DifferentiableAt ℝ η z) :
    (∫ x in euclideanTwoToComplex ⁻¹' S,
      extDeriv (fun y => (η (euclideanTwoToComplex y)).compContinuousLinearMap
        euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) x
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) =
    ∫ z in S, extDeriv η z ![1, I] := by
  calc
    _ = ∫ x in euclideanTwoToComplex ⁻¹' S, extDeriv η (euclideanTwoToComplex x) ![1, I] := by
      apply setIntegral_congr_fun (euclideanTwoToComplex.continuous.measurable hS)
      intro x hx
      exact euclideanTwo_extDeriv_pullback η (hη _ hx)
    _ = _ := by
      exact Complex.orthonormalBasisOneI.measurePreserving_repr_symm.setIntegral_preimage_emb
        euclideanTwoToComplex.toHomeomorph.measurableEmbedding (fun z => extDeriv η z ![1, I]) S

/-- The same puncture cutoff gives the local winding after pulling the
complex annulus back to the positively oriented Euclidean chart. -/
theorem euclideanTwo_localCutoff_integral_eq_normalized_index
    (G : ℂ → ℂ) (z₀ : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hG : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 G z)
    (hG0 : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, G z ≠ 0)
    (ψ : ℂ → ℝ)
    (hψ : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 ψ z)
    (hψ0 : ∀ z, ‖z - z₀‖ ≤ a → ψ z = 0)
    (hψ1 : ∀ z, b ≤ ‖z - z₀‖ → ψ z = 1) :
    ∃ (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      (∀ t, (F t : ℂ) = G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi)) /
        ‖G (circleMap z₀ b ((2 * Real.pi) * t - Real.pi))‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) ∧
      (∫ x in euclideanTwoToComplex ⁻¹' {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        extDeriv (fun y => (ψ (euclideanTwoToComplex y) •
          (planarAngularForm (G (euclideanTwoToComplex y))).compContinuousLinearMap
            (fderiv ℝ G (euclideanTwoToComplex y))).compContinuousLinearMap
              euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) x
          ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) =
        (2 * Real.pi) * (circleWinding γ : ℝ) := by
  obtain ⟨F, z, γ, hF, hγ, hi⟩ :=
    planarAngular_localCutoff_integral_eq_normalized_index G z₀ ha hab hG hG0 ψ hψ hψ0 hψ1
  refine ⟨F, z, γ, hF, hγ, ?_⟩
  rw [euclideanTwo_integral_extDeriv_pullback (η := fun z => ψ z •
    (planarAngularForm (G z)).compContinuousLinearMap (fderiv ℝ G z))]
  · exact hi
  · exact ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable
      (measurableSet_Ici.inter (measurableSet_Iic)))
  · intro w hw
    exact ((hψ w hw).smul ((hG w hw).differentialForm_pullback
      ((planarAngularForm_contDiffAt (hG0 w hw)).of_le (by simp)))).differentiableAt (by norm_num)

/-- The chain rule identifies the chart pullback with the pullback of the
complex coordinate form locally, including its exterior derivative. -/
theorem euclideanTwo_cutoff_pullback_extDeriv (G : ℂ → ℂ) (ψ : ℂ → ℝ) {x : E₂}
    (hG : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G (euclideanTwoToComplex y)) :
    extDeriv (fun y => ψ (euclideanTwoToComplex y) •
      (planarAngularForm (G (euclideanTwoToComplex y))).compContinuousLinearMap
        (fderiv ℝ (fun v : E₂ => G (euclideanTwoToComplex v)) y)) x =
    extDeriv (fun y => (ψ (euclideanTwoToComplex y) •
      (planarAngularForm (G (euclideanTwoToComplex y))).compContinuousLinearMap
        (fderiv ℝ G (euclideanTwoToComplex y))).compContinuousLinearMap
          euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [hG] with y hy
  have hc := fderiv_comp y hy euclideanTwoToComplex.toContinuousLinearEquiv.differentiableAt
  have hd : fderiv ℝ (fun v : E₂ => euclideanTwoToComplex v) y =
      euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap :=
    euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [hd] at hc
  change fderiv ℝ (fun v : E₂ => G (euclideanTwoToComplex v)) y = _ at hc
  rw [hc]
  ext v
  simp [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]

#print axioms euclideanTwo_cutoff_pullback_extDeriv
#print axioms euclideanTwo_localCutoff_integral_eq_normalized_index
#print axioms euclideanTwo_integral_extDeriv_pullback
#print axioms euclideanTwo_extDeriv_pullback
end PLaplaceGenus
