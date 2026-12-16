import SurfaceQuadraticDensity
import ChartWeakWirtingerTransport
import ComplexDensityWirtinger
import IsothermalTransition

open Matrix Set Filter
open scoped Matrix Topology Manifold ContDiff

/-!
# Holomorphy of transitions between isothermal charts of a surface density

Step B4c of Theorem A.1. Let `C` be a conductivity density in an oriented
atlas of relatively compact surface charts. If `e₁ ∘ chartComplexIso` and
`e₂ ∘ chartComplexIso` push the readings of `C` in charts `i` and `j` to the
identity density (as produced by `exists_smooth_normalizedConductivityChart`
and `exists_smooth_isothermalChart_at_innerBoundary`), then the transition
`e₂ ∘ chartComplexIso ∘ (chart change i → j) ∘ chartComplexIso.symm ∘ e₁.symm`
is complex differentiable on the open set where it is defined through the
two isothermal domains and the open overlap.

The real Jacobian of the transition is `P₂ * J * P₁⁻¹`; the density law of
`C` and the two normalizations show that it pushes the identity density to
itself (`push_push_eq_one`), so `differentiableOn_isothermal_transition`
applies.
-/

namespace PLaplaceGenus

/-- `complexRealJacobian` is multiplicative under composition. -/
theorem complexRealJacobian_comp (D D' : ℂ →L[ℝ] ℂ) :
    complexRealJacobian (D.comp D') = complexRealJacobian D * complexRealJacobian D' := by
  rw [complexRealJacobian_eq_toMatrix, complexRealJacobian_eq_toMatrix,
    complexRealJacobian_eq_toMatrix, ← LinearMap.toMatrix_comp]
  rfl

private theorem chartComplexIso_symm_one_eq_single :
    chartComplexIso.symm (1 : ℂ) = EuclideanSpace.single 0 1 := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply]

private theorem chartComplexIso_symm_I_eq_single :
    chartComplexIso.symm Complex.I = EuclideanSpace.single 1 1 := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply]

/-- Conjugating a planar linear map by `chartComplexIso` does not change its
matrix: the complex basis `(1, i)` corresponds to the standard basis. -/
theorem complexRealJacobian_chartComplexIso_conj (A : ChartPlane →L[ℝ] ChartPlane) :
    complexRealJacobian ((chartComplexIso.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).comp
      (A.comp (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane))) =
      euclideanJacobian A := by
  have h1 := chartComplexIso_symm_one_eq_single
  have hI := chartComplexIso_symm_I_eq_single
  simp only [chartComplexIso, LinearIsometryEquiv.symm_symm] at h1 hI
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexRealJacobian, euclideanJacobian, LinearMap.toMatrix_apply, chartComplexIso, h1, hI]

theorem complexRealJacobian_id : complexRealJacobian (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexRealJacobian]

/-- If `P₁` normalizes `A`, `T` transports `A` to `A'` by the density law, and
`P₂` normalizes `A'`, then `P₂ * T * P₁⁻¹` preserves the identity density. -/
theorem push_push_eq_one {A A' P₁ T P₂ : Mat₂}
    (hP₁ : 0 < P₁.det) (hT : 0 < T.det) (hP₂ : 0 < P₂.det)
    (h₁ : P₁.det⁻¹ • (P₁ * A * P₁ᵀ) = 1)
    (hA' : A' = T.det⁻¹ • (T * A * Tᵀ))
    (h₂ : P₂.det⁻¹ • (P₂ * A' * P₂ᵀ) = 1) :
    let Q := P₂ * T * P₁⁻¹
    0 < Q.det ∧ Q.det⁻¹ • (Q * Qᵀ) = 1 := by
  intro Q
  have hu₁ : IsUnit P₁.det := isUnit_iff_ne_zero.mpr hP₁.ne'
  have hdetQ : Q.det = P₂.det * T.det * P₁.det⁻¹ := by
    simp only [Q, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  refine ⟨by rw [hdetQ]; positivity, ?_⟩
  -- clear the normalizations
  have e₁ : P₁ * A * P₁ᵀ = P₁.det • (1 : Mat₂) := by
    rw [← h₁, smul_smul, mul_inv_cancel₀ hP₁.ne', one_smul]
  have e₂ : P₂ * A' * P₂ᵀ = P₂.det • (1 : Mat₂) := by
    rw [← h₂, smul_smul, mul_inv_cancel₀ hP₂.ne', one_smul]
  have hinv : P₁⁻¹ * P₁⁻¹ᵀ = P₁.det⁻¹ • A := by
    have : P₁⁻¹ * (P₁ * A * P₁ᵀ) * P₁ᵀ⁻¹ = A := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        (by rwa [Matrix.det_transpose]), Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hu₁, Matrix.one_mul]
    rw [e₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hP₁.ne', one_smul, Matrix.transpose_nonsing_inv]
  have hQ : Q * Qᵀ = (P₁.det⁻¹ * T.det) • (P₂ * A' * P₂ᵀ) := by
    rw [hA']
    simp only [Q, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show P₂ * T * P₁⁻¹ * (P₁⁻¹ᵀ * (Tᵀ * P₂ᵀ)) = P₂ * T * (P₁⁻¹ * P₁⁻¹ᵀ) * Tᵀ * P₂ᵀ by
      simp only [Matrix.mul_assoc], hinv]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [mul_inv_cancel_right₀ hT.ne']
  rw [hQ, e₂, hdetQ, smul_smul, smul_smul]
  field_simp
  simp

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- **Step B4c.** Transitions between isothermal charts of one conductivity
density, taken in two oriented surface charts, are holomorphic on their
(open) natural domain. -/
theorem differentiableOn_surfaceIsothermalTransition (C : SurfaceConductivityDensity c) {i j : ι}
    (hci : (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcj : (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {e₁ e₂ : ℂ ≃ₜ ℂ} (he₁ : Differentiable ℝ e₁) (he₂ : Differentiable ℝ e₂)
    {U₁ U₂ : Set ChartPlane} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : ∀ y ∈ U₁ ∩ (c i).coordinateClosure,
      let P := complexRealJacobian (fderiv ℝ e₁ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * C.coeff i y * Pᵀ) = 1)
    (h₂ : ∀ y ∈ U₂ ∩ (c j).coordinateClosure,
      let P := complexRealJacobian (fderiv ℝ e₂ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * C.coeff j y * Pᵀ) = 1) :
    let T := (c i).coordinateChange (c j)
    let W := {z : ℂ | chartComplexIso.symm (e₁.symm z) ∈ U₁ ∩ (c i).overlapInterior (c j) ∧
      T (chartComplexIso.symm (e₁.symm z)) ∈ U₂}
    IsOpen W ∧
      DifferentiableOn ℂ (fun z => e₂ (chartComplexIso (T (chartComplexIso.symm (e₁.symm z))))) W := by
  intro T W
  let φ := chartComplexIso
  have hO := (c i).isOpen_overlapInterior (c j) hci
  obtain ⟨hTdiff, B, δ, hδ, hTbd⟩ :=
    RelativelyCompactSurfaceChart.coordinateChange_bounds (c i) (c j) hci hcj horient
  have hW : IsOpen W := by
    have hS : IsOpen (U₁ ∩ ((c i).overlapInterior (c j) ∩ T ⁻¹' U₂)) :=
      hU₁.inter (hTdiff.continuousOn.isOpen_inter_preimage hO hU₂)
    convert hS.preimage (φ.symm.continuous.comp e₁.symm.continuous) using 1
    ext z
    simp [W, φ, and_assoc]
  refine ⟨hW, ?_⟩
  have key : ∀ z ∈ W, ∃ D : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => e₂ (φ (T (φ.symm (e₁.symm z))))) D z ∧
        0 < (complexRealJacobian D).det ∧
        (complexRealJacobian D).det⁻¹ • (complexRealJacobian D * (complexRealJacobian D)ᵀ) = 1 := by
    intro z hz
    obtain ⟨⟨hxU, hxO⟩, hTx⟩ := hz
    have hφx : φ (φ.symm (e₁.symm z)) = e₁.symm z := φ.apply_symm_apply _
    have hxC : φ.symm (e₁.symm z) ∈ (c i).coordinateClosure :=
      (c i).domain_subset_coordinateClosure hci ((c i).overlapInterior_subset_domain (c j) hci hxO)
    have hTxO : T (φ.symm (e₁.symm z)) ∈ (c j).overlapInterior (c i) := by
      rw [← (c i).coordinateChange_image_overlapInterior (c j)]
      exact mem_image_of_mem _ hxO
    have hTxC : T (φ.symm (e₁.symm z)) ∈ (c j).coordinateClosure :=
      (c j).domain_subset_coordinateClosure hcj ((c j).overlapInterior_subset_domain (c i) hcj hTxO)
    obtain ⟨hP₁, hP₁A⟩ := h₁ _ ⟨hxU, hxC⟩
    obtain ⟨hP₂, hP₂A⟩ := h₂ _ ⟨hTx, hTxC⟩
    simp only [φ] at hφx
    rw [hφx] at hP₁ hP₁A
    have hD₁ : LinearMap.det ((fderiv ℝ e₁ (e₁.symm z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
      exact hP₁.ne'
    let L₁ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₁).toContinuousLinearEquiv
    have hL₁ : (L₁ : ℂ →L[ℝ] ℂ) = fderiv ℝ e₁ (e₁.symm z) := rfl
    have he₁w : HasFDerivAt e₁ (L₁ : ℂ →L[ℝ] ℂ) (e₁.symm z) := hL₁ ▸ (he₁ _).hasFDerivAt
    have hinv : HasFDerivAt e₁.symm (L₁.symm : ℂ →L[ℝ] ℂ) z :=
      HasFDerivAt.of_local_left_inverse e₁.symm.continuous.continuousAt he₁w
        (Eventually.of_forall fun y => e₁.apply_symm_apply y)
    have hφs := φ.symm.toContinuousLinearEquiv.hasFDerivAt (x := e₁.symm z)
    have hT := ((hTdiff _ hxO).differentiableAt (hO.mem_nhds hxO)).hasFDerivAt
    have hφ := φ.toContinuousLinearEquiv.hasFDerivAt (x := T (φ.symm (e₁.symm z)))
    have he₂' := (he₂ (φ (T (φ.symm (e₁.symm z))))).hasFDerivAt
    have hτ := he₂'.comp z (hφ.comp z (hT.comp z (hφs.comp z hinv)))
    refine ⟨_, hτ, ?_⟩
    have hK : complexRealJacobian (L₁.symm : ℂ →L[ℝ] ℂ) =
        (complexRealJacobian (fderiv ℝ e₁ (e₁.symm z)))⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      rw [← hL₁, ← complexRealJacobian_comp, L₁.coe_comp_coe_symm, complexRealJacobian_id]
    have hJ : 0 < (euclideanJacobian (fderiv ℝ T (φ.symm (e₁.symm z)))).det := by
      simp only [euclideanJacobian, LinearMap.det_toMatrix]
      exact hδ.trans_le (hTbd _ hxO).2
    have hD : complexRealJacobian
        ((fderiv ℝ e₂ (φ (T (φ.symm (e₁.symm z))))).comp
          ((φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).comp
            ((fderiv ℝ T (φ.symm (e₁.symm z))).comp
              ((φ.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).comp
                (L₁.symm : ℂ →L[ℝ] ℂ))))) =
        complexRealJacobian (fderiv ℝ e₂ (φ (T (φ.symm (e₁.symm z))))) *
          euclideanJacobian (fderiv ℝ T (φ.symm (e₁.symm z))) *
          (complexRealJacobian (fderiv ℝ e₁ (e₁.symm z)))⁻¹ := by
      rw [← complexRealJacobian_chartComplexIso_conj, ← hK, ← complexRealJacobian_comp,
        ← complexRealJacobian_comp]
      rfl
    rw [hD]
    exact push_push_eq_one hP₁ hJ hP₂ hP₁A (C.change_coordinates i j _ hxO) hP₂A
  choose! D hD hDdet hDpush using key
  have hfd : ∀ z ∈ W, fderiv ℝ (fun z => e₂ (φ (T (φ.symm (e₁.symm z))))) z = D z :=
    fun z hz => (hD z hz).fderiv
  apply differentiableOn_isothermal_transition hW
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
  · intro z hz
    rw [hfd z hz]
    exact hDdet z hz
  · intro z hz
    rw [hfd z hz]
    exact hDpush z hz

end PLaplaceGenus

#print axioms PLaplaceGenus.push_push_eq_one
#print axioms PLaplaceGenus.differentiableOn_surfaceIsothermalTransition
