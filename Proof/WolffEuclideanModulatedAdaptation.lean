import Proof.WolffModulatedJointJacobian
import Proof.WolffAdaptedInverseJacobian
import Proof.WolffProfilePrincipalDifference

noncomputable section

open Function Matrix WithLp
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

theorem euclideanJacobian_matrixOperator (A : Mat₂) :
    euclideanJacobian (matrixOperator A) = A := by
  ext i j
  rw [euclideanJacobian_apply_axis]
  change (ofLp (matrixOperator A (EuclideanSpace.single j 1))) i = A i j
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [mulVec_single]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contDiff_matrixOperator {A : P → Mat₂}
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => matrixOperator (A x)) := by
  let L (i j : Fin 2) : Plane →L[ℝ] Plane :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i 1)
  have hL (x : P) : matrixOperator (A x) = ∑ i, ∑ j, A x i j • L i j := by
    ext y i
    change (ofLp (matrixOperator (A x) y)) i =
      (∑ i, ∑ j, A x i j • L i j) y i
    rw [Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;> simp [mulVec, dotProduct, L]
  simp_rw [hL]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hA i j).smul contDiff_const

/-- The adapted coordinate function on the Euclidean plane. -/
def euclideanModulatedAdaptation {p : ℝ} (hp : 1 < p) (h : ℝ)
    (b θ : Plane → ℝ) (q : Plane) : Plane :=
  toLp 2 (adaptedCoordinates hp h
    (ofLp q + h • (![b q, θ q] : Covector)))

/-- The periodic Jacobian reads the actual derivative on the Euclidean
plane used for chart jet norms. -/
theorem hasFDerivAt_euclideanModulatedAdaptation {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    (b θ : Plane → ℝ) (q : Plane)
    (hb : DifferentiableAt ℝ b q) (hθ : DifferentiableAt ℝ θ q) :
    let D (z : Plane) : Mat₂ := fun i j => ![fderiv ℝ b z, fderiv ℝ θ z] i
      (EuclideanSpace.single j 1)
    HasFDerivAt (euclideanModulatedAdaptation hp h b θ)
      (matrixOperator (modulatedAdaptedJointJacobian hp θ D (h,q,q 1/h))) q := by
  intro D
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let m (x : Covector) : Covector := ![b (e.symm x), θ (e.symm x)]
  have hm : HasFDerivAt m (D q).mulVecLin.toContinuousLinearMap (e q) := by
    let B : Covector →L[ℝ] Covector := ContinuousLinearMap.pi
      ![(fderiv ℝ b q).comp e.symm.toContinuousLinearMap,
        (fderiv ℝ θ q).comp e.symm.toContinuousLinearMap]
    have hB : HasFDerivAt m B (e q) := by
      apply hasFDerivAt_pi.mpr
      intro i
      fin_cases i
      · change HasFDerivAt (b ∘ e.symm)
          ((fderiv ℝ b q).comp e.symm.toContinuousLinearMap) (e q)
        exact hb.hasFDerivAt.comp (e q) e.symm.toContinuousLinearMap.hasFDerivAt
      · change HasFDerivAt (θ ∘ e.symm)
          ((fderiv ℝ θ q).comp e.symm.toContinuousLinearMap) (e q)
        exact hθ.hasFDerivAt.comp (e q) e.symm.toContinuousLinearMap.hasFDerivAt
    have hMat : B = (D q).mulVecLin.toContinuousLinearMap := by
      ext x i
      have hx : e.symm x = ∑ j, x j • EuclideanSpace.single j 1 := by
        ext j
        fin_cases j <;> simp [e]
      fin_cases i
      · change fderiv ℝ b q (e.symm x) = (D q *ᵥ x) 0
        rw [hx, map_sum]
        simp [D, map_smul, mulVec, dotProduct, mul_comm]
      · change fderiv ℝ θ q (e.symm x) = (D q *ᵥ x) 1
        rw [hx, map_sum]
        simp [D, map_smul, mulVec, dotProduct, mul_comm]
    exact hMat ▸ hB
  have hD := (hasFDerivAt_modulatedAdaptedCoordinates hp hh m (e q) (D q) hm).1
  have hcomp := e.symm.toContinuousLinearMap.hasFDerivAt.comp q
    (hD.comp q e.toContinuousLinearMap.hasFDerivAt)
  have hs : (e q + h • m (e q)) 1 / h = q 1 / h + θ q := by
    change (q 1 + h * θ (e.symm (e q))) / h = _
    rw [e.symm_apply_apply, add_div, mul_comm h, mul_div_cancel_right₀ _ hh]
  simp only [hs] at hcomp
  exact hcomp

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contDiff_matrixOperator
#print axioms PLaplaceGenus.Wolff.hasFDerivAt_euclideanModulatedAdaptation
