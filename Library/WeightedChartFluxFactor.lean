import FactoredGradientFlux
import WeightedChartPCell
import MetricSupport.MetricFactor
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Matrix Set Filter Metric Function
open scoped InnerProductSpace ContDiff Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Ordered upper triangular metric factor of the positive planar chart
matrix. The factor acts on the actual Euclidean Sobolev gradient. -/
def pChartFluxFactor (A : Mat₂) : Plane →L[ℝ] Plane :=
  (Matrix.toEuclideanLin (cholesky₂ A)).toContinuousLinearMap

theorem inner_pChartFluxFactor (A : Mat₂) (hA : A.PosDef) (v w : Plane) :
    ⟪pChartFluxFactor A v, pChartFluxFactor A w⟫_ℝ =
      ⟪(Matrix.toEuclideanLin A).toContinuousLinearMap v, w⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  change (cholesky₂ A *ᵥ WithLp.ofLp w) ⬝ᵥ star (cholesky₂ A *ᵥ WithLp.ofLp v) =
    (WithLp.ofLp w) ⬝ᵥ star (A *ᵥ WithLp.ofLp v)
  rw [star_trivial, star_trivial, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    cholesky₂_transpose_mul hA]
  have hsym : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rw [dotProduct_comm (A *ᵥ _) _, dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]

/-- The factored norm power is exactly the manuscript chart flux,
rather than a comparison model. -/
theorem factoredGradientFlux_pChartFluxFactor (p : ℝ) {A : Mat₂} (hA : A.PosDef) (v : Plane) :
    factoredGradientFlux (p - 2) (pChartFluxFactor A) v =
      WithLp.toLp 2 (pChartFlux p A (WithLp.ofLp v)) := by
  let L := pChartFluxFactor A
  have hAdj : L.adjoint (L v) = (Matrix.toEuclideanLin A).toContinuousLinearMap v := by
    apply ext_inner_right ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact inner_pChartFluxFactor A hA v w
  have hpow : ‖L v‖ ^ (p - 2) =
      (WithLp.ofLp v ⬝ᵥ A *ᵥ WithLp.ofLp v) ^ ((p - 2) / 2) := by
    have h := norm_cholesky₂_clm_sq (Or.inl hA) v
    change ‖L v‖ ^ (2 : ℕ) = _ at h
    rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  simp only [factoredGradientFlux, radialGradientPower]
  change L.adjoint (‖L v‖ ^ (p - 2) • L v) = _
  rw [map_smul, hAdj, hpow]
  rfl

private def matrixToEuclideanCLM : Mat₂ →L[ℝ] (Plane →L[ℝ] Plane) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

theorem contDiffOn_pChartFluxFactor {n : ℕ∞ω} :
    ContDiffOn ℝ n pChartFluxFactor {A : Mat₂ | 0 < A 0 0 ∧ 0 < A.det} := by
  let K : Set Mat₂ := {A | 0 < A 0 0 ∧ 0 < A.det}
  have hentry (i j : Fin 2) : ContDiff ℝ n (fun A : Mat₂ => A i j) := by
    let P : Mat₂ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj (R := ℝ) i
    let Q : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) j
    exact Q.contDiff.comp P.contDiff
  have hdet : ContDiff ℝ n (fun A : Mat₂ => A.det) := by
    rw [show (fun A : Mat₂ => A.det) = fun A => A 0 0 * A 1 1 - A 0 1 * A 1 0 by
      funext A; exact Matrix.det_fin_two A]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have h1 : ContDiffOn ℝ n (fun A : Mat₂ => Real.sqrt (A 0 0)) K :=
    (hentry 0 0).contDiffOn.sqrt fun A hA => (show 0 < A 0 0 from hA.1).ne'
  have h2 : ContDiffOn ℝ n (fun A : Mat₂ => Real.sqrt A.det) K :=
    hdet.contDiffOn.sqrt fun A hA => (show 0 < A.det from hA.2).ne'
  have hn : ∀ A ∈ K, Real.sqrt (A 0 0) ≠ 0 := fun A hA => (Real.sqrt_pos.2 hA.1).ne'
  have hCh : ContDiffOn ℝ n cholesky₂ K := by
    apply contDiffOn_pi.2
    intro i
    apply contDiffOn_pi.2
    intro j
    fin_cases i <;> fin_cases j
    · simpa [cholesky₂] using h1
    · simp only [cholesky₂, of_apply, div_eq_mul_inv]
      exact (hentry 0 1).contDiffOn.mul (h1.inv hn)
    · simpa [cholesky₂] using (contDiffOn_const : ContDiffOn ℝ n (fun _ : Mat₂ => (0 : ℝ)) K)
    · simp only [cholesky₂, of_apply, div_eq_mul_inv]
      exact h2.mul (h1.inv hn)
  exact matrixToEuclideanCLM.contDiff.comp_contDiffOn hCh

end PLaplaceGenus

#print axioms PLaplaceGenus.factoredGradientFlux_pChartFluxFactor
#print axioms PLaplaceGenus.contDiffOn_pChartFluxFactor
