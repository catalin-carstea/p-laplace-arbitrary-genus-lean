import BoundaryConstantEllipticReduction
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Ellipticity.ConstantCoefficient

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open Set Matrix InnerProductSpace Laplacian TauCeti
open scoped InnerProduct Topology NNReal

namespace PLaplaceGenus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A uniformly elliptic symmetric matrix is reduced to the Laplacian by
a linear change of variables that rescales the chosen normal coordinate by
a positive factor. The identity acts directly on a given bilinear jet,
without requiring a function extension across the face. -/
theorem exists_boundaryPreserving_elliptic_jet_reduction
    (k : ι) (A : Matrix ι ι ℝ) (hA : A.IsHermitian) {lam Lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ x : E, lam * ‖x‖ ^ 2 ≤ A.toQuadraticForm' x)
    (hhi : ∀ x : E, A.toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) :
    ∃ (e : E ≃L[ℝ] E) (c : ℝ), 0 < c ∧
      (∀ x, e x k = c * x k) ∧
      (‖(e : E →L[ℝ] E)‖ ≤ √Lam) ∧ (‖(e.symm : E →L[ℝ] E)‖ ≤ (√lam)⁻¹) ∧
      ∀ (H : E →L[ℝ] E →L[ℝ] ℝ),
        (∑ k, H (e (EuclideanSpace.single k 1)) (e (EuclideanSpace.single k 1))) =
          ∑ i, ∑ j, A i j • H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let P : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsymm : (P : E →ₗ[ℝ] E).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hPQ (x : E) : ⟪P x, x⟫_ℝ = A.toQuadraticForm' x := by
    simp only [P, Matrix.toEuclideanCLM_apply, Matrix.toQuadraticForm'_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  let ν := EuclideanSpace.basisFun ι ℝ k
  obtain ⟨e, hfac, ⟨c, hc, hν⟩, hinv⟩ :=
    P.exists_continuousLinearEquiv_comp_adjoint_eq_of_isSymmetric hsymm hlam
      (fun x => by simpa only [RCLike.re_to_real, hPQ] using hlo x) (ν := ν)
  have hcoord (x : E) : e x k = c * x k := by
    rw [← EuclideanSpace.inner_basisFun_real ι (e x) k]
    change ⟪(e : E →L[ℝ] E) x, ν⟫_ℝ = _
    have hν' : (e : E →L[ℝ] E).adjoint ν = c • ν := by simpa using hν
    rw [← ContinuousLinearMap.adjoint_inner_right, hν', inner_smul_right]
    simp only [ν, EuclideanSpace.inner_basisFun_real]
  have hnorm (x : E) : ‖(e : E →L[ℝ] E).adjoint x‖ ^ 2 = A.toQuadraticForm' x := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left,
      ContinuousLinearMap.adjoint_adjoint, hfac, RCLike.re_to_real, hPQ]
  have hN : ‖(e : E →L[ℝ] E)‖ ≤ √Lam := by
    rw [← ContinuousLinearMap.adjoint.norm_map (e : E →L[ℝ] E)]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    -- A.1 `Real.le_sqrt_mul_of_sq_le_mul` (no 66dd4d8 counterpart), inlined.
    have h := (hnorm x).le.trans (hhi x)
    calc ‖(e : E →L[ℝ] E).adjoint x‖ ≤ |‖(e : E →L[ℝ] E).adjoint x‖| := le_abs_self _
      _ = √(‖(e : E →L[ℝ] E).adjoint x‖ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(Lam * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h
      _ = √Lam * ‖x‖ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg x)]
  have hI : ‖(e.symm : E →L[ℝ] E)‖ ≤ (√lam)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) hinv
  let T : GL ι ℝ := Matrix.GeneralLinearGroup.ofEuclideanCLE e
  have hTT : (T : Matrix ι ι ℝ) * (T : Matrix ι ι ℝ)ᵀ = A := by
    apply (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)).injective
    rw [map_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (T : Matrix ι ι ℝ) ∘L
      Matrix.toEuclideanCLM (𝕜 := ℝ) (T : Matrix ι ι ℝ)ᴴ = P
    rw [← Matrix.adjoint_toEuclideanCLM, Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE]
    exact hfac
  refine ⟨e, c, hc, hcoord, hN, hI, fun H => ?_⟩
  let b := EuclideanSpace.basisFun ι ℝ
  have hcol (k : ι) : e (EuclideanSpace.single k 1) = ∑ i, (T : Matrix ι ι ℝ) i k • b i := by
    have heT : (T : Matrix ι ι ℝ).toEuclideanCLE T.det_ne_zero = e :=
      Matrix.GeneralLinearGroup.toEuclideanCLE_ofEuclideanCLE e
    rw [← heT]
    ext i
    simp [Matrix.toEuclideanCLE_apply, b, Pi.single_apply]
  rw [← hTT]
  simp only [hcol, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul,
    b, EuclideanSpace.basisFun_apply]
  calc _ = ∑ k, ∑ c, ∑ a, ((T : Matrix ι ι ℝ) a k * (T : Matrix ι ι ℝ) c k) •
        H (EuclideanSpace.single c 1) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ c, ∑ k, ∑ a, ((T : Matrix ι ι ℝ) a k * (T : Matrix ι ι ℝ) c k) •
        H (EuclideanSpace.single c 1) (EuclideanSpace.single a 1) := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ k, ((T : Matrix ι ι ℝ) a k * (T : Matrix ι ι ℝ) c k) •
        H (EuclideanSpace.single c 1) (EuclideanSpace.single a 1) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun k _ => by rw [mul_comm]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryPreserving_elliptic_jet_reduction
