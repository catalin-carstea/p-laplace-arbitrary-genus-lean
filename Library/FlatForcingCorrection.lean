import FlatForcingPrimitive
import DirichletLaplacianHalfBallSchauder
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000

open Filter Function Set
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

private def forcingCorrectionHessianTerm (L : G) : ℝ →L[ℝ] H :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (L.smulRight L)

private theorem forcingCorrectionHessianTerm_apply (L : G) (c : ℝ) (a b : E) :
    forcingCorrectionHessianTerm L c a b = c * (L a * L b) := by
  simp [forcingCorrectionHessianTerm]

private theorem twicePrimitive_derivs {g : ℝ → ℝ} (hg : Continuous g) (L : G) (x : E) :
    HasFDerivAt (forcingPrimitive (forcingPrimitive g) ∘ L) (forcingPrimitive g (L x) • L) x ∧
    HasFDerivAt (fun y => forcingPrimitive g (L y) • L)
      (forcingCorrectionHessianTerm L (g (L x))) x := by
  have hp : Continuous (forcingPrimitive g) := continuous_iff_continuousAt.2
    fun z => (hasDerivAt_forcingPrimitive hg z).continuousAt
  constructor
  · exact (hasDerivAt_forcingPrimitive hp (L x)).comp_hasFDerivAt x L.hasFDerivAt
  · let T : ℝ →L[ℝ] G := (ContinuousLinearMap.id ℝ ℝ).smulRight L
    have h := T.hasFDerivAt.comp x ((hasDerivAt_forcingPrimitive hg (L x)).comp_hasFDerivAt x
      L.hasFDerivAt)
    have he : T.comp (g (L x) • L) = forcingCorrectionHessianTerm L (g (L x)) := by
      ext a b
      simp [T, forcingCorrectionHessianTerm_apply]
    rw [← he]
    exact h

private theorem holderWith_smul_value
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Y) {g : X → ℝ} {K α : ℝ≥0} (hg : HolderWith K α g) :
    HolderWith (‖b‖₊ * K) α (fun x => g x • b) := by
  rw [← holderOnWith_univ]
  apply HolderOnWith.of_dist_le
  intro x _ y _
  calc
    dist (g x • b) (g y • b) = dist (g x) (g y) * ‖b‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
    _ ≤ (K * dist x y ^ (α : ℝ)) * ‖b‖ :=
      mul_le_mul_of_nonneg_right (hg.dist_le x y) (norm_nonneg _)
    _ = ↑(‖b‖₊ * K) * dist x y ^ (α : ℝ) := by push_cast; ring

private theorem holderWith_linear_combination
    {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g h : X → Y} {A B C α : ℝ≥0} (z : ℝ)
    (hf : HolderWith A α f) (hg : HolderWith B α g) (hh : HolderWith C α h) :
    HolderWith ((A + B) * ‖z‖₊ + C) α (fun x => z • (f x + g x) - h x) := by
  have hr := ((hf.add hg).smul z).add (hh.smul (-1 : ℝ))
  rw [← holderOnWith_univ]
  apply HolderOnWith.of_dist_le
  intro x _ y _
  simpa only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_one_smul, sub_eq_add_neg, nnNorm_neg,
    nnNorm_one, mul_one] using hr.dist_le x y

private theorem holderWith_forcingCorrectionHessianTerm (L : G) {g : ℝ → ℝ} {K α : ℝ≥0}
    (hg : HolderWith K α g) :
    HolderWith (‖L.smulRight L‖₊ * (K * ‖L‖₊ ^ (α : ℝ))) α
      (fun x => forcingCorrectionHessianTerm L (g (L x))) := by
  have hcomp : HolderWith (K * ‖L‖₊ ^ (α : ℝ)) α (g ∘ L) := by
    rw [← holderOnWith_univ]
    apply HolderOnWith.of_dist_le
    intro x _ y _
    have hdist : dist (L x) (L y) ≤ ‖L‖ * dist x y := L.lipschitzWith.dist_le_mul x y
    calc
      dist (g (L x)) (g (L y)) ≤ K * dist (L x) (L y) ^ (α : ℝ) := hg.dist_le _ _
      _ ≤ K * (‖L‖ * dist x y) ^ (α : ℝ) := by gcongr
      _ = ↑(K * ‖L‖₊ ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow (norm_nonneg _) dist_nonneg]
        simp [mul_assoc]
  exact holderWith_smul_value (L.smulRight L) hcomp

/-- A controlled Dirichlet correction whose Laplacian has arbitrary given
Hölder trace on a flat face. The centered difference of a twice
antiderivative uses only tangential integrating, and its Hessian reads the
forcing at three linear coordinate projections. -/
theorem exists_flatForcingCorrection (k j : Fin 2)
    {α : ℝ≥0} (hα : 0 < α) :
    ∃ C : ℝ≥0, ∀ {g : ℝ → ℝ} {K M : ℝ≥0},
      HolderWith K α g → (∀ y, |g y| ≤ M) →
      ∃ (q : E → ℝ) (D : E → G) (S : E → H),
        (∀ x, HasFDerivAt q (D x) x) ∧ (∀ x, HasFDerivAt D (S x) x) ∧
        HolderWith (C * K) α S ∧
        (∀ x, |q x| ≤ M * (x k) ^ 2) ∧
        (∀ x, x k = 0 → q x = 0) ∧
        (∀ x, x k = 0 →
          (∑ i : Fin 2, S x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = g (x j)) := by
  let A := flatCoordinateL j + flatCoordinateL k
  let B := flatCoordinateL j - flatCoordinateL k
  let L := flatCoordinateL j
  let CA := ‖A.smulRight A‖₊ * ‖A‖₊ ^ (α : ℝ)
  let CB := ‖B.smulRight B‖₊ * ‖B‖₊ ^ (α : ℝ)
  let CL := ‖L.smulRight L‖₊ * ‖L‖₊ ^ (α : ℝ)
  let c : ℝ := 1 / 2
  refine ⟨(CA + CB) * ‖c‖₊ + CL, ?_⟩
  intro g K M hg hMg
  have hgc := hg.continuous hα
  let p := forcingPrimitive g
  let F := forcingPrimitive p
  let q (x : E) := c • (F (A x) + F (B x)) - F (L x)
  let D (x : E) := c • (p (A x) • A + p (B x) • B) - p (L x) • L
  let S (x : E) := c • (forcingCorrectionHessianTerm A (g (A x)) +
    forcingCorrectionHessianTerm B (g (B x))) - forcingCorrectionHessianTerm L (g (L x))
  refine ⟨q, D, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ((((twicePrimitive_derivs hgc A x).1.add
      (twicePrimitive_derivs hgc B x).1).const_smul c).sub (twicePrimitive_derivs hgc L x).1)
  · intro x
    exact ((((twicePrimitive_derivs hgc A x).2.add
      (twicePrimitive_derivs hgc B x).2).const_smul c).sub (twicePrimitive_derivs hgc L x).2)
  · have hA : HolderWith (CA * K) α (fun x => forcingCorrectionHessianTerm A (g (A x))) := by
      rw [show CA * K = ‖A.smulRight A‖₊ * (K * ‖A‖₊ ^ (α : ℝ)) by dsimp [CA]; ring]
      exact holderWith_forcingCorrectionHessianTerm A hg
    have hB : HolderWith (CB * K) α (fun x => forcingCorrectionHessianTerm B (g (B x))) := by
      rw [show CB * K = ‖B.smulRight B‖₊ * (K * ‖B‖₊ ^ (α : ℝ)) by dsimp [CB]; ring]
      exact holderWith_forcingCorrectionHessianTerm B hg
    have hL : HolderWith (CL * K) α (fun x => forcingCorrectionHessianTerm L (g (L x))) := by
      rw [show CL * K = ‖L.smulRight L‖₊ * (K * ‖L‖₊ ^ (α : ℝ)) by dsimp [CL]; ring]
      exact holderWith_forcingCorrectionHessianTerm L hg
    have h := holderWith_linear_combination c hA hB hL
    convert h using 1
    simp only [add_mul]
    ring
  · intro x
    have h := abs_centered_second_forcingPrimitive hgc hMg (x j) (x k)
    simpa [q, c, A, B, L, F, p, div_eq_mul_inv, mul_comm] using h
  · intro x hx
    simp [q, c, A, B, L, hx]
    ring
  · intro x hx
    have hform (a b : E) : S x a b =
        (g (x j) / 2) * ((a j + a k) * (b j + b k) + (a j - a k) * (b j - b k)) -
          g (x j) * (a j * b j) := by
      simp [S, c, A, B, L, hx, forcingCorrectionHessianTerm_apply]
      ring
    have hval (a b : E) : S x a b = g (x j) * (a k * b k) := by rw [hform]; ring
    simp only [hval]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · simp

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatForcingCorrection
