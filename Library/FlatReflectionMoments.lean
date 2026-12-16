import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

noncomputable section

open Function Matrix
open scoped BigOperators Matrix

namespace PLaplaceGenus

/-- Weights for reflection at distinct negative normal scales reproduce
the positive-side normal Taylor coefficients through the prescribed order. -/
theorem exists_flatReflection_weights (n : ℕ) :
    ∃ w : Fin (n + 1) → ℝ, ∀ k ≤ n,
      (∑ i, w i * (-((i : ℕ) : ℝ) - 1) ^ k) = 1 := by
  let t (i : Fin (n + 1)) : ℝ := -((i : ℕ) : ℝ) - 1
  let A := (Matrix.vandermonde t)ᵀ
  have ht : Injective t := by
    intro i j hij
    apply Fin.ext
    have h : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by dsimp [t] at hij; linarith
    exact_mod_cast h
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
    exact Matrix.det_transpose (Matrix.vandermonde t) ▸
      Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  let w : Fin (n + 1) → ℝ := A⁻¹ *ᵥ (fun _ => 1)
  have hAw : A *ᵥ w = fun _ => 1 := by
    rw [show A *ᵥ w = (A * A⁻¹) *ᵥ (fun _ => 1) from Matrix.mulVec_mulVec _ _ _,
      Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  refine ⟨w, fun k hk => ?_⟩
  let i : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have h := congrFun hAw i
  simpa only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    mul_comm, t, i] using h

/-- Matching the scalar normal moments also matches the full mixed
multilinear derivatives, with each tangent direction held fixed. -/
theorem sum_smul_multilinear_of_moments
    {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (w t : ι → ℝ) (hm : ∀ k ≤ m, (∑ i, w i * t i ^ k) = 1)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (a b : Fin m → E) :
    (∑ i, w i • B (t i • a + b)) = B (a + b) := by
  classical
  have h (i : ι) (s : Finset (Fin m)) :
      B (s.piecewise (t i • a) b) = t i ^ s.card • B (s.piecewise a b) := by
    have he : s.piecewise (t i • a) b =
        s.piecewise (fun j => t i • s.piecewise a b j) (s.piecewise a b) := by
      funext j
      by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
    rw [he]
    change B.toMultilinearMap (s.piecewise (fun j => t i • s.piecewise a b j) (s.piecewise a b)) =
      t i ^ s.card • B.toMultilinearMap (s.piecewise a b)
    simpa only [Finset.prod_const, RingHom.id_apply] using B.toMultilinearMap.map_piecewise_smul
      (fun _ => t i) (s.piecewise a b) s
  calc
    _ = ∑ i, ∑ s : Finset (Fin m), (w i * t i ^ s.card) • B (s.piecewise a b) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have he := B.toMultilinearMap.map_add_univ (t i • a) b
      change B (t i • a + b) = ∑ s : Finset (Fin m), B (s.piecewise (t i • a) b) at he
      rw [he, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [h, smul_smul]
    _ = ∑ s : Finset (Fin m), (∑ i, w i * t i ^ s.card) • B (s.piecewise a b) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = B (a + b) := by
      have he := B.toMultilinearMap.map_add_univ a b
      change B (a + b) = ∑ s : Finset (Fin m), B (s.piecewise a b) at he
      rw [he]
      apply Finset.sum_congr rfl
      intro s _
      rw [hm s.card (by simpa only [Fintype.card_fin] using s.card_le_univ), one_smul]

#print axioms exists_flatReflection_weights
#print axioms sum_smul_multilinear_of_moments

end PLaplaceGenus
