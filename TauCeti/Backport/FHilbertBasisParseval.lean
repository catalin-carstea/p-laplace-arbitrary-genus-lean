-- Backport of declarations from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned
-- by Tau Ceti 66dd4d8) that are absent from the project's Mathlib 2ddf59c8:
--  * `HilbertBasis.hasSum_eNorm_inner_sq`, `HilbertBasis.tsum_eNorm_inner_sq`
--    (`Mathlib/Analysis/InnerProductSpace/l2Space.lean`); proved here from
--    `HilbertBasis.hasSum_inner_mul_inner` (Parseval).
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

public section

open scoped ENNReal NNReal InnerProductSpace

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

namespace HilbertBasis

protected theorem hasSum_eNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫_𝕜‖ₑ ^ 2) (‖x‖ₑ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have h2 : HasSum (fun i => ‖⟪b i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
    have key : ∀ i, ⟪x, b i⟫_𝕜 * ⟪b i, x⟫_𝕜 = ((‖⟪b i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := fun i => by
      rw [← inner_conj_symm (b i) x, mul_comm, RCLike.conj_mul]
      simp [norm_inner_symm]
    simp_rw [key] at h
    have hx : ⟪x, x⟫_𝕜 = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hx] at h
    exact (RCLike.hasSum_ofReal 𝕜).1 h
  have h3 : HasSum (fun i => ‖⟪b i, x⟫_𝕜‖₊ ^ 2) (‖x‖₊ ^ 2) := by
    rw [← NNReal.hasSum_coe]
    simpa using h2
  simp_rw [eNorm_eq_nnNorm, ← ENNReal.coe_pow]
  exact ENNReal.hasSum_coe.mpr h3

protected theorem tsum_eNorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫_𝕜‖ₑ ^ 2 = ‖x‖ₑ ^ 2 :=
  (b.hasSum_eNorm_inner_sq x).tsum_eq

end HilbertBasis
