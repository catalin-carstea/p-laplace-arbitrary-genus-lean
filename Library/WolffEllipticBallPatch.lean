import WolffSmoothBallPatch
import WolffDivergenceTestFormat
import Mathlib.Analysis.Matrix.Normed

noncomputable section

set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric TauCeti TauCeti.PDE
open ContinuousLinearMap
open scoped ContDiff NNReal Topology Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

local instance : SeminormedAddCommGroup (G →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (G →L[ℝ] E) := inferInstance
local instance : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

private def planarCovectorIdentity : G →L[ℝ] E :=
  ∑ i : Fin 2, (ContinuousLinearMap.apply ℝ ℝ (e i)).smulRight (e i)

private theorem planarCovectorIdentity_entry (i j : Fin 2) :
    planarCovectorIdentity (EuclideanSpace.proj i) j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have hRead : planarCovectorIdentity (EuclideanSpace.proj i) = e i := by
    rw [planarCovectorIdentity, sum_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp) |>.trans ?_
    · change ((e k) i) • e k = 0
      simp [EuclideanSpace.basisFun_apply, Ne.symm hk]
    · change ((e i) i) • e i = _
      simp [EuclideanSpace.basisFun_apply]
  rw [hRead]
  by_cases h : i = j
  · subst j
    simp [EuclideanSpace.basisFun_apply]
  · simp [EuclideanSpace.basisFun_apply, h, Ne.symm h]

private def principalEntry (i j : Fin 2) : (G →L[ℝ] E) →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ E (EuclideanSpace.proj i))

private def principalMatrix : (G →L[ℝ] E) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => principalEntry i j

/-- Convex patching with a positive scalar matrix gives globally smooth
uniformly elliptic principal coefficients. The Lipschitz and derivative
bounds are shared across every field with the supplied local first-jet bounds. -/
theorem exists_uniform_elliptic_ball_patch
    (q : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (lo hi M₀ M₁ : ℝ) :
    ∃ (K : Fin 2 → Fin 2 → ℝ≥0) (Kform : ℝ≥0),
      ∀ (A : E → G →L[ℝ] E), ContDiffOn ℝ ∞ A (ball q R) →
        (∀ x ∈ ball q R, ‖A x‖ ≤ M₀) →
        (∀ x ∈ ball q R, ‖fderiv ℝ A x‖ ≤ M₁) →
        UniformlyEllipticOn (ball q R) (fun x i j => transposeTestCoefficient A i j x) lo hi →
        ∃ A' : E → G →L[ℝ] E,
          ContDiff ℝ ∞ A' ∧ EqOn A' A (ball q r) ∧
          UniformlyEllipticOn univ (fun x i j => transposeTestCoefficient A' i j x) lo hi ∧
          (LipschitzWith Kform fun x =>
            matrixBilinearForm (fun i j => transposeTestCoefficient A' i j x)) ∧
          (∀ i j, LipschitzWith (K i j) (transposeTestCoefficient A' i j)) ∧
          ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient A' i j) x (e j)‖ ≤ (K i j : ℝ) := by
  let base := lo • planarCovectorIdentity
  obtain ⟨χ, L, hχ, hRange, hts, _, hPatch⟩ :=
    exists_smoothBall_patch_uniform q hr hrR base M₀ M₁
  let LB : (G →L[ℝ] E) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := matrixBilinearFormLinear.comp principalMatrix
  let Ke (i j : Fin 2) := ‖principalEntry i j‖₊
  let Kb := ‖LB‖₊
  refine ⟨(fun i j => Ke i j * L), Kb * L, ?_⟩
  intro A hA hM₀ hM₁ hEll
  let A' (x : E) := χ x • A x + (1 - χ x) • base
  obtain ⟨hA', hL, hEq⟩ : ContDiff ℝ ∞ A' ∧ LipschitzWith L A' ∧ EqOn A' A (ball q r) :=
    hPatch A hA hM₀ hM₁
  have hEll₀ := uniformlyEllipticOn_const_smul_one (n := Fin 2) (univ : Set E)
    hEll.pos le_rfl hEll.le
  have hχ₀ (x : E) (hx : x ∉ ball q R) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hts h))
  have he := hEll.smul_add_one_sub_smul hEll₀ (χ := χ)
    (fun x => hRange (mem_range_self x)) hχ₀
  have hEll' : UniformlyEllipticOn univ (fun x i j => transposeTestCoefficient A' i j x) lo hi := by
    refine he.congr fun x _ => ?_
    ext i j
    change (A' x (EuclideanSpace.proj i)) j =
      χ x * (A x (EuclideanSpace.proj i)) j + (1 - χ x) *
        (lo * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    simp [A', base, planarCovectorIdentity_entry, smul_eq_mul]
  have hB : LipschitzWith (Kb * L) (fun x =>
      matrixBilinearForm (fun i j => transposeTestCoefficient A' i j x)) := by
    have hRead : LB ∘ A' = (fun x =>
        matrixBilinearForm (fun i j => transposeTestCoefficient A' i j x)) := by
      funext x
      change matrixBilinearFormLinear (principalMatrix (A' x)) = _
      rw [matrixBilinearFormLinear_apply]
      rfl
    rw [← hRead]
    exact LB.lipschitzWith.comp hL
  have hEntry (i j : Fin 2) : LipschitzWith (Ke i j * L) (transposeTestCoefficient A' i j) :=
    (principalEntry i j).lipschitzWith.comp hL
  refine ⟨A', hA', hEq, hEll', hB, hEntry, ?_⟩
  intro i j x
  calc
    _ ≤ ‖fderiv ℝ (transposeTestCoefficient A' i j) x‖ * ‖e j‖ := le_opNorm _ _
    _ ≤ (Ke i j * L : ℝ≥0) := by
      rw [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one j, mul_one]
      exact norm_fderiv_le_of_lipschitz ℝ (hEntry i j)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_elliptic_ball_patch
