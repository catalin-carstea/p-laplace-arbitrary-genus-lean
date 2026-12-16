import NormalReflectionLpReadoutEnergy
import WholeSpaceHessianEnergy
import HalfBallTrace

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev N := NormalPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure N)
local notation "ν" => (Measure.restrict (volume : Measure N) ((⊤ : Opens N) : Set N))
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The orthonormal basis in the flat half-space coordinates, with the
normal axis first. -/
def normalPlaneBasis : OrthonormalBasis (Fin 2) ℝ N := e.map chartToNormalPlane

private def axisSign (i : Fin 2) : ℝ := if i = 0 then -1 else 1

private theorem axisSign_sq (i : Fin 2) : axisSign i ^ 2 = 1 := by
  by_cases h : i = 0 <;> norm_num [axisSign, h]

private theorem normalPlaneBasis_axis (i : Fin 2) :
    normalLinearReflection ℝ (normalPlaneBasis i) = axisSign i • normalPlaneBasis i := by
  have h₀ : normalPlaneBasis 0 = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
    rw [normalPlaneBasis, OrthonormalBasis.map_apply]
    apply (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).injective
    change (e 0 0, e 0 1) = (1, 0)
    simp [EuclideanSpace.basisFun_apply]
  have h₁ : normalPlaneBasis 1 = WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := by
    rw [normalPlaneBasis, OrthonormalBasis.map_apply]
    apply (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).injective
    change (e 1 0, e 1 1) = (0, 1)
    simp [EuclideanSpace.basisFun_apply]
  fin_cases i
  · change normalLinearReflection ℝ (normalPlaneBasis 0) = axisSign 0 • normalPlaneBasis 0
    rw [h₀, normalLinearReflection_toLp_one_zero]
    simp [axisSign]
  · change normalLinearReflection ℝ (normalPlaneBasis 1) = axisSign 1 • normalPlaneBasis 1
    rw [h₁, normalLinearReflection_toLp_zero]
    simp [axisSign]

private theorem weakHessianEntry_reflection (i j : Fin 2) (A : N →L[ℝ] N) :
    weakHessianEntry (normalPlaneBasis i) (normalPlaneBasis j)
      ((normalLinearReflection ℝ : N →L[ℝ] N) ∘L A ∘L
        (normalLinearReflection ℝ : N →L[ℝ] N)) =
      (axisSign i * axisSign j) * weakHessianEntry (normalPlaneBasis i) (normalPlaneBasis j) A := by
  let b := normalPlaneBasis
  change ⟪b j, normalLinearReflection ℝ (A (normalLinearReflection ℝ (b i)))⟫_ℝ =
    (axisSign i * axisSign j) * ⟪b j, A (b i)⟫_ℝ
  rw [← inner_normalLinearReflection_left_eq_right, normalPlaneBasis_axis j, normalPlaneBasis_axis i,
    map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

set_option maxHeartbeats 2600000 in
/-- The sharp planar half-space Hessian estimate for zero Dirichlet trace,
with constant one in the Frobenius L² norm. -/
theorem flatFace_weakHessian_energy_eq_trace {a : ℝ}
    (u : Wkp Vol (normalHalfSpace a) 2 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule Vol (normalHalfSpace a) 2) :
    let b := normalPlaneBasis
    let μ := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set N)
    ∑ i, ∑ j, ‖(weakHessianEntry (b i) (b j)).compLpL 2 μ (Wkp.iteratedGradient 1 u)‖ ^ 2 =
      ‖(traceCLM ℝ N).compLpL 2 μ (Wkp.iteratedGradient 1 u)‖ ^ 2 := by
  intro b μ
  obtain ⟨w, _, hw⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection u hu
  have hA (i j : Fin 2) :
      ‖(weakHessianEntry (b i) (b j)).compLpL 2 ν (Wkp.iteratedGradient 1 w)‖ ^ 2 =
        2 * ‖(weakHessianEntry (b i) (b j)).compLpL 2 μ (Wkp.iteratedGradient 1 u)‖ ^ 2 :=
    norm_sq_oddHessian_readout (s := axisSign i * axisSign j)
      (by rw [mul_pow, axisSign_sq, axisSign_sq, mul_one]) _ (weakHessianEntry_reflection i j) hw
  have hT :
      ‖(traceCLM ℝ N).compLpL 2 ν (Wkp.iteratedGradient 1 w)‖ ^ 2 =
        2 * ‖(traceCLM ℝ N).compLpL 2 μ (Wkp.iteratedGradient 1 u)‖ ^ 2 := by
    refine norm_sq_oddHessian_readout (s := 1) (by norm_num) _ (fun A => ?_) hw
    have h := (normalLinearReflection ℝ).toContinuousLinearEquiv.traceCLM_comp_comp_symm A
    rw [← LinearIsometryEquiv.toContinuousLinearEquiv_symm, normalLinearReflection_symm] at h
    rw [one_mul, h]
  have h := wholeSpace_weakHessian_energy_eq_trace b w
  simp_rw [hA, hT, ← Finset.mul_sum] at h
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.flatFace_weakHessian_energy_eq_trace
