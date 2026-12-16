import WolffCoordinateNormalizedResidual
import WolffChartFrameOps
import Proof.WolffFastEvaluation

noncomputable section

open Function Filter Set
open scoped ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E × ℝ

-- Unified-env adaptation: the rec-layer ChartStrongWeakDivergence keeps this lemma private
-- (the paper tree's copy is public); local copy, statement and proof unchanged.
section DivergenceBridge
open Filter Function MeasureTheory Set
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem coordinateDivergence_smul_at {φ : E → ℝ} {J : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hJ : DifferentiableAt ℝ J x) :
    coordinateDivergence (fun y => φ y • J y) x =
      fderiv ℝ φ x (J x) + φ x * coordinateDivergence J x := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, Finset.mul_sum]
  have h (i : Fin 2) :
      fderiv ℝ (fun y => (φ y • J y) i) x (e i) =
        J x i * fderiv ℝ φ x (e i) + φ x * fderiv ℝ (fun y => J y i) x (e i) := by
    let ev : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
    have hj : DifferentiableAt ℝ (fun y => J y i) x := ev.differentiableAt.comp x hJ
    change fderiv ℝ (fun y => φ y * J y i) x (e i) = _
    have hmul := (hφ.hasFDerivAt.mul hj.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => φ y * J y i) x = _ at hmul
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib]
  congr 1
  have hre := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (J x)
  simp only [EuclideanSpace.basisFun_repr] at hre
  conv_rhs => rw [← hre, map_sum]
  simp only [map_smul, smul_eq_mul]

end DivergenceBridge


/-- The independent slow x, slow y and fast s directions in a developing chart. -/
def wolffDevelopedProfileDirection (i : Fin 3) (_ : D) : D :=
  ![(chartAxis 0, 0), (chartAxis 1, 0), (0, 1)] i

/-- Evaluation of the independent phase at the manuscript's y/h. -/
def wolffDevelopedFastGraph (h : ℝ) : E →L[ℝ] D :=
  fastPhaseGraph (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) h

theorem wolffDevelopedFastGraph_apply (h : ℝ) (x : E) :
    wolffDevelopedFastGraph h x = (x, x 1 / h) := by
  change (x, h⁻¹ * x 1) = (x, x 1 / h)
  rw [div_eq_mul_inv, mul_comm (x 1)]

theorem fderiv_wolffDevelopedFastGraph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : D → F} {h : ℝ} {x : E} (hA : DifferentiableAt ℝ A (wolffDevelopedFastGraph h x))
    (i : Fin 2) :
    fderiv ℝ (A ∘ wolffDevelopedFastGraph h) x (chartAxis i) =
      fderiv ℝ A (wolffDevelopedFastGraph h x) (chartAxis i, 0) +
        (if i = 1 then h⁻¹ else 0) • fderiv ℝ A (wolffDevelopedFastGraph h x) (0, 1) := by
  have he : wolffDevelopedFastGraph h (chartAxis i) =
      (chartAxis i, 0) + (if i = 1 then h⁻¹ else 0) • (0, (1 : ℝ)) := by
    ext
    · fin_cases i <;> simp [wolffDevelopedFastGraph_apply]
    · fin_cases i <;> simp [wolffDevelopedFastGraph_apply, chartAxis, EuclideanSpace.basisFun_apply]
  rw [(hA.hasFDerivAt.comp x (wolffDevelopedFastGraph h).hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, he, map_add, map_smul]

theorem coordinateDivergence_wolffDevelopedFastGraph
    {A : D → E} {h : ℝ} {x : E} (hA : DifferentiableAt ℝ A (wolffDevelopedFastGraph h x)) :
    coordinateDivergence (A ∘ wolffDevelopedFastGraph h) x =
      (fderiv ℝ A (wolffDevelopedFastGraph h x) (chartAxis 0, 0)) 0 +
      (fderiv ℝ A (wolffDevelopedFastGraph h x) (chartAxis 1, 0)) 1 +
      h⁻¹ * (fderiv ℝ A (wolffDevelopedFastGraph h x) (0, 1)) 1 := by
  let F := A ∘ wolffDevelopedFastGraph h
  have hF : DifferentiableAt ℝ F x := hA.comp x (wolffDevelopedFastGraph h).differentiableAt
  have he (i : Fin 2) :
      fderiv ℝ (fun y => F y i) x (chartAxis i) = (fderiv ℝ F x (chartAxis i)) i := by
    exact congrArg (fun L : E →L[ℝ] ℝ => L (chartAxis i))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt).fderiv)
  rw [coordinateDivergence_eq_sum, Fin.sum_univ_two]
  change fderiv ℝ (fun y => F y 0) x (chartAxis 0) +
    fderiv ℝ (fun y => F y 1) x (chartAxis 1) = _
  rw [he 0, he 1]
  change (fderiv ℝ (A ∘ wolffDevelopedFastGraph h) x (chartAxis 0)) 0 +
    (fderiv ℝ (A ∘ wolffDevelopedFastGraph h) x (chartAxis 1)) 1 = _
  rw [fderiv_wolffDevelopedFastGraph hA, fderiv_wolffDevelopedFastGraph hA]
  simp [PiLp.add_apply, PiLp.smul_apply, add_assoc]

/-- The developed flux has precisely the leading phase derivative, the
slow divergence and the logarithmic conductivity derivative. -/
theorem coordinateDivergence_wolffDevelopedFastFlux
    (p : ℝ) {h : ℝ} (hh : 0 < h) {γ : E → ℝ} {A : D → E} {x : E}
    (hγ : DifferentiableAt ℝ γ x)
    (hA : DifferentiableAt ℝ A (wolffDevelopedFastGraph h x)) (ℓ : Fin 2 → ℝ)
    (hℓ : ∀ i, fderiv ℝ γ x (chartAxis i) = γ x * ℓ i) :
    let z := wolffDevelopedFastGraph h x
    coordinateDivergence (fun y =>
        (h ^ (1-p) * Real.exp ((p-1)*y 0/h)) • (γ y • A (wolffDevelopedFastGraph h y))) x =
      γ x * h ^ (-p) * Real.exp ((p-1)*x 0/h) *
        ((p-1) * A z 0 + (fderiv ℝ A z (0, 1)) 1 +
          h * ((fderiv ℝ A z (chartAxis 0, 0)) 0 + (fderiv ℝ A z (chartAxis 1, 0)) 1 +
            ℓ 0 * A z 0 + ℓ 1 * A z 1)) := by
  intro z
  let F := A ∘ wolffDevelopedFastGraph h
  have hF : DifferentiableAt ℝ F x := hA.comp x (wolffDevelopedFastGraph h).differentiableAt
  have hW : DifferentiableAt ℝ (fun y => γ y • F y) x := hγ.smul hF
  change coordinateDivergence (fun y => (h ^ (1-p) * Real.exp ((p-1)*y 0/h)) • (γ y • F y)) x = _
  rw [coordinateDivergence_scaled_expFlux p h hh hW, coordinateDivergence_smul_at hγ hF]
  have hRead : fderiv ℝ γ x (F x) = γ x * ℓ 0 * (F x) 0 + γ x * ℓ 1 * (F x) 1 := by
    have hrepr : ∑ i, F x i • chartAxis i = F x :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (F x)
    conv_lhs => rw [← hrepr, map_sum]
    simp only [map_smul, smul_eq_mul, hℓ, Fin.sum_univ_two]
    ring
  change _ * ((p-1) * (γ x * F x 0) +
    h * (fderiv ℝ γ x (F x) + γ x * coordinateDivergence F x)) = _
  have hDiv := coordinateDivergence_wolffDevelopedFastGraph hA
  change coordinateDivergence F x = _ at hDiv
  rw [hRead, hDiv]
  change _ = γ x * h ^ (-p) * Real.exp ((p-1)*x 0/h) * _
  dsimp only [F, z, Function.comp_apply]
  field_simp [hh.ne']
  ring

#print axioms coordinateDivergence_wolffDevelopedFastFlux
end PLaplaceGenus.Wolff
