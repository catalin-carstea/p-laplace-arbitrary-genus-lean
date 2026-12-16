import WolffDilatedDistribution
import SurfaceDevelopingChartDensityAdjoint
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

noncomputable section

set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 195000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The (i,j) coefficient appearing in the differentiated test
∂ⱼ(aᵢⱼ ∂ᵢφ). -/
def transposeTestCoefficient (Aₜ : E → G →L[ℝ] E) (i j : Fin 2) (x : E) : ℝ :=
  (Aₜ x (EuclideanSpace.proj i)) j

private theorem fderiv_expanded (φ : E → ℝ) (x : E) :
    fderiv ℝ φ x = ∑ i : Fin 2, fderiv ℝ φ x (e i) • EuclideanSpace.proj i := by
  apply ContinuousLinearMap.ext
  intro y
  have h : ∑ i : Fin 2, y i • e i = y := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr y
  conv_lhs => rw [← h, map_sum]
  simp only [sum_apply, map_smul, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change y i * fderiv ℝ φ x (e i) = fderiv ℝ φ x (e i) * y i
  exact mul_comm .. 

theorem contDiff_transposeTestCoefficient {Aₜ : E → G →L[ℝ] E}
    (hA : ContDiff ℝ ∞ Aₜ) (i j : Fin 2) :
    ContDiff ℝ ∞ (transposeTestCoefficient Aₜ i j) := by
  let ev : (G →L[ℝ] E) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ E (EuclideanSpace.proj i))
  exact ev.contDiff.comp hA

private theorem contDiff_partial_chart {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ f x (e i)) :=
  (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp (hf.fderiv_right (m := ∞) (by simp))

private theorem contDiff_coordinateDivergence {b : E → E} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (coordinateDivergence b) := by
  change ContDiff ℝ ∞ (fun x => coordinateDivergence b x)
  simp_rw [coordinateDivergence_eq_sum]
  exact ContDiff.sum fun i _ => contDiff_partial_chart
    ((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp hb) i

theorem divergenceTransposePrincipal_eq_sum
    {Aₜ : E → G →L[ℝ] E} (hA : ContDiff ℝ ∞ Aₜ)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : E) :
    coordinateDivergence (fun x => Aₜ x (fderiv ℝ φ x)) q =
      ∑ i : Fin 2, ∑ j : Fin 2,
        fderiv ℝ (fun x => transposeTestCoefficient Aₜ i j x * fderiv ℝ φ x (e i)) q (e j) := by
  have hRead (j : Fin 2) :
      (fun x => (Aₜ x (fderiv ℝ φ x)) j) =
        fun x => ∑ i : Fin 2, transposeTestCoefficient Aₜ i j x * fderiv ℝ φ x (e i) := by
    funext x
    conv_lhs => rw [fderiv_expanded φ x, map_sum]
    have hSum := map_sum (EuclideanSpace.proj j : E →L[ℝ] ℝ)
      (fun i : Fin 2 => Aₜ x (fderiv ℝ φ x (e i) • EuclideanSpace.proj i)) Finset.univ
    change (EuclideanSpace.proj j : E →L[ℝ] ℝ)
      (∑ i : Fin 2, Aₜ x (fderiv ℝ φ x (e i) • EuclideanSpace.proj i)) = _
    rw [hSum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change fderiv ℝ φ x (e i) * transposeTestCoefficient Aₜ i j x = _
    exact mul_comm ..
  have hFD (j : Fin 2) :
      fderiv ℝ (fun x => (Aₜ x (fderiv ℝ φ x)) j) q =
        ∑ i : Fin 2, fderiv ℝ (fun x => transposeTestCoefficient Aₜ i j x * fderiv ℝ φ x (e i)) q := by
    rw [hRead]
    exact fderiv_fun_sum (fun i _ =>
      ((contDiff_transposeTestCoefficient hA i j).mul (contDiff_partial_chart hφ i)).differentiable
        (by simp) q)
  simp only [coordinateDivergence_eq_sum, hFD, sum_apply]
  rw [Finset.sum_comm]

private theorem dot_fderiv_chart (φ : E → ℝ) (q : E) (v : E) :
    fderiv ℝ φ q v = ∑ i : Fin 2, v i * fderiv ℝ φ q (e i) := by
  have hv : ∑ i : Fin 2, v i • e i = v := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  conv_lhs => rw [← hv, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- Rewrite the local rescaled distributional equation in precisely the
mixed-source convention used by mollification, on whole-space integrals
with zero extension from the testing region. -/
theorem divergenceTestEquation_to_mollifiedFormat
    {Ω : Opens E} {Aₜ : E → G →L[ℝ] E} {b : E → E} {c w H : E → ℝ}
    (hA : ContDiff ℝ ∞ Aₜ) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c)
    (hW : MemLp w 2 ((volume : Measure E).restrict Ω))
    (hH : MemLp H 2 ((volume : Measure E).restrict Ω))
    (hEquation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
      (∫ x in (Ω : Set E), w x * divergenceTestExpression Aₜ b c φ x) =
        ∫ x in (Ω : Set E), H x * φ x) :
    let u := (Ω : Set E).indicator w
    let F := (Ω : Set E).indicator (fun x => H x + (coordinateDivergence b x - c x) * w x)
    let S i := (Ω : Set E).indicator (fun x => -(b x i) * w x)
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, u x *
        fderiv ℝ (fun y => transposeTestCoefficient Aₜ i j y * fderiv ℝ (φ : E → ℝ) y (e i))
          x (e j)) =
        (∫ x, F x * φ x) - ∑ i : Fin 2, ∫ x, S i x * fderiv ℝ (φ : E → ℝ) x (e i) := by
  classical
  intro u F S φ hφ hφc hφs
  let η : E → ℝ := φ
  let ν := (volume : Measure E).restrict Ω
  let dη (i : Fin 2) (x : E) := fderiv ℝ η x (e i)
  let g (i j : Fin 2) (x : E) :=
    fderiv ℝ (fun y => transposeTestCoefficient Aₜ i j y * dη i y) x (e j)
  let d₀ := fun x => coordinateDivergence b x - c x
  let bᵢ (i : Fin 2) (x : E) := b x i
  have hη : ContDiff ℝ ∞ η := hφ
  have hηc : HasCompactSupport η := hφc
  have hηs : tsupport η ⊆ Ω := hφs
  have hdηc (i : Fin 2) : HasCompactSupport (dη i) := hηc.fderiv_apply ℝ (e i)
  have hdη (i : Fin 2) : ContDiff ℝ ∞ (dη i) := contDiff_partial_chart hη i
  have hgC (i j : Fin 2) : Continuous (g i j) :=
    (contDiff_partial_chart ((contDiff_transposeTestCoefficient hA i j).mul (hdη i)) j).continuous
  have hgS (i j : Fin 2) : HasCompactSupport (g i j) :=
    (HasCompactSupport.mul_left (f := transposeTestCoefficient Aₜ i j) (hdηc i)).fderiv_apply ℝ (e j)
  have hgi (i j : Fin 2) : Integrable (fun x => w x * g i j x) ν := by
    have hgLp : MemLp (g i j) 2 ν :=
      ((hgC i j).memLp_of_hasCompactSupport (hgS i j)).mono_measure Measure.restrict_le_self
    exact hW.integrable_mul hgLp
  have hηLp : MemLp η 2 ν :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  have hHη : Integrable (fun x => H x * η x) ν := hH.integrable_mul hηLp
  have hD₀ : Continuous d₀ := (contDiff_coordinateDivergence hb).continuous.sub hc.continuous
  have hWη₀ : Integrable (fun x => (d₀ x * w x) * η x) ν := by
    have htest : MemLp (fun x => d₀ x * η x) 2 ν :=
      ((hD₀.mul hη.continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.mul_left (f := d₀) hηc)).mono_measure Measure.restrict_le_self
    refine (hW.integrable_mul htest).congr (Eventually.of_forall fun x => ?_)
    change w x * (d₀ x * η x) = (d₀ x * w x) * η x
    ring
  have hWB (i : Fin 2) : Integrable (fun x => (-(bᵢ i x) * w x) * dη i x) ν := by
    have hc' : Continuous (bᵢ i) := (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp hb.continuous
    have htest : MemLp (fun x => -(bᵢ i x) * dη i x) 2 ν :=
      ((hc'.neg.mul (hdη i).continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.mul_left (f := fun x => -(bᵢ i x)) (hdηc i))).mono_measure Measure.restrict_le_self
    refine (hW.integrable_mul htest).congr (Eventually.of_forall fun x => ?_)
    change w x * (-(bᵢ i x) * dη i x) = (-(bᵢ i x) * w x) * dη i x
    ring
  have hD (x : E) :
      w x * divergenceTestExpression Aₜ b c η x =
        (∑ i : Fin 2, ∑ j : Fin 2, w x * g i j x) -
          (d₀ x * w x) * η x + ∑ i : Fin 2, (-(bᵢ i x) * w x) * dη i x := by
    rw [divergenceTestExpression, divergenceTransposePrincipal_eq_sum hA hη,
      coordinateDivergence_smul_of_differentiableAt
        (hη.differentiable (by simp) x) (hb.differentiable (by simp) x),
      dot_fderiv_chart]
    change w x * ((∑ i : Fin 2, ∑ j : Fin 2, g i j x) -
      ((∑ i : Fin 2, bᵢ i x * dη i x) + η x * coordinateDivergence b x) + c x * η x) = _
    have hNeg : (∑ i : Fin 2, (-(bᵢ i x) * w x) * dη i x) =
        -(∑ i : Fin 2, w x * (bᵢ i x * dη i x)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hNeg]
    simp only [mul_add, mul_sub, Finset.mul_sum, d₀, sub_mul]
    ring
  have hi₀ : Integrable (fun x => ∑ i : Fin 2, ∑ j : Fin 2, w x * g i j x) ν :=
    integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hgi i j
  have hiB : Integrable (fun x => ∑ i : Fin 2, (-(bᵢ i x) * w x) * dη i x) ν :=
    integrable_finsetSum Finset.univ fun i _ => hWB i
  have hE := hEquation η hη hηs
  change (∫ x, w x * divergenceTestExpression Aₜ b c η x ∂ν) = ∫ x, H x * η x ∂ν at hE
  simp_rw [hD] at hE
  let U₀ (x : E) := ∑ i : Fin 2, ∑ j : Fin 2, w x * g i j x
  let W₀ (x : E) := (d₀ x * w x) * η x
  let B₀ (x : E) := ∑ i : Fin 2, (-(bᵢ i x) * w x) * dη i x
  change (∫ x, (U₀ - W₀ + B₀) x ∂ν) = ∫ x, H x * η x ∂ν at hE
  have hIU : Integrable U₀ ν := hi₀
  have hIW : Integrable W₀ ν := hWη₀
  have hIB : Integrable B₀ ν := hiB
  have hadd : (∫ x, (U₀ - W₀ + B₀) x ∂ν) =
      (∫ x, (U₀ - W₀) x ∂ν) + ∫ x, B₀ x ∂ν := integral_add (hIU.sub hIW) hIB
  have hsub : (∫ x, (U₀ - W₀) x ∂ν) =
      (∫ x, U₀ x ∂ν) - ∫ x, W₀ x ∂ν := integral_sub hIU hIW
  rw [hsub] at hadd
  have hE' := hadd.symm.trans hE
  dsimp only [U₀, B₀] at hE'
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun j _ => hgi i j),
    integral_finsetSum Finset.univ (fun i _ => hWB i)] at hE' 
  have hJ (i : Fin 2) : (∫ x, ∑ j : Fin 2, w x * g i j x ∂ν) =
      ∑ j : Fin 2, ∫ x, w x * g i j x ∂ν :=
    integral_finsetSum Finset.univ (fun j _ => hgi i j)
  simp_rw [hJ] at hE'
  dsimp only [W₀] at hE'
  have h₀ :
      (∫ x, F x * η x) = (∫ x, H x * η x ∂ν) + ∫ x, (d₀ x * w x) * η x ∂ν := by
    have he : (fun x => F x * η x) = (Ω : Set E).indicator (fun x => (H x + d₀ x * w x) * η x) := by
      funext x
      by_cases hx : x ∈ (Ω : Set E) <;> simp [F, d₀, hx]
    rw [he, integral_indicator Ω.isOpen.measurableSet]
    change (∫ x, (H x + d₀ x * w x) * η x ∂ν) = _
    simp_rw [add_mul]
    exact integral_add hHη hWη₀
  have h₁ (i : Fin 2) :
      (∫ x, S i x * dη i x) = ∫ x, (-(bᵢ i x) * w x) * dη i x ∂ν := by
    have he : (fun x => S i x * dη i x) =
        (Ω : Set E).indicator (fun x => (-(bᵢ i x) * w x) * dη i x) := by
      funext x
      by_cases hx : x ∈ (Ω : Set E) <;> simp [S, bᵢ, hx]
    rw [he, integral_indicator Ω.isOpen.measurableSet]
  have h₂ (i j : Fin 2) : (∫ x, u x * g i j x) = ∫ x, w x * g i j x ∂ν := by
    have he : (fun x => u x * g i j x) = (Ω : Set E).indicator (fun x => w x * g i j x) := by
      funext x
      by_cases hx : x ∈ (Ω : Set E) <;> simp [u, hx]
    rw [he, integral_indicator Ω.isOpen.measurableSet]
  change (∑ i : Fin 2, ∑ j : Fin 2, ∫ x, u x * g i j x) =
    (∫ x, F x * η x) - ∑ i : Fin 2, ∫ x, S i x * dη i x
  simp_rw [h₂, h₁, h₀]
  linarith only [hE']

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.divergenceTestEquation_to_mollifiedFormat
