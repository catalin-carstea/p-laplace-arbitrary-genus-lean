import WeightedLpConductivity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

open Filter Matrix MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

local instance : MeasurableSpace Mat₂ := inferInstanceAs (MeasurableSpace (Fin 2 → Fin 2 → ℝ))
local instance : BorelSpace Mat₂ := inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℝ))
local instance : TopologicalSpace.PseudoMetrizableSpace Mat₂ :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
local instance : SecondCountableTopology Mat₂ := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))


/-- The chart weight is absorbed into the Cholesky factor of the singular
conductivity. The field may become unbounded near the zero background. -/
def singularConductivityFactor (p w : ℝ) (G : Mat₂) (a : Covector) : Plane →L[ℝ] Plane :=
  Real.sqrt w • conductivityFactorCLM p G a

private theorem measurable_inv_mat₂ : Measurable (Inv.inv : Mat₂ → Mat₂) := by
  let d : Mat₂ → ℝ := fun A => A.det
  let B : Mat₂ → Mat₂ := fun A => A.adjugate
  have hd : Measurable d := (show Continuous d from continuous_id.matrix_det).measurable
  have hB : Measurable B := (show Continuous B from continuous_id.matrix_adjugate).measurable
  have hdi : Measurable (fun A : Mat₂ => (d A)⁻¹) := hd.inv
  have hm : Measurable (fun A : Mat₂ => (d A)⁻¹ • B A) := hdi.smul hB
  have he : (Inv.inv : Mat₂ → Mat₂) = (fun A : Mat₂ => (d A)⁻¹ • B A) := by
    funext A
    change A⁻¹ = A.det⁻¹ • A.adjugate
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  exact he.symm ▸ hm

set_option maxHeartbeats 1200000 in
private theorem measurable_conductivity (p : ℝ) :
    Measurable (fun z : Mat₂ × Covector => conductivity p z.1 z.2) := by
  have hInv : Measurable (fun z : Mat₂ × Covector => z.1⁻¹) :=
    measurable_inv_mat₂.comp measurable_fst
  have hm : Continuous (fun z : Mat₂ × Covector => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hv : Measurable (fun z : Mat₂ × Covector => z.1⁻¹ *ᵥ z.2) :=
    hm.measurable.comp (hInv.prodMk measurable_snd)
  have hd : Continuous (fun z : Covector × Covector => z.1 ⬝ᵥ z.2) :=
    continuous_fst.dotProduct continuous_snd
  have hq : Measurable (fun z : Mat₂ × Covector => lengthSq z.1 z.2) :=
    hd.measurable.comp (measurable_snd.prodMk hv)
  have hp : Measurable (fun r : ℝ => r ^ (p - 2)) :=
    measurable_of_continuousOn_compl_singleton 0
      (fun r hr => (Real.continuousAt_rpow_const r _ (Or.inl hr)).continuousWithinAt)
  have hh : Continuous (fun z : Covector => vecMulVec z z) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply i).mul (continuous_apply j)
  have hsc : Measurable (fun z : Mat₂ × Covector =>
      Real.sqrt z.1.det * Real.sqrt (lengthSq z.1 z.2) ^ (p - 2)) :=
    (Real.continuous_sqrt.measurable.comp continuous_fst.matrix_det.measurable).mul
      (hp.comp (Real.continuous_sqrt.measurable.comp hq))
  have hu : Measurable (fun z : Mat₂ × Covector => (p - 2) / lengthSq z.1 z.2) :=
    measurable_const.div hq
  have hadd : Continuous (fun z : Mat₂ × Mat₂ => z.1 + z.2) :=
    continuous_fst.add continuous_snd
  have houter : Measurable (fun z : Mat₂ × Covector =>
      ((p - 2) / lengthSq z.1 z.2) • vecMulVec (z.1⁻¹ *ᵥ z.2) (z.1⁻¹ *ᵥ z.2)) :=
    hu.smul (hh.measurable.comp hv)
  have hm' : Measurable (fun z : Mat₂ × Covector =>
      z.1⁻¹ + ((p - 2) / lengthSq z.1 z.2) • vecMulVec (z.1⁻¹ *ᵥ z.2) (z.1⁻¹ *ᵥ z.2)) :=
    hadd.measurable.comp (hInv.prodMk houter)
  exact hsc.smul hm' 

private theorem measurable_cholesky₂ : Measurable cholesky₂ := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  have hroot : Measurable (fun G : Mat₂ => Real.sqrt (G 0 0)) :=
    (Real.continuous_sqrt.comp (continuous_id.matrix_elem 0 0)).measurable
  have hdet : Measurable (fun G : Mat₂ => Real.sqrt G.det) :=
    (Real.continuous_sqrt.comp continuous_id.matrix_det).measurable
  fin_cases i <;> fin_cases j
  · simpa [cholesky₂] using hroot
  · change Measurable (fun G : Mat₂ => G 0 1 / Real.sqrt (G 0 0))
    exact (continuous_id.matrix_elem 0 1).measurable.div hroot
  · simp [cholesky₂]
  · change Measurable (fun G : Mat₂ => Real.sqrt G.det / Real.sqrt (G 0 0))
    exact hdet.div hroot

set_option maxHeartbeats 450000 in
/-- The factor is measurable even at a critical point. No uniform upper
bound, continuity at the critical set, or positive lower bound is needed. -/
theorem aestronglyMeasurable_singularConductivityFactor {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} {G : X → Mat₂} {a : X → Covector} (p : ℝ)
    (hw : AEStronglyMeasurable w μ) (hG : AEStronglyMeasurable G μ) (ha : AEStronglyMeasurable a μ) :
    AEStronglyMeasurable (fun x => singularConductivityFactor p (w x) (G x) (a x)) μ := by
  let eqv : Mat₂ ≃ₗ[ℝ] (Plane →L[ℝ] Plane) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have heqv : Continuous (fun G : Mat₂ => (Matrix.toEuclideanLin G).toContinuousLinearMap) :=
    eqv.toLinearMap.continuous_of_finiteDimensional
  let v : X → Mat₂ × Covector := fun x => (G x, a x)
  let F : Mat₂ × Covector → Mat₂ := fun z => conductivity p z.1 z.2
  let L : Mat₂ → (Plane →L[ℝ] Plane) := fun B =>
    (Matrix.toEuclideanLin B).toContinuousLinearMap
  have harg : AEMeasurable v μ := hG.aemeasurable.prodMk ha.aemeasurable
  have hm₁ : AEMeasurable (F ∘ v) μ :=
    Measurable.comp_aemeasurable (g := F) (f := v) (measurable_conductivity p) harg
  have hm₂ : AEMeasurable (cholesky₂ ∘ (F ∘ v)) μ :=
    Measurable.comp_aemeasurable (g := cholesky₂) (f := F ∘ v) measurable_cholesky₂ hm₁
  have hm₃ : AEStronglyMeasurable (cholesky₂ ∘ (F ∘ v)) μ := hm₂.aestronglyMeasurable
  have hF : AEStronglyMeasurable (L ∘ (cholesky₂ ∘ (F ∘ v))) μ :=
    Continuous.comp_aestronglyMeasurable (g := L) (f := cholesky₂ ∘ (F ∘ v)) heqv hm₃
  have hS := Real.continuous_sqrt.comp_aestronglyMeasurable hw
  have h := hS.smul hF
  change AEStronglyMeasurable (fun x => Real.sqrt (w x) • L (cholesky₂ (F (v x)))) μ
  exact h

/-- The squared norm retains precisely the weighted metric integrand,
including the zero-background branch. -/
theorem norm_singularConductivityFactor_sq {p w : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hw : 0 ≤ w)
    {G : Mat₂} (hG : G.PosDef) (a : Covector) (v : Plane) :
    ‖singularConductivityFactor p w G a v‖ ^ (2 : ℕ) =
      w * (WithLp.ofLp v ⬝ᵥ conductivity p G a *ᵥ WithLp.ofLp v) := by
  have hC : (conductivity p G a).PosDef ∨ conductivity p G a = 0 := by
    by_cases ha : a = 0
    · exact Or.inr (ha ▸ conductivity_zero_of_exponent_ne_two hp₂.ne G)
    · exact Or.inl (conductivity_posDef hp hG ha)
  rw [singularConductivityFactor, _root_.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw]
  exact congrArg (w * ·) (norm_cholesky₂_clm_sq hC v)

end PLaplaceGenus

#print axioms PLaplaceGenus.aestronglyMeasurable_singularConductivityFactor
#print axioms PLaplaceGenus.norm_singularConductivityFactor_sq
