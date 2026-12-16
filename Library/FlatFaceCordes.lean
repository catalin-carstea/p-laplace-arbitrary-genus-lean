import FlatFaceHessianFrobenius
import TauPlanarCordesMeasurable

open Filter Set MeasureTheory Matrix TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev b := normalPlaneBasis
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Matrix of a normal-plane operator in its adapted Cartesian basis. The
first matrix index is the output coordinate. -/
def normalPlaneOperatorMatrixL : (E →L[ℝ] E) →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := fun D i j => weakHessianEntry (b j) (b i) D
    map_add' := fun A B => by
      ext i j
      exact map_add (weakHessianEntry (b j) (b i)) A B
    map_smul' := fun c A => by
      ext i j
      exact map_smul (weakHessianEntry (b j) (b i)) c A
  }

private theorem normalPlaneOperatorMatrix_norm (D : E →L[ℝ] E) :
    ‖normalPlaneOperatorMatrixL D‖ = ‖normalPlaneHessianFrobeniusL D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_sq_frobenius_fin_two, EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [Fin.sum_univ_two]
  change (weakHessianEntry (b 0) (b 0) D) ^ 2 + (weakHessianEntry (b 1) (b 0) D) ^ 2 +
    ((weakHessianEntry (b 0) (b 1) D) ^ 2 + (weakHessianEntry (b 1) (b 1) D) ^ 2) =
    (weakHessianEntry (b 0) (b 0) D) ^ 2 + (weakHessianEntry (b 0) (b 1) D) ^ 2 +
    ((weakHessianEntry (b 1) (b 0) D) ^ 2 + (weakHessianEntry (b 1) (b 1) D) ^ 2)
  ring

set_option maxHeartbeats 2800000 in
/-- Uniform Cordes absorption on a flat half-space with a zero trace and a
measurable coefficient defect specified on the actual Hessian. -/
theorem flatFace_Cordes_hessian_estimate {a q : ℝ}
    (hq : 0 ≤ q) (hq₁ : q < 1)
    (u : Wkp Vol (normalHalfSpace a) 2 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule Vol (normalHalfSpace a) 2)
    {F : E → ℝ} {A : E → Mat}
    (hF : MemLp F 2 ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)))
    (herr : ∀ᵐ x ∂(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E),
      ‖A x‖ ≤ q ∧ traceCLM ℝ E (Wkp.iteratedGradient 1 u x) - F x =
        ∑ i, ∑ j, A x i j * normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 u x) i j) :
    let μ := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
    (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 u x)) 2 μ).toReal ≤
      (eLpNorm F 2 μ).toReal / (1 - q) := by
  intro μ
  let D := Wkp.iteratedGradient 1 u
  let H := fun x => normalPlaneOperatorMatrixL (D x)
  let T := fun x => traceCLM ℝ E (D x)
  let B := fun x => normalPlaneHessianFrobeniusL (D x)
  have hH : MemLp H 2 μ := normalPlaneOperatorMatrixL.comp_memLp' (Lp.memLp D)
  have hB : MemLp B 2 μ := normalPlaneHessianFrobeniusL.comp_memLp' (Lp.memLp D)
  have hT : MemLp T 2 μ := (traceCLM ℝ E).comp_memLp' (Lp.memLp D)
  have hN : eLpNorm H 2 μ = eLpNorm B 2 μ :=
    eLpNorm_congr_norm_ae hH.aestronglyMeasurable hB.aestronglyMeasurable
      (Eventually.of_forall fun x => normalPlaneOperatorMatrix_norm (D x))
  have hEqLp : ‖normalPlaneHessianFrobeniusL.compLpL 2 μ D‖ = ‖(traceCLM ℝ E).compLpL 2 μ D‖ :=
    flatFace_weakHessian_frobenius_norm_eq_trace u hu
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (normalPlaneHessianFrobeniusL.coeFn_compLpL D),
    eLpNorm_congr_ae ((traceCLM ℝ E).coeFn_compLpL D)] at hEqLp
  have heb : eLpNorm B 2 μ = eLpNorm T 2 μ :=
    (ENNReal.toReal_eq_toReal_iff' hB.eLpNorm_ne_top hT.eLpNorm_ne_top).mp hEqLp
  exact planarCordes_measurable_absorption hq hq₁ hH hF hT (hN.trans heb) herr

end PLaplaceGenus

#print axioms PLaplaceGenus.flatFace_Cordes_hessian_estimate
