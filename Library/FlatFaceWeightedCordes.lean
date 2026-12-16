import FlatFaceCordes
import WeightedGradientSquared
import WeightedCordesAbsorption
import L2WeightedSource

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal ContDiff Gradient InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev b := normalPlaneBasis
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem norm_matrix_hessian_eq_frobenius (D : E →L[ℝ] E) :
    ‖normalPlaneOperatorMatrixL D‖ = ‖normalPlaneHessianFrobeniusL D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_sq_frobenius_fin_two, EuclideanSpace.real_norm_sq_eq,
    ← Finset.univ_product_univ, Finset.sum_product]
  simp only [Fin.sum_univ_two]
  let H := fun i j => weakHessianEntry (b i) (b j) D
  change H 0 0 ^ 2 + H 1 0 ^ 2 + (H 0 1 ^ 2 + H 1 1 ^ 2) =
    H 0 0 ^ 2 + H 0 1 ^ 2 + (H 1 0 ^ 2 + H 1 1 ^ 2)
  ring

set_option maxHeartbeats 2900000 in
/-- The zero-trace half-space Hessian and its matrix trace have equal
square seminorms in the precise matrix representation of Cordes. -/
theorem flatFace_matrix_eLpNorm_eq_trace {a : ℝ}
    (w : Wkp Vol (normalHalfSpace a) 2 2)
    (hw : Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace a) 2) :
    let ν := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
    eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)) 2 ν =
      eLpNorm (fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 w x)) 2 ν := by
  intro ν
  let D := Wkp.iteratedGradient 1 w
  let B := fun x => normalPlaneHessianFrobeniusL (D x)
  let T := fun x => traceCLM ℝ E (D x)
  let H := fun x => normalPlaneOperatorMatrixL (D x)
  have hH : MemLp H 2 ν := normalPlaneOperatorMatrixL.comp_memLp' (Lp.memLp D)
  have hB : MemLp B 2 ν := normalPlaneHessianFrobeniusL.comp_memLp' (Lp.memLp D)
  have hT : MemLp T 2 ν := (traceCLM ℝ E).comp_memLp' (Lp.memLp D)
  have hN : eLpNorm H 2 ν = eLpNorm B 2 ν :=
    eLpNorm_congr_norm_ae hH.aestronglyMeasurable hB.aestronglyMeasurable
      (Eventually.of_forall fun x => norm_matrix_hessian_eq_frobenius (D x))
  have hEq : ‖normalPlaneHessianFrobeniusL.compLpL 2 ν D‖ = ‖(traceCLM ℝ E).compLpL 2 ν D‖ :=
    flatFace_weakHessian_frobenius_norm_eq_trace w hw
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (normalPlaneHessianFrobeniusL.coeFn_compLpL D),
    eLpNorm_congr_ae ((traceCLM ℝ E).coeFn_compLpL D)] at hEq
  exact hN.trans ((ENNReal.toReal_eq_toReal_iff' hB.eLpNorm_ne_top hT.eLpNorm_ne_top).1 hEq)

set_option maxHeartbeats 1200000 in
/-- The weighted cutoff estimate absorbs the cutoff gradient term, so
only the L² potential and the prescribed lift forcing remain. -/
theorem flatFace_weighted_Cordes_cutoff
    {a q C B : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (v : W1p Vol (normalHalfSpace a) 2) (hv : v ∈ w1p0Submodule Vol (normalHalfSpace a) 2)
    (w : Wkp Vol (normalHalfSpace a) 2 2)
    (hw₀ : Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace a) 2)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hgrad : ∀ x, ‖∇ η x‖ ≤ B)
    (hw : (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)]
      fun x => η x ^ 2 * W1p.value v x)
    {A : E → Mat} {F L : E → ℝ}
    (hF : AEStronglyMeasurable F ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)))
    (hL : MemLp L 2 ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)))
    (herr : ∀ᵐ x ∂(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E),
      ‖A x‖ ≤ q ∧ traceCLM ℝ E (Wkp.iteratedGradient 1 w x) - F x =
        ∑ i, ∑ j, A x i j * normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x) i j)
    (hsource : ∀ᵐ x ∂(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E),
      ‖F x‖ ≤ C * (‖η x • W1p.gradient v x‖ + ‖W1p.value v x‖) + ‖L x‖) :
    let ν := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
    let c := C / (1 - q)
    let X := (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)) 2 ν).toReal
    X ≤ (c * (2 * c + 2 * B + 2 + (c + 1))) * ‖W1p.value v‖ +
      2 * ((eLpNorm L 2 ν).toReal / (1 - q)) := by
  intro ν c X
  let g := (W1p.gradient v : E → E)
  let U := ‖W1p.value v‖
  let Gf := fun x => η x • g x
  let G := (eLpNorm Gf 2 ν).toReal
  let Y := (eLpNorm L 2 ν).toReal / (1 - q)
  let H := fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)
  have hGf : MemLp Gf 2 ν := by
    obtain ⟨M, _, hM, _⟩ :=
      ((hη.of_le (by simp) : ContDiff ℝ 1 η).exists_abs_le_and_norm_gradient_le hηc)
    have hg : MemLp g 2 ν := Lp.memLp _
    refine hg.of_le_mul (c := M) (hη.continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable) ?_
    filter_upwards [] with x
    change ‖η x • g x‖ ≤ M * ‖g x‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  have hV := Lp.memLp (W1p.value v)
  have hSource' : ∀ᵐ x ∂ν, ‖F x‖ ≤ C * (‖‖Gf x‖‖ + ‖W1p.value v x‖) + ‖L x‖ := by
    simpa only [norm_norm] using hsource
  obtain ⟨hF', hFn⟩ := memLp_and_norm_le_of_weighted_source hC hF hGf.norm hV hL hSource'
  rw [eLpNorm_norm Gf hGf.aestronglyMeasurable, ← Lp.norm_def] at hFn
  have hT : X ≤ (eLpNorm F 2 ν).toReal / (1 - q) := flatFace_Cordes_hessian_estimate hq hq₁ w hw₀ hF' herr
  have hFNorm : (eLpNorm F 2 ν).toReal ≤ C * (G + U) + (eLpNorm L 2 ν).toReal := hFn
  have hX : X ≤ c * (G + U) + Y := by
    exact hT.trans ((div_le_div_of_nonneg_right hFNorm (sub_nonneg.mpr hq₁.le)).trans_eq (by
      dsimp only [c, Y]
      rw [add_div]; ring))
  have hIBP := weighted_gradient_norm_sq_le v hv w hη hηc hw hB hgrad
  change G ^ 2 ≤ U * (eLpNorm (fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 w x)) 2 ν).toReal +
    (2 * B) * U * G at hIBP
  have hNormTrace : eLpNorm H 2 ν =
      eLpNorm (fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 w x)) 2 ν :=
    flatFace_matrix_eLpNorm_eq_trace w hw₀
  have hTval : (eLpNorm (fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 w x)) 2 ν).toReal = X :=
    congrArg ENNReal.toReal hNormTrace.symm
  rw [hTval] at hIBP
  have hfinal := weighted_hessian_le_of_energy_and_trace (X := X) (G := G) (U := U)
    (Y := Y) (C := c) (B := 1) (D := 2 * B)
    ENNReal.toReal_nonneg (norm_nonneg _) (by dsimp [Y]; positivity)
    (div_nonneg hC (sub_nonneg.mpr hq₁.le)) zero_le_one (by positivity)
    hX (by simpa only [one_mul] using hIBP)
  simpa only [one_mul, mul_one, U, Y] using hfinal

end PLaplaceGenus

#print axioms PLaplaceGenus.flatFace_weighted_Cordes_cutoff
