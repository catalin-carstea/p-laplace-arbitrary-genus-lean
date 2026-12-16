import FlatFaceWeightedCordes
import RelativeCutoffHessianBound
import CordesCutoffSource
import NormalPlaneOperatorPairing

open Filter Set MeasureTheory Matrix TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal ContDiff Gradient InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 5400000 in
/-- Localize a normalized strong equation at a flat face and absorb the
weighted cutoff error in the square Hessian estimate. The normalized
inhomogeneous term is allowed to grow linearly in the gradient. -/
theorem exists_normalizedFlatFace_Cordes_cutoff
    {a q B B₂ C₀ : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂) (hC₀ : 0 ≤ C₀)
    {U : Opens E} (hU : U ≤ normalHalfSpace a)
    (v : W1p Vol (normalHalfSpace a) 2) (hv : v ∈ w1p0Submodule Vol (normalHalfSpace a) 2)
    (u : Wkp Vol U 2 2) (hu : Wkp.firstOrder 1 u = W1p.restrictL hU v)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hSupp : tsupport η ∩ (normalHalfSpace (E := ℝ) a : Set E) ⊆ U)
    (hg : ∀ x, ‖∇ η x‖ ≤ B)
    (h₂ : ∀ x, ‖fderiv ℝ (∇ (fun y => η y ^ 2)) x‖ ≤ B₂)
    {A : E → Mat} {S L : E → ℝ}
    (hA : ∀ i j, AEStronglyMeasurable (fun x => A x i j) ((Vol).restrict (U : Set E)))
    (hS : AEStronglyMeasurable S ((Vol).restrict (U : Set E)))
    (hL : MemLp L 2 ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)))
    (hEq : ∀ᵐ x ∂(Vol).restrict (U : Set E), ‖(1 : Mat) - A x‖ ≤ q ∧
      (∑ i, ∑ j, A x i j * normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 u x) i j) + S x = 0)
    (hSource : ∀ᵐ x ∂(Vol).restrict (U : Set E),
      η x ^ 2 * |S x| ≤ C₀ * ‖η x • W1p.gradient v x‖ + ‖L x‖) :
    let ν := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
    let C := C₀ + 2 * (‖(1 : Mat)‖ + q) * (4 * B + B₂)
    let c := C / (1 - q)
    ∃ w : Wkp Vol (normalHalfSpace a) 2 2,
      Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace a) 2 ∧
      ((Wkp.value 2 w : E → ℝ) =ᵐ[ν] fun x => η x ^ 2 * W1p.value v x) ∧
      (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)) 2 ν).toReal ≤
        (c * (2 * c + 2 * B + 2 + (c + 1))) * ‖W1p.value v‖ + 2 * ((eLpNorm L 2 ν).toReal / (1 - q)) := by
  intro ν C c
  let H := normalHalfSpace (E := ℝ) a
  let z := fun x => η x ^ 2
  have hz : ContDiff ℝ ∞ z := hη.pow 2
  have hzc : HasCompactSupport z := hηc.of_isClosed_subset isClosed_closure
    (closure_mono fun x hx he => hx (by simp [z, he]))
  have hzSupp : tsupport z ∩ (H : Set E) ⊆ U := by
    have hsub : tsupport z ⊆ tsupport η := closure_mono fun x hx he => hx (by simp [z, he])
    exact fun _ hx => hSupp ⟨hsub hx.1,hx.2⟩
  obtain ⟨w, hw₀, hw⟩ := exists_Wkp_two_relative_cutoff hU v hv u hu hz hzc hzSupp
  let W := fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)
  let J := fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 u x)
  let D := fun x => W x - η x ^ 2 • J x
  let Fo := fun x => -(η x ^ 2 * S x) + ∑ i, ∑ j, A x i j * D x i j
  let F := (U : Set E).indicator Fo
  let Ao := (U : Set E).indicator (fun x => (1 : Mat) - A x)
  have hUs : MeasurableSet (U : Set E) := U.isOpen.measurableSet
  have hν := ae_mono (Measure.restrict_mono_set Vol hU)
  have huV : (Wkp.value 2 u : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] W1p.value v := by
    rw [← Wkp.value_firstOrder 1 u, hu]
    exact W1p.value_restrictL_ae hU v
  have huG : (W1p.gradient (Wkp.firstOrder 1 u) : E → E) =ᵐ[(Vol).restrict (U : Set E)] W1p.gradient v := by
    rw [hu]
    exact W1p.gradient_restrictL_ae hU v
  have hwu : (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] fun x => η x ^ 2 * Wkp.value 2 u x :=
    (hw.filter_mono hν).trans (huV.symm.mono fun x hx => congrArg (η x ^ 2 * ·) hx)
  have hD : ∀ᵐ x ∂(Vol).restrict (U : Set E),
      ‖D x‖ ≤ 2 * ((4 * B) * ‖η x • W1p.gradient v x‖ + B₂ * ‖W1p.value v x‖) := by
    filter_upwards [ae_sqCutoff_weakHessian_error_bound hU u w hη hwu hg h₂, huV, huG] with x hx hvx hgx
    change ‖normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x) -
      η x ^ 2 • normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 u x)‖ ≤ _
    rw [← map_smul, ← map_sub]
    rw [hvx, hgx] at hx
    exact (norm_normalPlaneOperatorMatrixL_le _).trans (mul_le_mul_of_nonneg_left hx zero_le_two)
  have hlocal : ∀ᵐ x ∂(Vol).restrict (U : Set E), ‖(1 : Mat) - A x‖ ≤ q ∧
      traceCLM ℝ E (Wkp.iteratedGradient 1 w x) - Fo x =
        ∑ i, ∑ j, ((1 : Mat) - A x) i j * W x i j ∧
      ‖Fo x‖ ≤ C * (‖η x • W1p.gradient v x‖ + ‖W1p.value v x‖) + ‖L x‖ := by
    filter_upwards [hEq, hD, hSource] with x hx hDx hxS
    obtain ⟨he, hF⟩ := cordes_sqCutoff_source (η := η x) (A x) (J x) (W x) hx.1 hx.2
    change (W x).trace - Fo x = _ at he
    rw [normalPlaneOperatorMatrix_trace] at he
    refine ⟨hx.1, he, ?_⟩
    change |Fo x| ≤ η x ^ 2 * |S x| + (‖(1 : Mat)‖ + q) * ‖D x‖ at hF
    rw [Real.norm_eq_abs]
    refine hF.trans ((add_le_add hxS (mul_le_mul_of_nonneg_left hDx
      (add_nonneg (norm_nonneg _) hq))).trans ?_)
    have hN : 0 ≤ ‖(1 : Mat)‖ + q := add_nonneg (norm_nonneg _) hq
    have hgx := norm_nonneg (η x • W1p.gradient v x)
    have hvx := norm_nonneg (W1p.value v x)
    dsimp only [C]
    nlinarith only [mul_nonneg hC₀ hvx, mul_nonneg (mul_nonneg hN hB₂) hgx,
      mul_nonneg (mul_nonneg hN hB) hvx]
  have hOutside : ∀ᵐ x ∂ν, x ∉ (U : Set E) → Wkp.iteratedGradient 1 w x = 0 := by
    have hW₀ : ∀ᵐ x ∂ν, x ∈ (tsupport η)ᶜ → Wkp.value 2 w x = 0 := by
      filter_upwards [hw] with x hx hxK
      rw [hx]
      change η x ^ 2 * W1p.value v x = 0
      rw [image_eq_zero_of_notMem_tsupport hxK, zero_pow (by decide), zero_mul]
    have hz₀ := Wkp.iteratedGradient_ae_eq_zero_of_value_ae_eq_zero_of_isOpen 1 w
      (isClosed_tsupport η).isOpen_compl hW₀
    filter_upwards [hz₀, ae_restrict_mem (μ := Vol) H.isOpen.measurableSet] with x hx hxH hxU
    exact hx (fun hxK => hxU (hSupp ⟨hxK,hxH⟩))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hBoth : ∀ᵐ x ∂ν, (‖Ao x‖ ≤ q ∧
      traceCLM ℝ E (Wkp.iteratedGradient 1 w x) - F x =
        ∑ i, ∑ j, Ao x i j * W x i j) ∧
      ‖F x‖ ≤ C * (‖η x • W1p.gradient v x‖ + ‖W1p.value v x‖) + ‖L x‖ := by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hUs).1 hlocal), hOutside] with x hx hz
    by_cases hxU : x ∈ (U : Set E)
    · rw [show F x = Fo x from indicator_of_mem hxU _, show Ao x = (1 : Mat) - A x from indicator_of_mem hxU _]
      exact ⟨⟨(hx hxU).1, (hx hxU).2.1⟩, (hx hxU).2.2⟩
    · rw [show F x = 0 from indicator_of_notMem hxU _, show Ao x = 0 from indicator_of_notMem hxU _, hz hxU]
      simp only [norm_zero, map_zero, sub_zero, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
      exact ⟨⟨hq, trivial⟩, by positivity⟩
  have hDEntry (i j : Fin 2) : AEStronglyMeasurable (fun x => D x i j) ((Vol).restrict (U : Set E)) := by
    let P := weakHessianEntry (normalPlaneBasis j) (normalPlaneBasis i)
    have hW := P.continuous.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable
      (Wkp.iteratedGradient 1 w)).mono_measure (Measure.restrict_mono_set _ hU))
    have hJ := P.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 u))
    exact hW.sub ((hη.continuous.pow 2).aestronglyMeasurable.mul hJ)
  have hSum : AEStronglyMeasurable
      (∑ i : Fin 2, ∑ j : Fin 2, (fun x => A x i j) * fun x => D x i j)
      ((Vol).restrict (U : Set E)) :=
    Finset.aestronglyMeasurable_sum _ fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ =>
      (hA i j).mul (hDEntry i j)
  have hSum' : AEStronglyMeasurable (fun x => ∑ i, ∑ j, A x i j * D x i j)
      ((Vol).restrict (U : Set E)) := by
    have hEqSum : (∑ i : Fin 2, ∑ j : Fin 2, (fun x => A x i j) * fun x => D x i j) =
        fun x => ∑ i, ∑ j, A x i j * D x i j := by
      funext x
      simp only [Finset.sum_apply, Pi.mul_apply]
    exact hEqSum ▸ hSum
  have hFo : AEStronglyMeasurable Fo ((Vol).restrict (U : Set E)) :=
    (((hη.continuous.pow 2).aestronglyMeasurable.mul hS).neg).add hSum'
  have hFm : AEStronglyMeasurable F ν := by
    apply (aestronglyMeasurable_indicator_iff hUs).2
    change AEStronglyMeasurable Fo (((Vol).restrict (H : Set E)).restrict (U : Set E))
    rw [Measure.restrict_restrict hUs, inter_eq_left.mpr hU]
    exact hFo
  exact ⟨w, hw₀, hw, flatFace_weighted_Cordes_cutoff hq hq₁ hC hB v hv w hw₀ hη hηc hg hw
    hFm hL (hBoth.mono fun _ hx => hx.1) (hBoth.mono fun _ hx => hx.2)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_normalizedFlatFace_Cordes_cutoff
