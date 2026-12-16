import NormalizedFlatFaceCutoffAssembly
import RegularizedNormalizedCoefficientMeasurability
import RegularizedFactoredFluxStrongEquationTwoBasis
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set MeasureTheory Matrix TopologicalSpace TauCeti InnerProductSpace ContinuousLinearMap
open scoped ENNReal ContDiff Gradient InnerProductSpace Matrix.Norms.Frobenius Distributions

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev b := normalPlaneBasis
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 8600000 in
/-- A local H² solution of the actual regularized equation has a
quantitatively controlled squared cutoff at the flat face, uniformly in
both positive regularization and viscosity. -/
theorem exists_actual_regularized_flatFace_Cordes_cutoff
    {a s m M Λ B B₂ : ℝ} (hs₀ : -(1 / 2 : ℝ) < s) (hs₁ : s ≤ 0)
    (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂)
    {A : E → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    (hUpper : ∀ x, ‖A x‖ ≤ M) (hLower : ∀ x v, m * ‖v‖ ≤ ‖A x v‖)
    (hDer : ∀ x, ‖fderiv ℝ A x‖ ≤ Λ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ {U : Opens E} (hU : U ≤ normalHalfSpace a)
      (v : W1p Vol (normalHalfSpace a) 2) (_hv : v ∈ w1p0Submodule Vol (normalHalfSpace a) 2)
      (u lift : Wkp Vol U 2 2) (_hu : Wkp.firstOrder 1 u = W1p.restrictL hU v)
      {η : E → ℝ} (_hη : ContDiff ℝ ∞ η) (_hηc : HasCompactSupport η)
      (_hSupp : tsupport η ∩ (normalHalfSpace (E := ℝ) a : Set E) ⊆ U)
      (_hη₁ : ∀ x, |η x| ≤ 1) (_hg : ∀ x, ‖∇ η x‖ ≤ B)
      (_hη₂ : ∀ x, ‖fderiv ℝ (∇ (fun y => η y ^ 2)) x‖ ≤ B₂)
      {ε δ : ℝ} (_hε : 0 < ε) (_hδ : 0 ≤ δ)
      (_hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux s ε δ (A x) (W1p.gradient (Wkp.firstOrder 1 (u + lift)) x)) = 0),
      let ν := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
      let K := ((1 + 2 * s) * m ^ 2)⁻¹ * ((Module.finrank ℝ E : ℝ) * ((2 + 2 * |s|) * M * Λ))
      let C := K + 2 * (‖(1 : Mat)‖ + q) * (4 * B + B₂)
      let c := C / (1 - q)
      let ℓ := (U : Set E).indicator fun x =>
        K * ‖W1p.gradient (Wkp.firstOrder 1 lift) x‖ +
          (‖(1 : Mat)‖ + q) * ‖normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 lift x)‖
      ∃ w : Wkp Vol (normalHalfSpace a) 2 2,
        Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace a) 2 ∧
        ((Wkp.value 2 w : E → ℝ) =ᵐ[ν] fun x => η x ^ 2 * W1p.value v x) ∧
        (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 w x)) 2 ν).toReal ≤
          (c * (2 * c + 2 * B + 2 + (c + 1))) * ‖W1p.value v‖ +
            2 * ((eLpNorm ℓ 2 ν).toReal / (1 - q)) := by
  obtain ⟨q, hq, hq₁, hContra⟩ := exists_normalizedRegularizedPrincipal_uniform hs₀ hs₁ hM hm hUpper hLower
  refine ⟨q, hq, hq₁, fun {U} hU v hv u lift hu {η} hη hηc hSupp hη₁ hg hη₂ {ε δ} hε hδ hweak => ?_⟩
  intro ν K C c ℓ
  let G := fun x => W1p.gradient (Wkp.firstOrder 1 (u + lift)) x
  let liftGrad := fun x => W1p.gradient (Wkp.firstOrder 1 lift) x
  let D := fun x => Wkp.iteratedGradient 1 u x
  let DL := fun x => Wkp.iteratedGradient 1 lift x
  let R := regularizedRadialFlux (E := E) s ε
  let T := fun x => (A x).adjoint
  let R' := fun x => fderiv ℝ R (A x (G x))
  let Q := fun x => T x ∘L R' x ∘L (ContinuousLinearMap.apply ℝ E (G x)).comp (fderiv ℝ A x) +
        (ContinuousLinearMap.apply ℝ E (R (A x (G x)))).comp (fderiv ℝ T x)
  let omega := fun x => (ε + ‖A x (G x)‖ ^ 2) ^ s
  let P := fun x => regularizedFactoredPrincipal s ε (A x) (G x)
  let γ := fun x => planarCordesScale (normalPlaneOperatorMatrixL (P x))
  let ρ := fun x => γ x / (1 + (δ / omega x) * γ x) / omega x
  let J := fun x => normalizedRegularizedPrincipal s ε δ (A x) (G x)
  let Bm := fun x => normalPlaneOperatorMatrixL (J x)
  let S := fun x => ρ x * traceCLM ℝ E (Q x) + traceCLM ℝ E (J x ∘L DL x)
  let ℓ₀ := fun x => K * ‖liftGrad x‖ + (‖(1 : Mat)‖ + q) * ‖normalPlaneOperatorMatrixL (DL x)‖
  let μ := (Vol).restrict (U : Set E)
  have hK : 0 ≤ K := by
    have hP : 0 ≤ 1 + 2 * s := by linarith
    dsimp [K]; positivity
  have hℓ₀ : MemLp ℓ₀ 2 μ := by
    have hG := (Lp.memLp (W1p.gradient (Wkp.firstOrder 1 lift))).norm
    have hd := (normalPlaneOperatorMatrixL.comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 lift))).norm
    exact (hG.const_mul K).add (hd.const_mul _)
  have hℓ : MemLp ℓ 2 ν :=
    ((memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hℓ₀).restrict _
  obtain ⟨hJ, hρ⟩ := normalizedRegularizedPrincipal_measurable
    hA.continuous.aestronglyMeasurable (Lp.aestronglyMeasurable (W1p.gradient (Wkp.firstOrder 1 (u + lift))))
    (s := s) (δ := δ) hε
  have hBm (i j : Fin 2) : AEStronglyMeasurable (fun x => Bm x i j) μ :=
    (weakHessianEntry (b j) (b i)).continuous.comp_aestronglyMeasurable hJ
  have hQ := regularizedFactoredGeometry_measurable
    (Lp.aestronglyMeasurable (W1p.gradient (Wkp.firstOrder 1 (u + lift)))) hA (s := s) hε
  have hS : AEStronglyMeasurable S μ :=
    (hρ.mul ((traceCLM ℝ E).continuous.comp_aestronglyMeasurable hQ)).add
      ((traceCLM ℝ E).continuous.comp_aestronglyMeasurable
        ((ContinuousLinearMap.compL ℝ E E E).aestronglyMeasurable_comp₂ hJ
          (Lp.aestronglyMeasurable (Wkp.iteratedGradient 1 lift))))
  have hEq := ae_regularizedFactoredFlux_strong_equation_twoBasis b (u + lift) hA hε hs₁ hweak
  have hHess : (Wkp.iteratedGradient 1 (u + lift) : E → E →L[ℝ] E) =ᵐ[μ] fun x => D x + DL x := by
    have h : Wkp.iteratedGradient 1 (u + lift) = Wkp.iteratedGradient 1 u + Wkp.iteratedGradient 1 lift :=
      map_add (Wkp.iteratedGradientL 1) u lift
    rw [h]
    exact Lp.coeFn_add _ _
  have hUG : (W1p.gradient (Wkp.firstOrder 1 u) : E → E) =ᵐ[μ] W1p.gradient v := by
    rw [hu]
    exact W1p.gradient_restrictL_ae hU v
  have hGrad : G =ᵐ[μ] fun x => W1p.gradient v x + liftGrad x := by
    have h : W1p.gradient (Wkp.firstOrder 1 (u + lift)) =
        W1p.gradient (Wkp.firstOrder 1 u) + W1p.gradient (Wkp.firstOrder 1 lift) := by
      change W1p.gradientL (Wkp.firstOrderL 1 (u + lift)) = _
      rw [map_add, map_add]
      rfl
    change (W1p.gradient (Wkp.firstOrder 1 (u + lift)) : E → E) =ᵐ[μ] _
    rw [h]
    filter_upwards [Lp.coeFn_add (W1p.gradient (Wkp.firstOrder 1 u)) (W1p.gradient (Wkp.firstOrder 1 lift)), hUG]
      with x hx hu'
    rw [hx]
    change W1p.gradient (Wkp.firstOrder 1 u) x + liftGrad x = W1p.gradient v x + liftGrad x
    rw [hu']
  have hBoth : ∀ᵐ x ∂μ, (‖(1 : Mat) - Bm x‖ ≤ q ∧
      (∑ i, ∑ j, Bm x i j * normalPlaneOperatorMatrixL (D x) i j) + S x = 0) ∧
      η x ^ 2 * |S x| ≤ K * ‖η x • W1p.gradient v x‖ + ‖ℓ x‖ := by
    filter_upwards [hEq, hHess, hGrad, ae_restrict_mem (μ := Vol) U.isOpen.measurableSet] with x hx hDx hGx hxU
    let L := (Module.finrank ℝ E : ℝ) * ((2 + 2 * |s|) * M * Λ) * ‖G x‖
    have hw : 0 ≤ omega x := by dsimp [omega]; positivity
    have hQbound : |traceCLM ℝ E (Q x)| ≤ omega x * L := by
      have h := norm_trace_regularizedFactoredFlux_geometry_le hε
        (s := s) (a := G x) (A := A) ((hA.differentiable (by simp)) x)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hw)
      have hMΛ : ‖A x‖ * ‖fderiv ℝ A x‖ ≤ M * Λ :=
        mul_le_mul (hUpper x) (hDer x) (norm_nonneg (fderiv ℝ A x)) hM
      have hC : 0 ≤ (Module.finrank ℝ E : ℝ) := by positivity
      have hS : 0 ≤ 2 + 2 * |s| := by positivity
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMΛ hS) (norm_nonneg (G x))) hC
      convert h using 1 <;> (try dsimp only [L]) <;> ring
    have hd := hContra x (G x) ε hε δ hδ
    have hStrong : traceCLM ℝ E (((T x ∘L R' x ∘L A x) + δ • ContinuousLinearMap.id ℝ E) ∘L (D x + DL x)) +
        traceCLM ℝ E (Q x) = 0 := by
      rw [← hDx]
      exact hx
    obtain ⟨hIdentity, hSource⟩ := normalized_regularized_remainder_equation hε hδ hs₀ hs₁ hm
      (A x) (hLower x) (G x) (D x) (DL x) (Q x) hStrong hQbound hd
    have hSource' : |S x| ≤ K * ‖G x‖ +
        (‖(1 : Mat)‖ + q) * ‖normalPlaneOperatorMatrixL (DL x)‖ := by
      convert hSource using 1
      dsimp only [K, L]
      ring
    have hηSq : η x ^ 2 ≤ 1 := by
      rw [← sq_abs (η x)]
      simpa only [one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hη₁ x)
    have hG' : η x ^ 2 * ‖G x‖ ≤ ‖η x • W1p.gradient v x‖ + ‖liftGrad x‖ := by
      rw [hGx]
      have hk : η x ^ 2 ≤ |η x| := by
        rw [← sq_abs (η x), pow_two]
        exact (mul_le_mul_of_nonneg_left (hη₁ x) (abs_nonneg _)).trans_eq (mul_one _)
      calc
        _ ≤ η x ^ 2 * (‖W1p.gradient v x‖ + ‖liftGrad x‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
        _ ≤ _ := by
          rw [mul_add, norm_smul, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
            ((mul_le_mul_of_nonneg_right hηSq (norm_nonneg _)).trans_eq (one_mul _))
    refine ⟨⟨hd, hIdentity⟩, ?_⟩
    have hℓx : ℓ x = ℓ₀ x := indicator_of_mem hxU _
    have hℓpos : 0 ≤ ℓ₀ x := by
      dsimp only [ℓ₀]
      positivity
    rw [hℓx, Real.norm_eq_abs, abs_of_nonneg hℓpos]
    have hMul := mul_le_mul_of_nonneg_left hSource' (sq_nonneg (η x))
    have hGL := mul_le_mul_of_nonneg_left hG' hK
    have hDL := mul_le_mul_of_nonneg_right hηSq
      (show 0 ≤ (‖(1 : Mat)‖ + q) * ‖normalPlaneOperatorMatrixL (DL x)‖ by positivity)
    dsimp only [ℓ₀]
    nlinarith only [hMul, hGL, hDL]
  exact exists_normalizedFlatFace_Cordes_cutoff hq hq₁ hB hB₂ hK hU v hv u hu
    hη hηc hSupp hg hη₂ hBm hS hℓ (hBoth.mono fun _ hx => hx.1) (hBoth.mono fun _ hx => hx.2)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_actual_regularized_flatFace_Cordes_cutoff
