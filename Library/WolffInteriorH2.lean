import WolffLocalizedEnergyNorm
import WolffHessianComponents

noncomputable section

open ContinuousLinearMap MeasureTheory Set TopologicalSpace Filter TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

set_option maxHeartbeats 800000 in
/-- On the region where a compact cutoff is one, quantify the interior
second-derivative estimate of the weak elliptic equation. -/
theorem exists_W2p_of_weakEnergy_cutoff
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E} (hV : V ≤ Ω)
    {a : E → Matrix ι ι ℝ} {lam Lam : ℝ} (hell : UniformlyEllipticOn univ a lam Lam)
    {M N D : ℝ} {K : ℝ≥0} (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set E)) (hψV : ∀ x ∈ V, ψ =ᶠ[𝓝 x] (fun _ => 1))
    (hψN : ∀ x, ‖ψ x‖ ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hdivD : ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D)
    (f : Lp ℝ 2 (μ.restrict Ω)) (u : W1p μ Ω 2)
    (hu : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 u v.val =
      ∫ x in Ω, f x * W1p.value v.val x ∂μ) :
    ∃ U : Wkp μ V 2 2, Wkp.lowerOrder 1 U = W1p.restrictL hV u ∧
      ‖Wkp.iteratedGradient 1 U‖ ≤ (Fintype.card ι : ℝ) ^ 2 *
        ((N * ‖f‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖
          + (K : ℝ) * (N * (‖W1p.gradient u‖ + ‖W1p.value u‖))) / lam) := by
  have hM0 : 0 ≤ M := (norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)
  have hlam := hell.pos
  obtain ⟨w, g, hw, hforce, hvalue, hgrad⟩ :=
    exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul hM hK hu hψ hψc hψΩ
  have hμ : μ.restrict ((⊤ : Opens E) : Set E) = μ := by simp
  have hg : ‖g‖ ≤ N * ‖f‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖ := by
    have hi := eLpNorm_localizedForcing_le hM0 hN hD hM hK hψ hψN hgradN hdivD f u
    have hGL : ‖g‖ₑ = eLpNorm ((Ω : Set E).indicator (localizedForcing a ψ f u)) 2 μ := by
      calc
        _ = eLpNorm ((Ω : Set E).indicator (localizedForcing a ψ f u)) 2 (μ.restrict (↑(⊤ : Opens E))) :=
          (Lp.eNorm_def g).trans (eLpNorm_congr_ae (hforce.filter_mono (ae_mono hμ.le)))
        _ = _ := by rw [hμ]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
      ← hGL, toReal_eNorm] at hi
    exact hi
  have hGradBound : ‖W1p.gradient w.val‖ ≤ N * (‖W1p.gradient u‖ + ‖W1p.value u‖) := by
    let p (x : E) := ψ x • W1p.gradient u x
    let q (x : E) := W1p.value u x • ∇ ψ x
    have hp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (μ := μ.restrict Ω) (f := p) (g := W1p.gradient u)
      (hψ.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x => by
        dsimp only [p]
        rw [norm_smul]
        gcongr
        exact hψN x) 2
    have hq := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (μ := μ.restrict Ω) (f := q) (g := W1p.value u)
      ((Lp.aestronglyMeasurable (W1p.value u)).smul (ContDiff.continuous_gradient hψ (by simp)).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        dsimp only [q]
        rw [norm_smul, mul_comm]
        gcongr
        exact hgradN x) 2
    have h := (eLpNorm_add_le (μ := μ.restrict Ω) (f := p) (g := q)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add hp hq)
    have hv : (W1p.gradient w.val : E → E) =ᵐ[μ] (Ω : Set E).indicator (p + q) := hgrad
    have hW : ‖W1p.gradient w.val‖ₑ = eLpNorm ((Ω : Set E).indicator (p + q)) 2 μ := by
      calc
        _ = eLpNorm ((Ω : Set E).indicator (p + q)) 2 (μ.restrict (↑(⊤ : Opens E))) :=
          (Lp.eNorm_def _).trans (eLpNorm_congr_ae (hv.filter_mono (ae_mono hμ.le)))
        _ = _ := by rw [hμ]
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
      ← hW, ← Lp.eNorm_def, ← Lp.eNorm_def] at h
    have hpg : ENNReal.ofReal N * ‖W1p.gradient u‖ₑ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top
    have hqv : ENNReal.ofReal N * ‖W1p.value u‖ₑ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hpg, hqv⟩) h
    rwa [ENNReal.toReal_add hpg hqv, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hN, toReal_eNorm, toReal_eNorm, toReal_eNorm, ← mul_add] at hr
  let uV := W1p.restrictL hV u
  have hGradV : W1p.gradient w.val =ᵐ[μ.restrict V] W1p.gradient uV := by
    filter_upwards [hgrad.filter_mono (ae_mono Measure.restrict_le_self),
      W1p.gradient_restrictL_ae hV u, ae_restrict_mem V.isOpen.measurableSet] with x hx hxu hxV
    have hloc := hψV x hxV
    have hψx : ψ x = 1 := hloc.eq_of_nhds
    have hgradx : ∇ ψ x = 0 := hloc.gradient_eq.trans (gradient_fun_const x 1)
    rw [hx, hxu, indicator_of_mem (hV hxV), hψx, hgradx, one_smul, smul_zero, add_zero]
  let C := (N * ‖f‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖
    + (K : ℝ) * (N * (‖W1p.gradient u‖ + ‖W1p.value u‖))) / lam
  have hParts (i j : ι) : ∃ G : Lp ℝ 2 (μ.restrict V), ‖G‖ ≤ C ∧
      HasWeakLineDerivOn μ V (fun x => ⟪W1p.gradient uV x, e j⟫_ℝ) G (e i) := by
    obtain ⟨G, hG, hDG⟩ := hell.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith hK hw (e j) (e i)
    let R : Lp ℝ 2 (μ.restrict ((⊤ : Opens E) : Set E)) →L[ℝ] Lp ℝ 2 (μ.restrict V) :=
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        rw [one_smul, Opens.coe_top, Measure.restrict_univ]
        exact Measure.restrict_le_self)
    have hnorm : ‖R‖ ≤ 1 := by
      simpa only [R, ENNReal.toReal_one, Real.one_rpow] using
        Lp.norm_LpToLpOfMeasureLeSMul_le («E» := ℝ) (p := (2 : ℝ≥0∞)) (c := 1)
          (μ := μ.restrict V) (ν := μ.restrict ((⊤ : Opens E) : Set E)) (by simp)
          (by rw [one_smul, Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self)
    have hRep : R G =ᵐ[μ.restrict V] G := Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _
    refine ⟨R G, ?_, ((hDG.mono le_top).congr_ae
      (hGradV.mono fun x hx => congrArg (fun y => ⟪y, e j⟫_ℝ) hx)).congr_ae_deriv hRep.symm⟩
    have hRG : ‖R G‖ ≤ ‖G‖ := by simpa only [one_mul] using R.le_of_opNorm_le hnorm G
    refine hRG.trans (hG.trans ?_)
    rw [(e).norm_eq_one, (e).norm_eq_one, one_mul, one_mul]
    exact div_le_div_of_nonneg_right (add_le_add hg
      (mul_le_mul_of_nonneg_left hGradBound (NNReal.coe_nonneg K))) hlam.le
  choose G hG hDG using hParts
  obtain ⟨U, hU, hH⟩ := exists_W2p_of_component_derivatives e uV G hDG
  refine ⟨U, hU, hH.trans ?_⟩
  calc
    _ ≤ ∑ _ : ι, ∑ _ : ι, C := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hG i j
    _ = _ := by simp [C, pow_two, mul_assoc]

/-- The interior H² estimate in the full Sobolev graph norm, in the
form needed for iteration on differentiated equations. -/
theorem exists_W2p_norm_of_weakEnergy_cutoff_uniform
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E} (hV : V ≤ Ω)
    {lam Lam : ℝ} (hlam : 0 < lam)
    {M N D : ℝ} {K : ℝ≥0} (hM0 : 0 ≤ M) (hN : 0 ≤ N) (hD : 0 ≤ D)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set E)) (hψV : ∀ x ∈ V, ψ =ᶠ[𝓝 x] (fun _ => 1))
    (hψN : ∀ x, ‖ψ x‖ ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N)
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : E → Matrix ι ι ℝ}
      (_hell : UniformlyEllipticOn univ a lam Lam)
      (_hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
      (_hK : LipschitzWith K fun x => matrixBilinearForm (a x))
      (_hdivD : ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D)
      (u : Wkp μ Ω 2 1) (F : Wkp μ Ω 2 0),
      (∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 0 u) v.val =
        ∫ x in Ω, Wkp.value 0 F x * W1p.value v.val x ∂μ) →
      ∃ U : Wkp μ V 2 2, Wkp.lowerOrder 1 U = Wkp.restrictL hV 1 u ∧
        ‖U‖ ≤ C * (‖u‖ + ‖F‖) := by
  let B := N + 2 * M * N + D + 2 * (K : ℝ) * N
  let A := (Fintype.card ι : ℝ) ^ 2 / lam
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨1 + A * B, by positivity, ?_⟩
  intro a hell hM hK hdivD u F hu
  obtain ⟨U, hU, hUN⟩ :=
    exists_W2p_of_weakEnergy_cutoff hV hell hN hD hM hK hψ hψc hψΩ hψV hψN hgradN hdivD
      (Wkp.value 0 F) (Wkp.firstOrder 0 u) hu
  have hLow : Wkp.lowerOrder 1 U = Wkp.restrictL hV 1 u := by
    rw [hU, Wkp.firstOrder_zero, Wkp.restrictL_one]
    rfl
  refine ⟨U, hLow, (Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 U).trans ?_⟩
  have hVal : ‖W1p.value u‖ ≤ ‖u‖ := W1p.norm_value_le u
  have hG : ‖W1p.gradient u‖ ≤ ‖u‖ := W1p.norm_gradient_le u
  rw [Wkp.firstOrder_zero, Wkp.value_zero] at hUN
  have hRaw : N * ‖F‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖
        + (K : ℝ) * (N * (‖W1p.gradient u‖ + ‖W1p.value u‖)) ≤ B * (‖u‖ + ‖F‖) := by
    calc
      _ ≤ N * ‖F‖ + 2 * (M * N) * ‖u‖ + D * ‖u‖ + (K : ℝ) * (N * (‖u‖ + ‖u‖)) := by
        gcongr
      _ ≤ _ := by
        dsimp only [B]
        nlinarith [mul_nonneg (mul_nonneg hM0 hN) (norm_nonneg F), mul_nonneg hD (norm_nonneg F),
          mul_nonneg (mul_nonneg (NNReal.coe_nonneg K) hN) (norm_nonneg F),
          mul_nonneg hN (norm_nonneg u)]
  rw [hLow]
  calc
    _ ≤ ‖u‖ + ‖Wkp.iteratedGradient 1 U‖ := add_le_add (Wkp.norm_restrictL_le hV 1 u) le_rfl
    _ ≤ ‖u‖ + A * (B * (‖u‖ + ‖F‖)) := by
      gcongr
      apply hUN.trans
      rw [show (Fintype.card ι : ℝ) ^ 2 * (_ / lam) =
        A * (N * ‖F‖ + 2 * (M * N) * ‖W1p.gradient u‖ + D * ‖W1p.value u‖ +
          (K : ℝ) * (N * (‖W1p.gradient u‖ + ‖W1p.value u‖))) by dsimp [A]; ring]
      exact mul_le_mul_of_nonneg_left hRaw hA
    _ ≤ (1 + A * B) * (‖u‖ + ‖F‖) := by linarith [norm_nonneg F]

#print axioms exists_W2p_of_weakEnergy_cutoff
theorem exists_W2p_norm_of_weakEnergy_cutoff
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E} (hV : V ≤ Ω)
    {a : E → Matrix ι ι ℝ} {lam Lam : ℝ} (hell : UniformlyEllipticOn univ a lam Lam)
    {M N D : ℝ} {K : ℝ≥0} (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hM : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x => matrixBilinearForm (a x))
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ (Ω : Set E)) (hψV : ∀ x ∈ V, ψ =ᶠ[𝓝 x] (fun _ => 1))
    (hψN : ∀ x, ‖ψ x‖ ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hdivD : ∀ x, ‖divMatrixGradient a ψ x‖ ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Wkp μ Ω 2 1) (F : Wkp μ Ω 2 0),
      (∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 (Wkp.firstOrder 0 u) v.val =
        ∫ x in Ω, Wkp.value 0 F x * W1p.value v.val x ∂μ) →
      ∃ U : Wkp μ V 2 2, Wkp.lowerOrder 1 U = Wkp.restrictL hV 1 u ∧
        ‖U‖ ≤ C * (‖u‖ + ‖F‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg (matrixBilinearForm (a 0))).trans (hM 0)
  obtain ⟨C, hC, hEst⟩ := exists_W2p_norm_of_weakEnergy_cutoff_uniform (μ := μ) hV
    (Lam := Lam) hell.pos (K := K) hM0 hN hD hψ hψc hψΩ hψV hψN hgradN
  exact ⟨C, hC, hEst hell hM hK hdivD⟩

#print axioms exists_W2p_norm_of_weakEnergy_cutoff_uniform
#print axioms exists_W2p_norm_of_weakEnergy_cutoff

end PLaplaceGenus.Wolff
