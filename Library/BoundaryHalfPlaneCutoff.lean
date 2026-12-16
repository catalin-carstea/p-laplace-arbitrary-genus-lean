import BoundaryHalfPlaneLimit
import Mathlib.Analysis.Calculus.BumpFunction.Normed

open MeasureTheory Set Filter Complex
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- The inverse Fourier integral defining the half-plane extension is jointly
measurable in height and tangent coordinate. The order here is normal first. -/
theorem measurable_halfPlaneExtension {a b c : ℝ} {g : ℝ → ℂ} (hg : Measurable g) :
    Measurable (fun q : ℝ × ℝ => halfPlaneExtension a b c g q.2 q.1) := by
  have hDecay : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
  have h0 : Measurable (fun q : (ℝ × ℝ) × ℝ => halfPlaneDecay a b c q.2) :=
    hDecay.comp measurable_snd
  have h1 : Measurable (fun q : (ℝ × ℝ) × ℝ => g q.2) :=
    hg.comp measurable_snd
  unfold halfPlaneExtension angularFourierIntegral halfPlaneMode
  have h : Measurable (fun q : (ℝ × ℝ) × ℝ =>
    Complex.exp (Complex.I * (q.2 : ℂ) * (q.1.2 : ℂ)) *
      (Complex.exp (-halfPlaneDecay a b c q.2 * (q.1.1 : ℂ)) * g q.2)) := by
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable.const_mul _

theorem halfPlaneExtension_slice_sq {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    {T : ℝ} (hT : 0 ≤ T) :
    let V := fun S => halfPlaneExtension a b c g S T
    MemLp V 2 volume ∧
      (∫ S, ‖V S‖ ^ (2 : ℕ)) =
        ∫ ξ, ‖halfPlaneMode a b c ξ (g ξ) T‖ ^ (2 : ℕ) := by
  intro V
  let f := fun ξ => halfPlaneMode a b c ξ (g ξ) T
  have hm (ξ : ℝ) :
      Real.exp ((-2 * (halfPlaneDecay a b c ξ).re) * T) ≤ 1 := by
    rw [Real.exp_le_one_iff, halfPlaneDecay_re]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by unfold halfPlaneDetFactor; positivity)) hT
  have hfₘ : Measurable f := by
    have hl : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
    unfold f halfPlaneMode
    exact (Complex.continuous_exp.measurable.comp (hl.neg.mul_const _)).mul hg
  have hgq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg₂
  have hf₂ : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hfₘ.aestronglyMeasurable).2 <|
    hgq.mono' (hfₘ.norm.pow_const _).aestronglyMeasurable <| Eventually.of_forall fun ξ => by
      dsimp only [f]
      rw [Real.norm_of_nonneg (sq_nonneg _), halfPlaneMode_norm_sq]
      exact mul_le_of_le_one_right (sq_nonneg _) (hm ξ)
  let u := angularFourierInverse f hfₘ (hL := hf₂)
  have hu : u =ᵐ[volume] V :=
    ae_angularFourierInverse_eq_integral f hfₘ (integrable_halfPlaneMode hc hg₁ hT) hf₂
  have hnorm : ‖u‖ ^ (2 : ℕ) = ∫ S : ℝ, ‖u S‖ ^ (2 : ℕ) := by
    simp only [← Real.rpow_natCast]
    simpa only [ENNReal.toReal_ofNat, Nat.cast_ofNat] using
      (norm_Lp_rpow_eq_integral u (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤))
  refine ⟨(Lp.memLp u).ae_eq hu, ?_⟩
  rw [← integral_congr_ae (hu.mono fun S hS => congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) hS),
    ← hnorm]
  exact norm_angularFourierInverse_sq f hfₘ hf₂

/-- Every positive-height slice has at most the boundary L² norm. -/
theorem halfPlaneExtension_slice_sq_le {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ S, ‖halfPlaneExtension a b c g S T‖ ^ (2 : ℕ)) ≤ ∫ ξ, ‖g ξ‖ ^ (2 : ℕ) := by
  rw [(halfPlaneExtension_slice_sq (a := a) (b := b) hc hg hg₁ hg₂ hT).2]
  have hg' := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg₂
  have hm (ξ : ℝ) :
      Real.exp ((-2 * (halfPlaneDecay a b c ξ).re) * T) ≤ 1 := by
    rw [Real.exp_le_one_iff, halfPlaneDecay_re]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by unfold halfPlaneDetFactor; positivity)) hT
  apply integral_mono_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) hg'
  exact Eventually.of_forall fun ξ => by
    dsimp only
    rw [halfPlaneMode_norm_sq]
    exact mul_le_of_le_one_right (sq_nonneg _) (hm ξ)

/-- The squared L² mass in a slab of height `R` is at most `R` times
the boundary spectral mass. No global L² bound on the extension is required. -/
theorem halfPlaneExtension_slab_sq_le {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    {R : ℝ} (hR : 0 ≤ R) :
    let V := fun q : ℝ × ℝ => ‖halfPlaneExtension a b c g q.2 q.1‖ ^ (2 : ℕ)
    let μ := (volume.restrict (Ioo 0 R)).prod (volume : Measure ℝ)
    Integrable V μ ∧
      (∫ q, V q ∂μ) ≤ R * ∫ ξ, ‖g ξ‖ ^ (2 : ℕ) := by
  intro V μ
  let C := ∫ ξ, ‖g ξ‖ ^ (2 : ℕ)
  let ν : Measure ℝ := volume.restrict (Ioo 0 R)
  have hν : IsFiniteMeasure ν := ⟨by simp only [ν, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.ofReal_lt_top]⟩
  have hV : Measurable V := measurable_halfPlaneExtension (a := a) (b := b) (c := c) hg |>.norm.pow_const _
  have hreq : ∀ᵐ T ∂ν, T ∈ Ioo (0 : ℝ) R := ae_restrict_mem measurableSet_Ioo
  have h_pos (q : ℝ × ℝ) : 0 ≤ V q := sq_nonneg _
  have hslice : ∀ᵐ T ∂ν, Integrable (fun S : ℝ => V (T, S)) volume := by
    filter_upwards [hreq] with T hT
    have h := (halfPlaneExtension_slice_sq (a := a) (b := b) hc hg hg₁ hg₂ hT.1.le).1
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have hle : ∀ᵐ T ∂ν, (∫ S : ℝ, V (T, S)) ≤ C := by
    filter_upwards [hreq] with T hT
    exact halfPlaneExtension_slice_sq_le hc hg hg₁ hg₂ hT.1.le
  have hInt : Integrable (fun T => ∫ S : ℝ, V (T, S)) ν := by
    refine (integrable_const C).mono' hV.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hle] with T hT
    rwa [Real.norm_of_nonneg (integral_nonneg fun S : ℝ => h_pos (T, S))]
  have hVInt : Integrable V μ :=
    (integrable_prod_iff hV.aestronglyMeasurable).2 ⟨hslice, by
      simpa only [Real.norm_of_nonneg (h_pos _)] using hInt⟩
  refine ⟨hVInt, ?_⟩
  change (∫ q, V q ∂ν.prod volume) ≤ R * C
  rw [integral_prod _ hVInt]
  calc
    _ ≤ ∫ _ : ℝ, C ∂ν := integral_mono_ae hInt (integrable_const _) hle
    _ = _ := by simp [ν, hR]

/-- A bounded coefficient supported below height `L` multiplies the
extension with squared L² cost at most coefficient bound squared times
`L` times the boundary spectral mass. -/
theorem halfPlaneExtension_multiplier_error {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    {L K : ℝ} (hL : 0 ≤ L) {k : ℝ × ℝ → ℝ}
    (hk : Measurable k) (hbound : ∀ q, ‖k q‖ ≤ K) (hsupp : ∀ q, L ≤ q.1 → k q = 0) :
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)
    let E := fun q : ℝ × ℝ => ‖(k q : ℂ) * halfPlaneExtension a b c g q.2 q.1‖ ^ (2 : ℕ)
    Integrable E μ ∧
      (∫ q, E q ∂μ) ≤ K ^ 2 * (L * ∫ ξ, ‖g ξ‖ ^ (2 : ℕ)) := by
  intro μ E
  let B := Iio L ×ˢ (univ : Set ℝ)
  have hB : MeasurableSet B := measurableSet_Iio.prod MeasurableSet.univ
  let V := fun q : ℝ × ℝ => ‖halfPlaneExtension a b c g q.2 q.1‖ ^ (2 : ℕ)
  have hE : Measurable E :=
    ((Complex.continuous_ofReal.measurable.comp hk).mul
      (measurable_halfPlaneExtension hg)).norm.pow_const _
  have hRes : μ.restrict B = (volume.restrict (Ioo 0 L)).prod (volume : Measure ℝ) := by
    change ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)).restrict B = _
    rw [← Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict measurableSet_Iio]
    congr 2
    exact Set.inter_comm _ _
  have hsl := halfPlaneExtension_slab_sq_le hc hg hg₁ hg₂ hL (a := a) (b := b)
  have hDom : Integrable (B.indicator (fun q => K ^ 2 * V q)) μ :=
    (integrable_indicator_iff hB).2 (by
      change Integrable _ (μ.restrict B)
      rw [hRes]
      exact hsl.1.const_mul _)
  have hineq (q : ℝ × ℝ) : E q ≤ B.indicator (fun q => K ^ 2 * V q) q := by
    by_cases hq : q ∈ B
    · rw [Set.indicator_of_mem hq]
      dsimp only [E, V]
      rw [norm_mul, mul_pow, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound q) 2)
        (sq_nonneg _)
    · have hz : L ≤ q.1 := le_of_not_gt (fun h => hq ⟨h, trivial⟩)
      rw [Set.indicator_of_notMem hq]
      simp [E, hsupp q hz]
  have hEint : Integrable E μ :=
    hDom.mono' hE.aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [Real.norm_of_nonneg (show 0 ≤ E q from sq_nonneg _)]; exact hineq q)
  refine ⟨hEint, ?_⟩
  calc
    _ ≤ _ := integral_mono hEint hDom hineq
    _ = K ^ 2 * ∫ q, V q ∂μ.restrict B := by rw [integral_indicator hB, integral_const_mul]
    _ ≤ _ := by rw [hRes]; exact mul_le_mul_of_nonneg_left hsl.2 (sq_nonneg _)

end PLaplaceGenus

#print axioms PLaplaceGenus.measurable_halfPlaneExtension
#print axioms PLaplaceGenus.halfPlaneExtension_slice_sq
#print axioms PLaplaceGenus.halfPlaneExtension_slab_sq_le

#print axioms PLaplaceGenus.halfPlaneExtension_multiplier_error
