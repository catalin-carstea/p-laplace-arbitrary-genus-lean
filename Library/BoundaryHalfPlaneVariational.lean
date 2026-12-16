import BoundaryHalfPlaneCurrentGreen

open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

theorem schwartz_moment_tangent (g : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) := by
  refine (g.integrable_pow_mul (volume : Measure ℝ) 1).mono'
    (((Complex.continuous_ofReal.measurable.const_mul _).mul
      g.continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  simp [Complex.norm_real]

theorem schwartz_moment_inward {a b c : ℝ} (hc : 0 < c) (g : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ) := by
  let K := (halfPlaneDetFactor a b c + |b|) / c
  have hl : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
  refine ((g.integrable_pow_mul (volume : Measure ℝ) 1).const_mul K).mono'
    ((hl.neg.mul g.continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  simpa only [norm_mul, norm_neg, Real.norm_eq_abs, pow_one, K, mul_assoc] using
    mul_le_mul_of_nonneg_right (norm_halfPlaneDecay_le (a := a) (b := b) hc ξ) (norm_nonneg (g ξ))

theorem schwartz_moment_mixed {a b c : ℝ} (hc : 0 < c) (g : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ)) := by
  let K := (halfPlaneDetFactor a b c + |b|) / c
  have hl : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
  refine ((g.integrable_pow_mul (volume : Measure ℝ) 2).const_mul K).mono'
    ((hl.neg.mul ((Complex.continuous_ofReal.measurable.const_mul _).mul
      g.continuous.measurable)).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
  simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
  calc
    _ ≤ K * |ξ| * (|ξ| * ‖g ξ‖) :=
      mul_le_mul_of_nonneg_right (norm_halfPlaneDecay_le (a := a) (b := b) hc ξ) (by positivity)
    _ = _ := by ring

theorem schwartz_angularEnergy_integrable (g : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) := by
  have hi := (g.integrable_pow_mul (volume : Measure ℝ) 1).const_mul (SchwartzMap.seminorm ℝ 0 0 g)
  refine hi.mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  have h := mul_le_mul_of_nonneg_right (g.norm_le_seminorm ℝ ξ)
    (show 0 ≤ |ξ| * ‖g ξ‖ by positivity)
  simpa only [Real.norm_eq_abs, pow_one, pow_two, Real.norm_of_nonneg (by positivity : 0 ≤
    |ξ| * (‖g ξ‖ * ‖g ξ‖)), mul_assoc, mul_left_comm, mul_comm] using h

/-- The actual interior pairing of the compactly supported stream against a
real smooth potential with boundary value `η` is the exact positive
determinant-weighted Fourier energy. -/
theorem halfPlaneCutoffStreamRealCurrent_test_pairing {a b c R : ℝ}
    (hc : 0 < c) (hd : 0 ≤ a * c - b ^ 2) (hR : 0 < R)
    (η : SchwartzMap ℝ ℂ) (hη : ∀ S, R ≤ |S| → η S = 0)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (htrace : ∀ S, η S = (φ (0, S) : ℂ)) :
    let g := angularSchwartzFourier η
    (∫ q, fderiv ℝ φ q (halfPlaneCutoffStreamRealCurrent a b c g R q) ∂halfPlaneMeasure) =
      halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro g
  have hgS := schwartz_moment_tangent g
  have hgT := schwartz_moment_inward (a := a) (b := b) hc g
  have hgTS := schwartz_moment_mixed (a := a) (b := b) hc g
  rw [halfPlaneCutoffStreamRealCurrent_green hc g.integrable hgS hgT hgTS R φ hφ hφc]
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  have hmT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgT
  have hflux (S : ℝ) : (halfPlaneCutoffStreamChartCurrent a b c g R (0, S)).1 =
      (halfPlaneCutoffStreamFlux a b c g R S 0).2 := by
    dsimp only [halfPlaneCutoffStreamChartCurrent, halfPlaneCutoffStreamFlux]
    rw [halfPlaneCutoffDerivativeTrace_tangent_eq hc (integrable_streamSymbol_mul a b c g.integrable)
      hmS R (show ((0 : ℝ), S) ∈ closedPhysicalHalfPlane from (le_rfl : (0 : ℝ) ≤ 0))]
  let N := fun S : ℝ => -(halfPlaneCutoffStreamFlux a b c g R S 0).2
  have hN : Continuous N := by
    have hcont := continuousOn_halfPlaneCutoffDerivativeTrace hc
      (integrable_streamSymbol_mul a b c g.integrable) hmS hmT R true
    have hb : Continuous (fun S : ℝ => ((0 : ℝ), S)) := continuous_const.prodMk continuous_id
    have hmaps : MapsTo (fun S : ℝ => ((0 : ℝ), S)) univ closedPhysicalHalfPlane :=
      fun _ _ => (le_rfl : (0 : ℝ) ≤ 0)
    have hp := continuousOn_univ.mp (hcont.comp hb.continuousOn hmaps)
    convert hp using 1
    funext S
    simpa only [N, halfPlaneCutoffStreamChartCurrent, neg_neg, Function.comp_def, m] using
      congrArg Neg.neg (hflux S).symm
  have hnc : HasCompactSupport (fun S : ℝ => conj (η S)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun S hS => ?_
    have hs : R ≤ |S| := by
      by_contra! h
      rw [abs_lt] at h
      exact hS ⟨h.1.le, h.2.le⟩
    rw [hη S hs, map_zero]
  have hInt : Integrable (fun S => conj (η S) * N S) :=
    (Complex.continuous_conj.comp η.continuous).mul hN |>.integrable_of_hasCompactSupport hnc.mul_right
  have hB := congrArg Complex.re (halfPlaneCutoffStreamFlux_boundary_pairing hc hd hR η hη)
  change (∫ S, conj (η S) * N S).re =
    (((halfPlaneDetFactor a b c : ℂ)) * (((∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ)) : ℝ) : ℂ)).re at hB
  rw [show (∫ S, conj (η S) * N S).re = ∫ S, (conj (η S) * N S).re from (integral_re hInt).symm] at hB
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hB
  rw [← integral_neg]
  refine (integral_congr_ae (Eventually.of_forall fun S => ?_)).trans hB
  change -(φ (0, S) * (halfPlaneCutoffStreamChartCurrent a b c g R (0, S)).1.re) =
    (conj (η S) * N S).re
  rw [hflux, htrace]
  simp [N, Complex.mul_re]

/-- Real primal energy in normal-first chart coordinates. -/
def halfPlaneRealPrimalDensity (a b c : ℝ) (q : ℝ × ℝ) : ℝ :=
  a * q.2 ^ 2 + 2 * b * q.2 * q.1 + c * q.1 ^ 2

/-- Real inverse-matrix energy in normal-first chart coordinates. -/
def halfPlaneRealDualDensity (a b c : ℝ) (P : ℝ × ℝ) : ℝ :=
  (c * P.2 ^ 2 - 2 * b * P.2 * P.1 + a * P.1 ^ 2) / (a * c - b ^ 2)

theorem halfPlaneRealDualDensity_nonneg {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (P : ℝ × ℝ) :
    0 ≤ halfPlaneRealDualDensity a b c P := by
  unfold halfPlaneRealDualDensity
  apply div_nonneg _ hd.le
  have h : c * P.2 ^ 2 - 2 * b * P.2 * P.1 + a * P.1 ^ 2 =
      c * (P.2 - b / c * P.1) ^ 2 + ((a * c - b ^ 2) / c) * P.1 ^ 2 := by
    field_simp
    ring
  rw [h]
  positivity

/-- Pointwise Fenchel bound for the normal-first primal and dual energies. -/
theorem halfPlaneRealFenchel {a b c : ℝ} (hc : 0 < c) (hd : 0 < a * c - b ^ 2)
    (q P : ℝ × ℝ) :
    2 * (q.1 * P.1 + q.2 * P.2) - halfPlaneRealDualDensity a b c P ≤
      halfPlaneRealPrimalDensity a b c q := by
  let E := (P.1 - (b * q.2 + c * q.1), P.2 - (a * q.2 + b * q.1))
  have hpos := halfPlaneRealDualDensity_nonneg hc hd E
  have h : halfPlaneRealPrimalDensity a b c q + halfPlaneRealDualDensity a b c P -
      2 * (q.1 * P.1 + q.2 * P.2) = halfPlaneRealDualDensity a b c E := by
    dsimp only [halfPlaneRealPrimalDensity, halfPlaneRealDualDensity, E]
    field_simp
    ring
  linarith

/-- Tangent-normal components of the differential in the normal-first chart. -/
def halfPlaneRealGradient (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (fderiv ℝ φ q (1, 0), fderiv ℝ φ q (0, 1))

theorem fderiv_halfPlaneRealGradient_pair (φ : ℝ × ℝ → ℝ) (q P : ℝ × ℝ) :
    fderiv ℝ φ q P = (halfPlaneRealGradient φ q).1 * P.1 +
      (halfPlaneRealGradient φ q).2 * P.2 := by
  have h : P = P.1 • ((1, 0) : ℝ × ℝ) + P.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  calc
    _ = fderiv ℝ φ q (P.1 • ((1, 0) : ℝ × ℝ) + P.2 • ((0, 1) : ℝ × ℝ)) :=
      congrArg (fderiv ℝ φ q) h
    _ = _ := by simp only [halfPlaneRealGradient, map_add, map_smul, smul_eq_mul]; ring

/-- The lower trial bound against variable SPD coefficients, for compact C¹
competitors with the prescribed boundary trace. The two integrability
hypotheses concern their variable primal and dual energies. -/
theorem halfPlaneCutoffStream_test_lower {a b c R : ℝ}
    (hc : 0 < c) (hd : 0 ≤ a * c - b ^ 2) (hR : 0 < R)
    (η : SchwartzMap ℝ ℂ) (hη : ∀ S, R ≤ |S| → η S = 0)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (htrace : ∀ S, η S = (φ (0, S) : ℂ))
    (A B C : ℝ × ℝ → ℝ)
    (hSPD : ∀ᵐ q ∂halfPlaneMeasure, 0 < C q ∧ 0 < A q * C q - B q ^ 2) :
    let g := angularSchwartzFourier η
    let J := halfPlaneCutoffStreamRealCurrent a b c g R
    let D := fun q => halfPlaneRealDualDensity (A q) (B q) (C q) (J q)
    let U := fun q => halfPlaneRealPrimalDensity (A q) (B q) (C q) (halfPlaneRealGradient φ q)
    Integrable D halfPlaneMeasure → Integrable U halfPlaneMeasure →
      2 * (halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ)) -
        ∫ q, D q ∂halfPlaneMeasure ≤ ∫ q, U q ∂halfPlaneMeasure := by
  intro g J D U hD hU
  have hB := halfPlaneCutoffStreamRealCurrent_test_pairing hc hd hR η hη φ hφ hφc htrace
  let F := fun q => fderiv ℝ φ q (J q)
  have hFI : Integrable F halfPlaneMeasure := by
    let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
    have hm : Integrable m := integrable_streamSymbol_mul a b c g.integrable
    have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
      simpa only [m, mul_assoc, mul_left_comm] using
        integrable_streamSymbol_mul a b c (schwartz_moment_tangent g)
    have hmT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * m ξ) := by
      simpa only [m, mul_assoc, mul_left_comm] using
        integrable_streamSymbol_mul a b c (schwartz_moment_inward (a := a) (b := b) hc g)
    have hJ : ContinuousOn J closedPhysicalHalfPlane :=
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_halfPlaneCutoffDerivativeTrace hc hm hmS hmT R true).neg).prodMk
        (Complex.continuous_re.comp_continuousOn
          (continuousOn_halfPlaneCutoffDerivativeTrace hc hm hmS hmT R false))
    let r := fun q : ℝ × ℝ => (max 0 q.1, q.2)
    have hr : Continuous r := (continuous_const.max continuous_fst).prodMk continuous_snd
    have hmaps : MapsTo r univ closedPhysicalHalfPlane := by
      intro q _
      change 0 ≤ max 0 q.1
      exact le_max_left _ _
    let J' := J ∘ r
    let F' := fun q => fderiv ℝ φ q (J' q)
    have hC : Continuous J' := continuousOn_univ.mp (hJ.comp hr.continuousOn hmaps)
    have hF : Continuous F' := (hφ.continuous_fderiv one_ne_zero).clm_apply hC
    have hFc : HasCompactSupport F' := HasCompactSupport.intro hφc fun q hq => by
      dsimp only [F']
      rw [fderiv_of_notMem_tsupport ℝ hq, zero_apply]
    have hFint : Integrable F' halfPlaneMeasure := by
      have hμ : halfPlaneMeasure = (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) := by
        rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
      rw [hμ]
      exact (hF.integrable_of_hasCompactSupport hFc).integrableOn
    have hpos : ∀ᵐ q ∂halfPlaneMeasure, q.1 ∈ Ioi (0 : ℝ) := by
      change ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), q.1 ∈ Ioi (0 : ℝ)
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
      exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => Eventually.of_forall fun _ => h)
    apply hFint.congr
    filter_upwards [hpos] with q hq
    have hq' : 0 < q.1 := hq
    have hrq : r q = q := by cases q; simp [r, max_eq_right hq'.le]
    change fderiv ℝ φ q (J (r q)) = fderiv ℝ φ q (J q)
    rw [hrq]
  change (∫ q, F q ∂halfPlaneMeasure) =
    halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) at hB
  rw [← hB, ← integral_const_mul, ← integral_sub (hFI.const_mul _) hD]
  apply integral_mono_ae ((hFI.const_mul _).sub hD) hU
  filter_upwards [hSPD] with q hq
  change 2 * F q - D q ≤ U q
  dsimp only [F]
  rw [fderiv_halfPlaneRealGradient_pair]
  exact halfPlaneRealFenchel hq.1 hq.2 (halfPlaneRealGradient φ q) (J q)

/-- A uniform bound on the three coefficient perturbations controls the
quadratic energy perturbation by twice the squared Euclidean gradient. -/
theorem halfPlaneRealPrimalDensity_perturb {a b c a' b' c' ε : ℝ}
    (ha : |a' - a| ≤ ε) (hb : |b' - b| ≤ ε) (hc : |c' - c| ≤ ε) (q : ℝ × ℝ) :
    |halfPlaneRealPrimalDensity a' b' c' q - halfPlaneRealPrimalDensity a b c q| ≤
      2 * ε * (q.1 ^ 2 + q.2 ^ 2) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans ha
  have hq : 2 * |q.1| * |q.2| ≤ q.1 ^ 2 + q.2 ^ 2 := by
    nlinarith [sq_nonneg (|q.1| - |q.2|), sq_abs q.1, sq_abs q.2]
  have heq : halfPlaneRealPrimalDensity a' b' c' q - halfPlaneRealPrimalDensity a b c q =
      (a' - a) * q.2 ^ 2 + 2 * (b' - b) * q.2 * q.1 + (c' - c) * q.1 ^ 2 := by
    unfold halfPlaneRealPrimalDensity
    ring
  rw [heq]
  calc
    _ ≤ |(a' - a) * q.2 ^ 2| + |2 * (b' - b) * q.2 * q.1| + |(c' - c) * q.1 ^ 2| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ ε * q.2 ^ 2 + 2 * ε * |q.2| * |q.1| + ε * q.1 ^ 2 := by
      simp only [abs_mul, abs_of_nonneg (sq_nonneg q.1), abs_of_nonneg (sq_nonneg q.2),
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hq hε]

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneCutoffStreamRealCurrent_test_pairing
#print axioms PLaplaceGenus.halfPlaneRealFenchel

#print axioms PLaplaceGenus.halfPlaneCutoffStream_test_lower
#print axioms PLaplaceGenus.halfPlaneRealPrimalDensity_perturb
