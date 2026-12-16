import FlatCutoffDual
import SubquadraticFixedIntegral
import LpExponentInclusion
import WeakBregmanSupport
import FieldMap

open Filter Matrix MeasureTheory NormedSpace Set
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

namespace PLaplaceGenus

private noncomputable def boundedInnerField
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : X → E)
    (hz : AEStronglyMeasurable z μ) (C : ℝ≥0) (hC : ∀ᵐ x ∂μ, ‖z x‖ ≤ C) :
    Lp E 1 μ →L[ℝ] Lp ℝ 1 μ :=
  lpFieldMap (fun x => innerSL ℝ (z x))
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hz)
    C (hC.mono fun x hx => by simpa only [innerSL_apply_norm] using hx)

/-- An essentially bounded coefficient defines a continuous linear functional
on (L^p) over a finite measure space. -/
def boundedInnerPairing
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (z : X → E) (hz : AEStronglyMeasurable z μ) (C : ℝ≥0) (hC : ∀ᵐ x ∂μ, ‖z x‖ ≤ C) :
    StrongDual ℝ (Lp E p μ) :=
  MeasureTheory.L1.integralCLM.comp
    ((boundedInnerField z hz C hC).comp (LpExponent.inclusion Fact.out))

private theorem boundedInnerField_ae
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : X → E)
    (hz : AEStronglyMeasurable z μ) (C : ℝ≥0) (hC : ∀ᵐ x ∂μ, ‖z x‖ ≤ C)
    (v : Lp E 1 μ) : boundedInnerField z hz C hC v =ᵐ[μ] fun x => ⟪z x, v x⟫_ℝ :=
  lpFieldMap_ae _ _ _ _ _

theorem boundedInnerPairing_integrable_apply
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (z : X → E) (hz : AEStronglyMeasurable z μ) (C : ℝ≥0) (hC : ∀ᵐ x ∂μ, ‖z x‖ ≤ C)
    (v : Lp E p μ) :
    Integrable (fun x => ⟪z x, v x⟫_ℝ) μ ∧
      boundedInnerPairing z hz C hC v = ∫ x, ⟪z x, v x⟫_ℝ ∂μ := by
  let I : Lp E p μ →L[ℝ] Lp E 1 μ := LpExponent.inclusion Fact.out
  let w := boundedInnerField z hz C hC (I v)
  have heq : w =ᵐ[μ] fun x => ⟪z x, v x⟫_ℝ := by
    filter_upwards [boundedInnerField_ae z hz C hC (I v), LpExponent.inclusion_coe (Fact.out : 1 ≤ p) v]
      with x h₁ h₂
    exact h₁.trans (congrArg (fun u => ⟪z x, u⟫_ℝ) h₂)
  refine ⟨(L1.integrable_coeFn w).congr heq, ?_⟩
  change L1.integralCLM w = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae heq

private theorem boundedInnerPairing_norm_le
    {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (z : X → E) (hz : AEStronglyMeasurable z μ) (C : ℝ≥0) (hC : ∀ᵐ x ∂μ, ‖z x‖ ≤ C) :
    ‖(boundedInnerPairing z hz C hC : StrongDual ℝ (Lp E p μ))‖ ≤
      (C : ℝ) * ‖(LpExponent.inclusion Fact.out : Lp E p μ →L[ℝ] Lp E 1 μ)‖ := by
  let I : Lp E p μ →L[ℝ] Lp E 1 μ := LpExponent.inclusion Fact.out
  let A := boundedInnerField z hz C hC
  have hA : ‖A‖ ≤ C := lpFieldMap_norm _ _ _ _
  calc
    _ ≤ ‖(L1.integralCLM : Lp ℝ 1 μ →L[ℝ] ℝ)‖ * ‖A.comp I‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A.comp I‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right L1.norm_Integral_le_one (norm_nonneg (A.comp I))
    _ ≤ ‖A‖ * ‖I‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hA (norm_nonneg I)

set_option backward.isDefEq.respectTransparency false in
/-- Uniform almost-everywhere convergence of bounded coefficients gives
operator-norm convergence of the induced (L^p) tests. -/
theorem tendsto_boundedInnerPairing_of_uniform_ae
    {I X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {l : Filter I} (z : I → X → E) (z₀ : X → E)
    (hz : ∀ t, AEStronglyMeasurable (z t) μ) (hz₀ : AEStronglyMeasurable z₀ μ)
    (C : I → ℝ≥0) (C₀ : ℝ≥0)
    (hC : ∀ t, ∀ᵐ x ∂μ, ‖z t x‖ ≤ C t) (hC₀ : ∀ᵐ x ∂μ, ‖z₀ x‖ ≤ C₀)
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ᵐ x ∂μ, ‖z t x - z₀ x‖ ≤ ε) :
    Tendsto (fun t => boundedInnerPairing (z t) (hz t) (C t) (hC t) :
      I → StrongDual ℝ (Lp E p μ)) l (𝓝 (boundedInnerPairing z₀ hz₀ C₀ hC₀)) := by
  let A : ℝ := ‖(LpExponent.inclusion Fact.out : Lp E p μ →L[ℝ] Lp E 1 μ)‖
  have hA : 0 ≤ A := norm_nonneg (LpExponent.inclusion Fact.out : Lp E p μ →L[ℝ] Lp E 1 μ)
  refine (tendsto_iff_norm_sub_tendsto_zero
    (f := fun t => (boundedInnerPairing (z t) (hz t) (C t) (hC t) :
      StrongDual ℝ (Lp E p μ)))
    (b := boundedInnerPairing z₀ hz₀ C₀ hC₀)).mpr ?_
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ≥0 := ⟨ε / (A + 1), div_nonneg hε.le (by positivity)⟩
  have hη : 0 < (η : ℝ) := div_pos hε (by positivity)
  filter_upwards [h η hη] with t ht
  let J : StrongDual ℝ (Lp E p μ) := boundedInnerPairing (z t) (hz t) (C t) (hC t)
  let J₀ : StrongDual ℝ (Lp E p μ) := boundedInnerPairing z₀ hz₀ C₀ hC₀
  let F := fun x => z t x - z₀ x
  have hF : AEStronglyMeasurable F μ := (hz t).sub hz₀
  have hdiff : J - J₀ = boundedInnerPairing F hF η ht := by
    ext v
    have h₁ := boundedInnerPairing_integrable_apply (z t) (hz t) (C t) (hC t) v
    have h₀ := boundedInnerPairing_integrable_apply z₀ hz₀ C₀ hC₀ v
    have hd := boundedInnerPairing_integrable_apply F hF η ht v
    change J v - J₀ v = _
    rw [show J v = _ from h₁.2, show J₀ v = _ from h₀.2, hd.2,
      ← integral_sub h₁.1 h₀.1]
    simp only [F, inner_sub_left]
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (norm_nonneg (J - J₀))]
  change ‖J - J₀‖ < ε
  rw [hdiff]
  calc
    _ ≤ (η : ℝ) * A := boundedInnerPairing_norm_le F hF η ht
    _ < (η : ℝ) * (A + 1) := mul_lt_mul_of_pos_left (by linarith) hη
    _ = ε := div_mul_cancel₀ _ (by positivity)

#print axioms PLaplaceGenus.boundedInnerPairing_integrable_apply
#print axioms PLaplaceGenus.tendsto_boundedInnerPairing_of_uniform_ae

end PLaplaceGenus

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

local instance : MeasurableSpace Plane := borel Plane
local instance : BorelSpace Plane := ⟨rfl⟩

private noncomputable def planeEquiv : Plane ≃L[ℝ] Covector :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

private theorem flatFlux_eq_smul (p : ℝ) (b : Plane) :
    planeEquiv.symm (fluxVector p 1 (planeEquiv b)) = ‖b‖ ^ (p - 2) • b := by
  have hq : lengthSq 1 (planeEquiv b) = ‖b‖ ^ (2 : ℕ) := lengthSq_one_eq_norm_sq b
  have hp : (2 : ℝ) * ((p - 2) / 2) = p - 2 := by ring
  rw [fluxVector, Matrix.det_one, Real.sqrt_one, one_mul, inv_one, one_mulVec,
    map_smul, ContinuousLinearEquiv.symm_apply_apply, hq, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg b)]
  norm_num [hp]

private theorem continuous_flatFlux_superlinear {p : ℝ} (hp : 1 < p) :
    Continuous (fun b : Plane => ‖b‖ ^ (p - 2) • b) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  by_cases hb : b = 0
  · subst b
    change Tendsto (fun b : Plane => ‖b‖ ^ (p - 2) • b) (𝓝 0) (𝓝 (‖(0 : Plane)‖ ^ (p - 2) • (0 : Plane)))
    rw [smul_zero]
    have hpow : ∀ v : Plane, ‖‖v‖ ^ (p - 2) • v‖ = ‖v‖ ^ (p - 1) := by
      intro v
      by_cases hv : v = 0
      · simp [hv, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
      · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg v) _),
          ← Real.rpow_add_one (norm_ne_zero_iff.mpr hv), show p - 2 + 1 = p - 1 by ring]
    have hpowCont : Continuous (fun b : Plane => ‖b‖ ^ (p - 1)) :=
      continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
    apply squeeze_zero_norm'
    · exact Eventually.of_forall fun v => (hpow v).le
    · simpa only [norm_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (show Tendsto _ (𝓝 (0 : Plane)) (𝓝 (‖(0 : Plane)‖ ^ (p - 1))) from
          hpowCont.continuousAt)
  · exact (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hb))).smul
      continuousAt_id

private theorem continuous_flatFluxQuotient_superlinear {p : ℝ} (hp : 1 < p) (t : ℝ) :
    Continuous (fun z : Plane × Plane => flatFluxQuotient p t z.1 z.2) := by
  let F : Plane → Plane := fun b => ‖b‖ ^ (p - 2) • b
  have hF : Continuous F := continuous_flatFlux_superlinear hp
  have hshift : Continuous (fun z : Plane × Plane => z.1 + t • z.2) :=
    continuous_fst.add ((continuous_const (y := t)).smul continuous_snd)
  have h : (fun z : Plane × Plane => flatFluxQuotient p t z.1 z.2) =
      (fun z : Plane × Plane => t⁻¹ • (F (z.1 + t • z.2) - F z.1)) := by
    funext z
    change planeEquiv.symm (t⁻¹ • (fluxVector p 1 (planeEquiv z.1 + t • planeEquiv z.2) -
      fluxVector p 1 (planeEquiv z.1))) = _
    rw [map_smul, map_sub, ← map_smul planeEquiv, ← map_add, flatFlux_eq_smul, flatFlux_eq_smul]
  rw [h]
  exact (continuous_const (y := t⁻¹)).smul ((hF.comp hshift).sub (hF.comp continuous_fst))


private theorem exists_maskedBoundedCoefficient
    {X Y : Type*} [MeasurableSpace X] {μ : Measure X}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (g : X → Y) (hg : Measurable g) {K : Set Y} (hK : IsCompact K)
    (F : Y → Plane) (hF : ContinuousOn F K) :
    ∃ C : ℝ≥0, AEStronglyMeasurable ((g ⁻¹' K).indicator (F ∘ g)) μ ∧
      ∀ x, ‖(g ⁻¹' K).indicator (F ∘ g) x‖ ≤ (C : ℝ) := by
  classical
  have hKm := hK.isClosed.measurableSet
  have hm : Measurable ((g ⁻¹' K).indicator (F ∘ g)) := by
    have heq : (g ⁻¹' K).indicator (F ∘ g) = K.piecewise F (fun _ => 0) ∘ g := by
      funext x
      by_cases hx : g x ∈ K <;> simp [Set.indicator, hx]
    rw [heq]
    exact (ContinuousOn.measurable_piecewise hF continuous_zero.continuousOn hKm).comp hg
  obtain ⟨C, hC⟩ := hK.bddAbove_image hF.norm
  refine ⟨(max C 0).toNNReal, hm.aestronglyMeasurable, fun x => ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right _ _)]
  by_cases hx : x ∈ g ⁻¹' K
  · rw [indicator_of_mem hx]
    exact (hC ⟨g x, hx, rfl⟩).trans (le_max_left _ _)
  · simpa only [indicator_of_notMem hx, norm_zero] using le_max_right C 0

private theorem inner_planeEquiv_symm (v : Plane) (z : Covector) :
    ⟪planeEquiv.symm z, v⟫_ℝ = planeEquiv v ⬝ᵥ z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  simp only [planeEquiv, PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp]
  rfl

private theorem cutoff_indicator_zero {X : Type*} {S : Set X} {a b : X → Plane}
    {p t : ℝ} {x : X} :
    flatFluxQuotient p t (a x) (S.indicator b x) =
      S.indicator (fun y => flatFluxQuotient p t (a y) (b y)) x := by
  classical
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, flatFluxQuotient, map_zero, smul_zero, add_zero, sub_self]

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
theorem exists_subquadratic_cutoff_dual
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)
    (a b₀ : Lp Plane p μ) {δ R : ℝ} (hδ : 0 < δ) :
    let S : Set X := {x | δ ≤ ‖a x‖ ∧ ‖a x‖ ≤ R ∧ ‖b₀ x‖ ≤ R}
    let q : ℝ := ∫ x in S, (WithLp.ofLp (b₀ x)) ⬝ᵥ
      conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ WithLp.ofLp (b₀ x) ∂μ
    ∃ (c : Lp Plane p μ) (J : ℝ → StrongDual ℝ (Lp Plane p μ))
      (J₀ : StrongDual ℝ (Lp Plane p μ)),
      (c =ᵐ[μ] S.indicator (fun x => b₀ x)) ∧
      Tendsto J (𝓝[≠] 0) (𝓝 J₀) ∧ J₀ (b₀ - c) = 0 ∧
      (∀ t v, let F : X → ℝ := fun x => (WithLp.ofLp (v x)) ⬝ᵥ
          ((t : ℝ)⁻¹ • (fluxVector p.toReal 1 (WithLp.ofLp (a x) + t • WithLp.ofLp (c x)) -
            fluxVector p.toReal 1 (WithLp.ofLp (a x))))
        Integrable F μ ∧ J t v = ∫ x, F x ∂μ) ∧
      Tendsto (fun t : ℝ => ∫ x, scaledBregman p.toReal 1
        (WithLp.ofLp (a x)) (WithLp.ofLp (c x)) t ∂μ) (𝓝[≠] 0) (𝓝 q) := by
  classical
  intro S q
  have hpTop : p ≠ ⊤ := ne_top_of_lt (hp₂.trans (ENNReal.ofNat_lt_top (n := 2)))
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  let g : X → Plane × Plane := fun x => (a x, b₀ x)
  have hg : Measurable g := (Lp.stronglyMeasurable a).measurable.prodMk
    (Lp.stronglyMeasurable b₀).measurable
  let P : Set Plane := {z | δ ≤ ‖z‖} ∩ Metric.closedBall 0 R
  let K : Set (Plane × Plane) := P ×ˢ Metric.closedBall 0 R
  have hP : IsCompact P :=
    (isCompact_closedBall (0 : Plane) R).inter_left (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := hP.prod (isCompact_closedBall (0 : Plane) R)
  have hS : g ⁻¹' K = S := by
    ext x
    simp only [mem_preimage, K, P, mem_prod, mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right, g, S, and_assoc]
  have hSm : MeasurableSet S := hS ▸ hg hK.isClosed.measurableSet
  let c₀ : X → Plane := S.indicator (fun x => b₀ x)
  have hc := (Lp.memLp b₀).indicator hSm.nullMeasurableSet
  let c : Lp Plane p μ := hc.toLp c₀
  have hcc : c =ᵐ[μ] c₀ := MemLp.coeFn_toLp hc
  let e := planeEquiv
  have hKne (z : Plane × Plane) (hz : z ∈ K) : e z.1 ≠ 0 := by
    have hlow : δ ≤ ‖z.1‖ := hz.1.1
    intro he
    have hz₀ : z.1 = 0 := e.injective (by simpa using he)
    rw [hz₀, norm_zero] at hlow
    exact (not_le_of_gt hδ) hlow
  let Q (t : ℝ) : Plane × Plane → Plane := fun z => flatFluxQuotient p.toReal t z.1 z.2
  let D : Plane × Plane → Plane := fun z =>
    e.symm (conductivity p.toReal 1 (e z.1) *ᵥ e z.2)
  let f (t : ℝ) := (g ⁻¹' K).indicator (Q t ∘ g)
  let d := (g ⁻¹' K).indicator (D ∘ g)
  have hD : ContinuousOn D K := by
    have H : ContinuousOn (fun z : Plane × Plane => conductivity p.toReal 1 (e z.1)) K :=
      continuousOn_conductivity_comp p.toReal continuous_const.continuousOn
        (e.continuous.comp continuous_fst).continuousOn (fun _ _ => Matrix.PosDef.one) hKne
    have hmul : Continuous (fun z : Mat₂ × Covector => z.1 *ᵥ z.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    have harg : ContinuousOn
        (fun z : Plane × Plane => (conductivity p.toReal 1 (e z.1), e z.2)) K :=
      H.prodMk (e.continuous.comp continuous_snd).continuousOn
    change ContinuousOn ((fun z : Mat₂ × Covector => e.symm (z.1 *ᵥ z.2)) ∘
      (fun z : Plane × Plane => (conductivity p.toReal 1 (e z.1), e z.2))) K
    exact (e.symm.continuous.comp hmul).comp_continuousOn harg
  choose C hFm hFbound using fun t : ℝ => exists_maskedBoundedCoefficient (μ := μ) g hg hK (Q t)
    (continuous_flatFluxQuotient_superlinear hpR t).continuousOn
  obtain ⟨C₀, hDm, hDbound⟩ := exists_maskedBoundedCoefficient (μ := μ) g hg hK D hD
  have hFae (t : ℝ) : ∀ᵐ x ∂μ, ‖f t x‖ ≤ C t := Eventually.of_forall (hFbound t)
  have hDae : ∀ᵐ x ∂μ, ‖d x‖ ≤ C₀ := Eventually.of_forall hDbound
  let J (t : ℝ) : StrongDual ℝ (Lp Plane p μ) := boundedInnerPairing (f t) (hFm t) (C t) (hFae t)
  let J₀ : StrongDual ℝ (Lp Plane p μ) := boundedInnerPairing d hDm C₀ hDae
  refine ⟨c, J, J₀, hcc, ?_, ?_, ?_, ?_⟩
  · apply tendsto_boundedInnerPairing_of_uniform_ae
    intro ε hε
    let T : ℝ := ‖e.symm.toContinuousLinearMap‖
    have hT : 0 ≤ T := norm_nonneg _
    let η := ε / (T + 1)
    have hη : 0 < η := by dsimp [η]; positivity
    let K' : Set (Covector × Covector) := (fun z : Plane × Plane => (e z.1, e z.2)) '' K
    have hK' : IsCompact K' :=
      hK.image ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd))
    have hK'ne (z : Covector × Covector) (hz : z ∈ K') : z.1 ≠ 0 := by
      obtain ⟨v, hv, rfl⟩ := hz
      exact hKne v hv
    obtain ⟨r, hr, hrq⟩ := exists_uniform_directional_flux_quotient_bound_const_metric p.toReal
      Matrix.PosDef.one hK' hK'ne hη
    have htr : {t : ℝ | |t| < r} ∈ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_le_nhds (by simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hr)
    filter_upwards [htr, self_mem_nhdsWithin] with t ht htn
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ g ⁻¹' K
    · change ‖(g ⁻¹' K).indicator _ x - (g ⁻¹' K).indicator _ x‖ ≤ ε
      rw [indicator_of_mem hx, indicator_of_mem hx]
      have hm : (e ((g x).1), e ((g x).2)) ∈ K' := ⟨g x, hx, rfl⟩
      have hraw := hrq t (abs_pos.mpr htn) ht _ hm
      change ‖e.symm _ - e.symm _‖ ≤ ε
      rw [← e.symm.map_sub]
      calc
        _ ≤ T * η := (e.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hraw hT)
        _ ≤ (T + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
        _ = ε := by dsimp [η]; field_simp
    · simp only [f, d, indicator_of_notMem hx, sub_self, norm_zero, hε.le]
  · rw [(boundedInnerPairing_integrable_apply d hDm C₀ hDae (b₀ - c)).2]
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_sub b₀ c, hcc] with x hx hcx
    change ⟪d x, (b₀ - c) x⟫_ℝ = 0
    rw [hx, Pi.sub_apply, hcx]
    by_cases hxS : x ∈ S
    · rw [show c₀ x = b₀ x from indicator_of_mem hxS _, sub_self, inner_zero_right]
    · have hd : d x = 0 := indicator_of_notMem (hS.symm ▸ hxS) _
      rw [hd, inner_zero_left]
  · intro t v F
    have hpair := boundedInnerPairing_integrable_apply (f t) (hFm t) (C t) (hFae t) v
    have heq : (fun x => ⟪f t x, v x⟫_ℝ) =ᵐ[μ] F := by
      filter_upwards [hcc] with x hx
      have hf : f t x = flatFluxQuotient p.toReal t (a x) (c x) := by
        rw [hx, cutoff_indicator_zero (S := S)]
        change (g ⁻¹' K).indicator _ x = S.indicator _ x
        rw [hS]
        rfl
      rw [hf]
      exact inner_planeEquiv_symm _ _
    exact ⟨hpair.1.congr heq, hpair.2.trans (integral_congr_ae heq)⟩
  · have hcrit : ∀ᵐ x ∂μ, a x = 0 → c x = 0 := by
      filter_upwards [hcc] with x hx ha
      have hn : x ∉ S := by
        intro h
        have hlow : δ ≤ ‖a x‖ := h.1
        rw [ha, norm_zero] at hlow
        exact (not_le_of_gt hδ) hlow
      exact hx.trans (indicator_of_notMem hn _)
    let G : X → ℝ := fun x => (WithLp.ofLp (c x)) ⬝ᵥ
      conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ WithLp.ofLp (c x)
    let G₀ : X → ℝ := fun x => (WithLp.ofLp (b₀ x)) ⬝ᵥ
      conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ WithLp.ofLp (b₀ x)
    have hin : (fun x => ⟪d x, c x⟫_ℝ) =ᵐ[μ] G := by
      filter_upwards [hcc] with x hx
      have hd : d x = e.symm (conductivity p.toReal 1 (e (a x)) *ᵥ e (c x)) := by
        change (g ⁻¹' K).indicator _ x = _
        rw [hS, hx]
        by_cases h : x ∈ S
        · simp only [c₀, indicator_of_mem h, Function.comp_apply, D, g]
        · simp only [c₀, indicator_of_notMem h, map_zero, mulVec_zero]
      rw [hd]
      exact inner_planeEquiv_symm _ _
    have hG : Integrable G μ := (boundedInnerPairing_integrable_apply d hDm C₀ hDae c).1.congr hin
    have hmasked : G =ᵐ[μ] S.indicator G₀ := by
      filter_upwards [hcc] with x hx
      change (planeEquiv (c x)) ⬝ᵥ _ *ᵥ planeEquiv (c x) = _
      rw [hx]
      by_cases h : x ∈ S
      · simp only [c₀, indicator_of_mem h, G₀]
        rfl
      · simp only [c₀, indicator_of_notMem h, map_zero, mulVec_zero, zero_dotProduct]
    have hq : ∫ x, G x ∂μ = q := (integral_congr_ae hmasked).trans
      (integral_indicator hSm)
    rw [← hq]
    exact tendsto_integral_scaledBregman_subquadratic hp hp₂ a c hcrit hG

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_subquadratic_cutoff_dual

namespace PLaplaceGenus

/-- Along a bounded weakly convergent family of gradients, every masked
conductivity energy of the limit bounds the scaled remainders from below. -/
theorem eventually_lt_of_subquadratic_cutoff_support
    {X I : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {l : Filter I}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)
    (a b₀ : Lp Plane p μ) (b : I → Lp Plane p μ) (t : I → ℝ)
    (ht : Tendsto t l (𝓝[≠] 0))
    (hb : Tendsto (toWeakSpace ℝ (Lp Plane p μ) ∘ b) l (𝓝 (toWeakSpace ℝ (Lp Plane p μ) b₀)))
    {C : ℝ} (hC : ∀ᶠ i in l, ‖b i‖ ≤ C) {δ R d : ℝ} (hδ : 0 < δ)
    (hd : d < ∫ x in {x | δ ≤ ‖a x‖ ∧ ‖a x‖ ≤ R ∧ ‖b₀ x‖ ≤ R},
      (WithLp.ofLp (b₀ x)) ⬝ᵥ conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ
        WithLp.ofLp (b₀ x) ∂μ) :
    ∀ᶠ i in l, d < ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b i x)) (t i) ∂μ := by
  obtain ⟨c, J, J₀, _, hJ, hJ₀, hpair, hq⟩ := exists_subquadratic_cutoff_dual (R := R) hp hp₂ a b₀ hδ
  have hpTop : p ≠ ⊤ := ne_top_of_lt (hp₂.trans (ENNReal.ofNat_lt_top (n := 2)))
  have ht₀ : ∀ᶠ i in l, t i ≠ 0 := ht.eventually self_mem_nhdsWithin
  refine eventually_lt_of_weak_scaledBregman_support hp hpTop a c b b₀ t ht₀ hb hC
    (J ∘ t) J₀ (hJ.comp ht) ?_ _ (hq.comp ht) d ?_
  · apply Eventually.of_forall
    intro i
    obtain ⟨hF, hJF⟩ := hpair (t i) (b i - c)
    refine ⟨_, hF, hJF, ?_⟩
    filter_upwards [Lp.coeFn_sub (b i) c] with x hx
    rw [hx, Pi.sub_apply]
    rfl
  · simpa only [hJ₀, mul_zero, add_zero] using hd

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_lt_of_subquadratic_cutoff_support
