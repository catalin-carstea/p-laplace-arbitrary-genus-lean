import BoundaryHalfPlanePrimalTrial

open MeasureTheory Set Filter Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

private theorem ae_halfPlane_mem_closed :
    ∀ᵐ q ∂halfPlaneMeasure, q ∈ closedPhysicalHalfPlane := by
  have hpos : ∀ᵐ q ∂halfPlaneMeasure, q.1 ∈ Ioi (0 : ℝ) := by
    change ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), q.1 ∈ Ioi (0 : ℝ)
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => Eventually.of_forall fun _ => h)
  apply hpos.mono
  intro q hq
  change 0 ≤ q.1
  exact le_of_lt hq

/-- A continuous-on-the-closed-half-plane function with compact support is
integrable on the half-plane. It may have arbitrary values outside. -/
theorem integrable_halfPlane_of_continuousOn_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : ContinuousOn f closedPhysicalHalfPlane) (hfc : HasCompactSupport f) :
    Integrable f halfPlaneMeasure := by
  let K := tsupport f ∩ closedPhysicalHalfPlane
  have hclosed : IsClosed closedPhysicalHalfPlane := isClosed_le continuous_const continuous_fst
  have hK : IsCompact K := hfc.isCompact.inter_right hclosed
  have hKI : IntegrableOn f K volume :=
    (hf.mono (inter_subset_right : K ⊆ closedPhysicalHalfPlane)).integrableOn_compact hK
  have hI : Integrable (closedPhysicalHalfPlane.indicator f) volume := by
    apply (integrableOn_iff_integrable_of_support_subset
      (s := K) (f := closedPhysicalHalfPlane.indicator f) ?_).1
    · exact hKI.congr_fun (fun q hq => (Set.indicator_of_mem hq.2 f).symm) hK.measurableSet
    · intro q hq
      have hmem : q ∈ closedPhysicalHalfPlane := by
        by_contra h
        exact hq (Set.indicator_of_notMem h f)
      have hs : q ∈ Function.support f := by
        rw [Function.mem_support] at hq ⊢
        rwa [Set.indicator_of_mem hmem] at hq
      exact ⟨subset_tsupport f hs, hmem⟩
  have hμ : halfPlaneMeasure = (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) := by
    rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  have hI' : Integrable (closedPhysicalHalfPlane.indicator f) halfPlaneMeasure := by
    rw [hμ]
    exact hI.integrableOn
  exact hI'.congr (ae_halfPlane_mem_closed.mono fun q hq => Set.indicator_of_mem hq f)

theorem hasCompactSupport_halfPlaneCutoffPartial {R : ℝ} (hR : 0 < R) (tangent : Bool) :
    HasCompactSupport (halfPlaneCutoffPartial R tangent) := by
  apply HasCompactSupport.intro (hasCompactSupport_halfPlaneCutoff hR)
  intro q hq
  have hnear := notMem_tsupport_iff_eventuallyEq.mp hq
  obtain ⟨T, S⟩ := q
  cases tangent
  · have hcont : Continuous (fun y : ℝ => (y, S)) := continuous_id.prodMk continuous_const
    have h := hnear.comp_tendsto hcont.continuousAt
    exact (hasDerivAt_halfPlaneCutoff_inward R T S).deriv.symm.trans (h.deriv_eq.trans (deriv_const T _))
  · have hcont : Continuous (fun y : ℝ => (T, y)) := continuous_const.prodMk continuous_id
    have h := hnear.comp_tendsto hcont.continuousAt
    exact (hasDerivAt_halfPlaneCutoff_tangent R T S).deriv.symm.trans (h.deriv_eq.trans (deriv_const S _))

theorem hasCompactSupport_halfPlaneCutoffDerivativeTrace {R : ℝ} (hR : 0 < R)
    (a b c : ℝ) (g : ℝ → ℂ) (tangent : Bool) :
    HasCompactSupport (halfPlaneCutoffDerivativeTrace a b c g R tangent) := by
  have hc : HasCompactSupport (fun q => ((halfPlaneCutoff R q : ℝ) : ℂ)) :=
    (hasCompactSupport_halfPlaneCutoff hR).comp_left Complex.ofReal_zero
  have hd : HasCompactSupport (fun q => ((halfPlaneCutoffPartial R tangent q : ℝ) : ℂ)) :=
    (hasCompactSupport_halfPlaneCutoffPartial hR tangent).comp_left Complex.ofReal_zero
  exact hd.mul_right.add hc.mul_right

theorem hasCompactSupport_halfPlaneCutoffStreamChartCurrent {R : ℝ} (hR : 0 < R)
    (a b c : ℝ) (g : ℝ → ℂ) :
    HasCompactSupport (halfPlaneCutoffStreamChartCurrent a b c g R) := by
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have h1 := hasCompactSupport_halfPlaneCutoffDerivativeTrace hR a b c m true
  have h2 := hasCompactSupport_halfPlaneCutoffDerivativeTrace hR a b c m false
  apply HasCompactSupport.intro (h1.isCompact.union h2.isCompact)
  intro q hq
  have h1z : halfPlaneCutoffDerivativeTrace a b c m R true q = 0 :=
    Function.notMem_support.mp (fun h => hq (Or.inl (subset_tsupport _ h)))
  have h2z : halfPlaneCutoffDerivativeTrace a b c m R false q = 0 :=
    Function.notMem_support.mp (fun h => hq (Or.inr (subset_tsupport _ h)))
  change (-halfPlaneCutoffDerivativeTrace a b c m R true q,
    halfPlaneCutoffDerivativeTrace a b c m R false q) = 0
  rw [h1z, h2z, neg_zero]
  rfl

theorem hasCompactSupport_halfPlaneCutoffStreamRealCurrent {R : ℝ} (hR : 0 < R)
    (a b c : ℝ) (g : ℝ → ℂ) :
    HasCompactSupport (halfPlaneCutoffStreamRealCurrent a b c g R) := by
  change HasCompactSupport
    ((fun p : ℂ × ℂ => (p.1.re, p.2.re)) ∘ halfPlaneCutoffStreamChartCurrent a b c g R)
  exact (hasCompactSupport_halfPlaneCutoffStreamChartCurrent hR a b c g).comp_left
    (g := fun p : ℂ × ℂ => (p.1.re, p.2.re)) (by simp)

theorem continuousOn_halfPlaneCutoffStreamChartCurrent {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ)) (R : ℝ) :
    ContinuousOn (halfPlaneCutoffStreamChartCurrent a b c g R) closedPhysicalHalfPlane := by
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have hm := integrable_streamSymbol_mul a b c hg
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  have hmT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgT
  exact (continuousOn_halfPlaneCutoffDerivativeTrace hc hm hmS hmT R true).neg.prodMk
    (continuousOn_halfPlaneCutoffDerivativeTrace hc hm hmS hmT R false)

theorem measurable_halfPlaneCutoffDerivativeTrace {a b c : ℝ} {g : ℝ → ℂ}
    (hg : Measurable g) (R : ℝ) (tangent : Bool) :
    Measurable (halfPlaneCutoffDerivativeTrace a b c g R tangent) := by
  have hV := measurable_halfPlaneExtension (a := a) (b := b) (c := c) hg
  have hχ := Complex.continuous_ofReal.measurable.comp (contDiff_halfPlaneCutoff R).continuous.measurable
  have hdχ := Complex.continuous_ofReal.measurable.comp (continuous_halfPlaneCutoffPartial R tangent).measurable
  have hl : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
  have hm : Measurable (fun ξ : ℝ => if tangent then Complex.I * (ξ : ℂ) * g ξ
      else -halfPlaneDecay a b c ξ * g ξ) := by
    cases tangent
    · exact hl.neg.mul hg
    · exact (Complex.continuous_ofReal.measurable.const_mul _).mul hg
  exact (hdχ.mul hV).add (hχ.mul (measurable_halfPlaneExtension hm))

theorem measurable_halfPlaneCutoffStreamRealCurrent (a b c : ℝ) {g : ℝ → ℂ}
    (hg : Measurable g) (R : ℝ) : Measurable (halfPlaneCutoffStreamRealCurrent a b c g R) := by
  have hm : Measurable (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ) :=
    (measurable_streamSymbol a b c).mul hg
  exact (Complex.continuous_re.measurable.comp (measurable_halfPlaneCutoffDerivativeTrace hm R true).neg).prodMk
    (Complex.continuous_re.measurable.comp (measurable_halfPlaneCutoffDerivativeTrace hm R false))

theorem continuousOn_halfPlaneCutoffStreamRealCurrent {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ)) (R : ℝ) :
    ContinuousOn (halfPlaneCutoffStreamRealCurrent a b c g R) closedPhysicalHalfPlane := by
  have h := continuousOn_halfPlaneCutoffStreamChartCurrent hc hg hgS hgT R
  exact (Complex.continuous_re.comp_continuousOn h.fst).prodMk
    (Complex.continuous_re.comp_continuousOn h.snd)

theorem halfPlaneRealDualDensity_re_le {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (P : ℂ × ℂ) :
    halfPlaneRealDualDensity a b c (P.1.re, P.2.re) ≤ halfPlaneDualEnergyDensity a b c P.swap := by
  have heq : halfPlaneDualEnergyDensity a b c P.swap =
      halfPlaneRealDualDensity a b c (P.1.re, P.2.re) +
        halfPlaneRealDualDensity a b c (P.1.im, P.2.im) := by
    simp only [halfPlaneDualEnergyDensity, halfPlaneRealDualDensity, Prod.swap,
      Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      div_eq_mul_inv]
    ring
  rw [heq]
  exact le_add_of_nonneg_right (halfPlaneRealDualDensity_nonneg hc hd _)

theorem halfPlaneRealPrimalDensity_nonneg {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (P : ℝ × ℝ) :
    0 ≤ halfPlaneRealPrimalDensity a b c P := by
  have h : halfPlaneRealPrimalDensity a b c P =
      (a * c - b ^ 2) / c * P.2 ^ 2 + c * (P.1 + b / c * P.2) ^ 2 := by
    unfold halfPlaneRealPrimalDensity
    field_simp
    ring
  rw [h]
  positivity

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_halfPlane_of_continuousOn_hasCompactSupport
#print axioms PLaplaceGenus.halfPlaneRealDualDensity_re_le
