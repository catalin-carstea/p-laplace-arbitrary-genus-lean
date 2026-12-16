import BoundaryHalfPlaneMixedCurrent

open MeasureTheory Set Filter Complex
open scoped Topology

noncomputable section

namespace PLaplaceGenus

private theorem compactSupport_normalSlice {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) (S : ℝ) :
    HasCompactSupport (fun T : ℝ => f (T, S)) :=
  HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image continuous_fst)
    (fun T hT => ⟨(T, S), subset_tsupport f hT, rfl⟩)

private theorem compactSupport_tangentSlice {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) (T : ℝ) :
    HasCompactSupport (fun S : ℝ => f (T, S)) :=
  HasCompactSupport.of_support_subset_isCompact (hf.isCompact.image continuous_snd)
    (fun S hS => ⟨(T, S), subset_tsupport f hS, rfl⟩)

private theorem tendsto_zero_atTop_of_compactSupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := hf.isCompact.bddAbove
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop b] with T hT
  symm
  exact Function.notMem_support.mp (fun hm => (not_lt_of_ge (hb (subset_tsupport f hm))) hT)

private theorem integral_plane_compactSupport_restrict {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Integrable f halfPlaneMeasure := by
  have hμ : halfPlaneMeasure = (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) := by
    rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  rw [hμ]
  exact (hf.integrable_of_hasCompactSupport hfc).integrableOn

/-- Green's identity for a chart current with continuous normal and tangent
components and opposite partial derivatives in the open half-plane. -/
theorem halfPlane_green_of_separate_derivatives (J : ℝ × ℝ → ℝ × ℝ) (H : ℝ × ℝ → ℝ)
    (hJ : Continuous J) (hH : Continuous H)
    (hN : ∀ S ⦃T⦄, 0 < T → HasDerivAt (fun t => (J (t, S)).1) (-H (T, S)) T)
    (hT : ∀ S ⦃T⦄, 0 < T → HasDerivAt (fun s => (J (T, s)).2) (H (T, S)) S)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ q, fderiv ℝ φ q (J q) ∂halfPlaneMeasure) =
      -(∫ S, φ (0, S) * (J (0, S)).1) := by
  let n : ℝ × ℝ := (1, 0)
  let t : ℝ × ℝ := (0, 1)
  let dN := fun q => fderiv ℝ φ q n
  let dT := fun q => fderiv ℝ φ q t
  let A := fun q => φ q * (J q).1
  let B := fun q => φ q * (J q).2
  let A' := fun q => dN q * (J q).1 - φ q * H q
  let B' := fun q => dT q * (J q).2 + φ q * H q
  have hφN (T S : ℝ) : HasDerivAt (fun y => φ (y, S)) (dN (T, S)) T :=
    ((hφ.differentiable one_ne_zero (T, S)).hasFDerivAt).comp_hasDerivAt T
      ((hasDerivAt_id T).prodMk (hasDerivAt_const T S))
  have hφT (T S : ℝ) : HasDerivAt (fun y => φ (T, y)) (dT (T, S)) S :=
    ((hφ.differentiable one_ne_zero (T, S)).hasFDerivAt).comp_hasDerivAt S
      ((hasDerivAt_const S T).prodMk (hasDerivAt_id S))
  have hA' (T S : ℝ) (hTp : 0 < T) : HasDerivAt (fun y => A (y, S)) (A' (T, S)) T := by
    have h := (hφN T S).mul (hN S hTp)
    rw [hasDerivAt_iff_isLittleO]
    simpa only [A, A', Pi.mul_apply, smul_eq_mul, sub_eq_add_neg, mul_neg, add_comm] using h.isLittleO
  have hB' (T S : ℝ) (hTp : 0 < T) : HasDerivAt (fun y => B (T, y)) (B' (T, S)) S := by
    have h := (hφT T S).mul (hT S hTp)
    rw [hasDerivAt_iff_isLittleO]
    simpa only [B, B', Pi.mul_apply, smul_eq_mul, add_comm] using h.isLittleO
  have hA : Continuous A := hφ.continuous.mul hJ.fst
  have hB : Continuous B := hφ.continuous.mul hJ.snd
  have hA'c : Continuous A' :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hJ.fst |>.sub
      (hφ.continuous.mul hH)
  have hB'c : Continuous B' :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hJ.snd |>.add
      (hφ.continuous.mul hH)
  have hAc : HasCompactSupport A := hφc.mul_right
  have hBc : HasCompactSupport B := hφc.mul_right
  have hC {f : ℝ × ℝ → ℝ} (hz : ∀ q, q ∉ tsupport φ → f q = 0) : HasCompactSupport f :=
    HasCompactSupport.intro hφc hz
  have hA'k : HasCompactSupport A' := hC fun q hq => by
    have hq0 : φ q = 0 := Function.notMem_support.mp (fun h => hq (subset_tsupport φ h))
    simp only [A', dN, fderiv_of_notMem_tsupport ℝ hq, zero_apply,
      hq0, zero_mul, sub_zero]
  have hB'k : HasCompactSupport B' := hC fun q hq => by
    have hq0 : φ q = 0 := Function.notMem_support.mp (fun h => hq (subset_tsupport φ h))
    simp only [B', dT, fderiv_of_notMem_tsupport ℝ hq, zero_apply,
      hq0, zero_mul, add_zero]
  have hTA (S : ℝ) : (∫ T in Ioi (0 : ℝ), A' (T, S)) = -A (0, S) := by
    have hcont : Continuous (fun T : ℝ => A (T, S)) := hA.comp (continuous_id.prodMk continuous_const)
    have hderiv : Integrable (fun T : ℝ => A' (T, S)) :=
      (hA'c.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (compactSupport_normalSlice hA'k S)
    simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
      hcont.continuousAt.continuousWithinAt (fun T hTp => hA' T S (show 0 < T from hTp)) hderiv.integrableOn
      (tendsto_zero_atTop_of_compactSupport (compactSupport_normalSlice hAc S))
  have hSB {T : ℝ} (hTp : 0 < T) : (∫ S, B' (T, S)) = 0 := by
    have cTS : Continuous (fun S : ℝ => (T, S)) := continuous_const.prodMk continuous_id
    apply integral_eq_zero_of_hasDerivAt_of_integrable (fun S => hB' T S hTp)
    · exact (hB'c.comp cTS).integrable_of_hasCompactSupport (compactSupport_tangentSlice hB'k T)
    · exact (hB.comp cTS).integrable_of_hasCompactSupport (compactSupport_tangentSlice hBc T)
  have hAI := integral_plane_compactSupport_restrict hA'c hA'k
  have hBI := integral_plane_compactSupport_restrict hB'c hB'k
  have hsum (q : ℝ × ℝ) : fderiv ℝ φ q (J q) = A' q + B' q := by
    have hv : J q = (J q).1 • n + (J q).2 • t := by
      ext <;> simp [n, t]
    calc
      _ = fderiv ℝ φ q ((J q).1 • n + (J q).2 • t) := congrArg (fderiv ℝ φ q) hv
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, A', B', dN, dT]; ring
  rw [integral_congr_ae (Eventually.of_forall hsum), integral_add hAI hBI]
  change Integrable A' ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) at hAI
  change Integrable B' ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)) at hBI
  rw [halfPlaneMeasure, integral_prod_symm _ hAI, integral_prod _ hBI]
  have hZ : (∫ T in Ioi (0 : ℝ), ∫ S, B' (T, S)) = 0 := by
    have hz : (fun T => ∫ S, B' (T, S)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hTp
      exact hSB hTp
    rw [integral_congr_ae hz]
    simp
  simp_rw [hTA, hZ, add_zero, integral_neg]
  rfl

/-- Real normal-first current used in the dual variational test. -/
def halfPlaneCutoffStreamRealCurrent (a b c : ℝ) (g : ℝ → ℂ) (R : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let J := halfPlaneCutoffStreamChartCurrent a b c g R q
  (J.1.re, J.2.re)

/-- Green pairing for the compactly supported physical cutoff stream. In
particular its real part is weakly divergence-free on interior tests. -/
theorem halfPlaneCutoffStreamRealCurrent_green {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (hgTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ)))
    (R : ℝ) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    (∫ q, fderiv ℝ φ q (halfPlaneCutoffStreamRealCurrent a b c g R q) ∂halfPlaneMeasure) =
      -(∫ S, φ (0, S) * (halfPlaneCutoffStreamRealCurrent a b c g R (0, S)).1) := by
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  let J₀ := halfPlaneCutoffStreamRealCurrent a b c g R
  let H₀ := fun q => (halfPlaneCutoffMixedDerivative a b c m R q).re
  have hm := integrable_streamSymbol_mul a b c hg
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  have hmT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgT
  have hmTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * m ξ)) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgTS
  have hJ₀ : ContinuousOn J₀ closedPhysicalHalfPlane :=
    (Complex.continuous_re.comp_continuousOn
      (continuousOn_halfPlaneCutoffDerivativeTrace hc hm hmS hmT R true).neg).prodMk
      (Complex.continuous_re.comp_continuousOn
        (continuousOn_halfPlaneCutoffDerivativeTrace hc hm hmS hmT R false))
  have hH₀ : ContinuousOn H₀ closedPhysicalHalfPlane :=
    Complex.continuous_re.comp_continuousOn (continuousOn_halfPlaneCutoffMixedDerivative hc hm hmS hmT hmTS R)
  let r := fun q : ℝ × ℝ => (max 0 q.1, q.2)
  let J := J₀ ∘ r
  let H := H₀ ∘ r
  have hr : Continuous r := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo r univ closedPhysicalHalfPlane := by
    intro q _
    change 0 ≤ max 0 q.1
    exact le_max_left _ _
  have hJ : Continuous J := continuousOn_univ.mp (hJ₀.comp hr.continuousOn hmaps)
  have hH : Continuous H := continuousOn_univ.mp (hH₀.comp hr.continuousOn hmaps)
  have hEq {q : ℝ × ℝ} (hq : 0 ≤ q.1) : r q = q := by cases q; simp [r, max_eq_right hq]
  have hN (S : ℝ) {T : ℝ} (hTp : 0 < T) :
      HasDerivAt (fun t => (J (t, S)).1) (-H (T, S)) T := by
    have h := (halfPlaneCutoffStreamChartCurrent_div_free hc hg hgS hgT hgTS R S hTp).1
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt T h
    have hp : 0 ≤ (T, S).1 := hTp.le
    change HasDerivAt (fun t => (J (t, S)).1) (-H₀ (r (T, S))) T
    rw [hEq hp]
    have hlocal : (fun t => (J (t, S)).1) =ᶠ[𝓝 T] fun t => (J₀ (t, S)).1 := by
      filter_upwards [Ioi_mem_nhds hTp] with t ht
      change (J₀ (r (t, S))).1 = (J₀ (t, S)).1
      rw [hEq (q := (t, S)) (show 0 ≤ t from le_of_lt ht)]
    apply HasDerivAt.congr_of_eventuallyEq _ hlocal
    simpa only [Complex.reCLM_apply, Complex.neg_re, Function.comp_def, H₀, J₀,
      halfPlaneCutoffStreamRealCurrent] using hd
  have hT (S : ℝ) {T : ℝ} (hTp : 0 < T) :
      HasDerivAt (fun s => (J (T, s)).2) (H (T, S)) S := by
    have h := (halfPlaneCutoffStreamChartCurrent_div_free hc hg hgS hgT hgTS R S hTp).2
    have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt S h
    simpa only [Complex.reCLM_apply, Function.comp_def, H₀, J, J₀, H, r, max_eq_right hTp.le,
      halfPlaneCutoffStreamRealCurrent] using hd
  have hG := halfPlane_green_of_separate_derivatives J H hJ hH hN hT φ hφ hφc
  have hAE : J =ᵐ[halfPlaneMeasure] J₀ := by
    have hpos : ∀ᵐ q ∂halfPlaneMeasure, q.1 ∈ Ioi (0 : ℝ) := by
      change ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), q.1 ∈ Ioi (0 : ℝ)
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
      exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => Eventually.of_forall fun _ => h)
    filter_upwards [hpos] with q hq
    change J₀ (r q) = J₀ q
    rw [hEq (q := q) (show 0 ≤ q.1 from le_of_lt hq)]
  rw [integral_congr_ae (hAE.mono fun q hq => congrArg (fderiv ℝ φ q) hq)] at hG
  simpa only [J, Function.comp_def, r, Prod.fst, Prod.snd, max_self] using hG

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlane_green_of_separate_derivatives

#print axioms PLaplaceGenus.halfPlaneCutoffStreamRealCurrent_green
