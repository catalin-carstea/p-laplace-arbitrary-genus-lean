import BoundaryHalfPlaneVariational
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Extend

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace PLaplaceGenus

def halfPlaneReflect (a b : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  if 0 ≤ q.1 then f q else a * f (-q.1, q.2) + b * f (-2 * q.1, q.2)

private theorem continuous_halfPlaneReflect {a b : ℝ} (hab : a + b = 1)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f closedPhysicalHalfPlane) :
    Continuous (halfPlaneReflect a b f) := by
  classical
  have hclosed : IsClosed closedPhysicalHalfPlane := isClosed_le continuous_const continuous_fst
  have hleft : closure closedPhysicalHalfPlaneᶜ ⊆ {q : ℝ × ℝ | q.1 ≤ 0} :=
    closure_minimal (fun q hq => by
      have hq' : ¬0 ≤ q.1 := hq
      exact le_of_not_ge hq') (isClosed_le continuous_fst continuous_const)
  have hmap₁ : MapsTo (fun q : ℝ × ℝ => (-q.1, q.2)) (closure closedPhysicalHalfPlaneᶜ)
      closedPhysicalHalfPlane := by
    intro q hq
    change 0 ≤ -q.1
    exact neg_nonneg.mpr (hleft hq)
  have hmap₂ : MapsTo (fun q : ℝ × ℝ => (-2 * q.1, q.2)) (closure closedPhysicalHalfPlaneᶜ)
      closedPhysicalHalfPlane := by
    intro q hq
    change 0 ≤ -2 * q.1
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (hleft hq)
  have h1 := hf.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn hmap₁
  have h2 := hf.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn hmap₂
  have hc : ContinuousOn (fun q : ℝ × ℝ => a * f (-q.1, q.2) + b * f (-2 * q.1, q.2))
      (closure closedPhysicalHalfPlaneᶜ) :=
    (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
  have hEq : halfPlaneReflect a b f = closedPhysicalHalfPlane.piecewise f
      (fun q : ℝ × ℝ => a * f (-q.1, q.2) + b * f (-2 * q.1, q.2)) := by
    funext q
    by_cases h : 0 ≤ q.1 <;> simp [Set.piecewise, halfPlaneReflect, closedPhysicalHalfPlane, h]
  rw [hEq]
  apply continuous_piecewise _ (hclosed.closure_eq.symm ▸ hf) hc
  intro q hq
  have hqL : q ∈ closure closedPhysicalHalfPlaneᶜ := by
    simpa only [closure_compl, Set.mem_compl_iff] using hq.2
  have hqR : q ∈ closedPhysicalHalfPlane := by
    simpa only [hclosed.closure_eq] using hq.1
  have hq' : q.1 = 0 := le_antisymm (hleft hqL) hqR
  have h1' : (-q.1, q.2) = q := Prod.ext (by rw [hq', neg_zero]) rfl
  have h2' : (-2 * q.1, q.2) = q := Prod.ext (by rw [hq', mul_zero]) rfl
  rw [h1', h2', ← add_mul, hab, one_mul]

private theorem hasDerivAt_halfPlaneReflect_tangent {f d : ℝ × ℝ → ℝ}
    (hd : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ S : ℝ, HasDerivAt (fun s => f (T, s)) (d (T, S)) S)
    (T S : ℝ) :
    HasDerivAt (fun s => halfPlaneReflect 3 (-2) f (T, s))
      (halfPlaneReflect 3 (-2) d (T, S)) S := by
  by_cases hT : 0 ≤ T
  · simpa only [halfPlaneReflect, ite_eq_left hT] using hd hT S
  · have h1 := (hd (show 0 ≤ -T by linarith) S).const_mul (3 : ℝ)
    have h2 := (hd (show 0 ≤ -2 * T by linarith) S).const_mul (-2 : ℝ)
    rw [hasDerivAt_iff_isLittleO]
    simpa only [halfPlaneReflect, ite_eq_right hT, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
      using (h1.add h2).isLittleO

private theorem hasDerivAt_halfPlaneReflect_inward {f d : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f closedPhysicalHalfPlane) (hdc : ContinuousOn d closedPhysicalHalfPlane)
    (hd : ∀ ⦃T : ℝ⦄, 0 < T → ∀ S : ℝ, HasDerivAt (fun t => f (t, S)) (d (T, S)) T)
    (T S : ℝ) :
    HasDerivAt (fun t => halfPlaneReflect 3 (-2) f (t, S))
      (halfPlaneReflect (-3) 4 d (T, S)) T := by
  have hD (T : ℝ) (hT : T ≠ 0) :
      HasDerivAt (fun t => halfPlaneReflect 3 (-2) f (t, S))
        (halfPlaneReflect (-3) 4 d (T, S)) T := by
    rcases hT.lt_or_gt with hn | hp
    · have h1 := ((hd (show 0 < -T by linarith) S).comp T
        (hasDerivAt_id T).neg).const_mul (3 : ℝ)
      have h2 := ((hd (show 0 < -2 * T by linarith) S).comp T
        ((hasDerivAt_id T).const_mul (-2 : ℝ))).const_mul (-2 : ℝ)
      have hneg : ¬0 ≤ T := not_le_of_gt hn
      have hdiff : HasDerivAt (fun y => 3 * f (-y, S) + (-2) * f (-2 * y, S))
          ((-3) * d (-T, S) + 4 * d (-2 * T, S)) T := by
        have hEq : 3 * (d (-T, S) * -1) + (-2) * (d (-2 * T, S) * (-2 * 1)) =
            (-3) * d (-T, S) + 4 * d (-2 * T, S) := by ring
        have h := (h1.add h2).isLittleO
        rw [hEq] at h
        rw [hasDerivAt_iff_isLittleO]
        simpa only [Pi.add_apply, Function.comp_def, id_eq, smul_eq_mul] using h
      change HasDerivAt _ (halfPlaneReflect (-3) 4 d (T, S)) T
      rw [halfPlaneReflect, ite_eq_right hneg]
      apply hdiff.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hn] with y hy
      have hy' : y < 0 := hy
      simp [halfPlaneReflect, not_le_of_gt hy']
    · rw [halfPlaneReflect, ite_eq_left hp.le]
      apply (hd hp S).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hp] with y hy
      have hy' : 0 < y := hy
      simp [halfPlaneReflect, le_of_lt hy']
  by_cases hT : T = 0
  · subst T
    apply hasDerivAt_of_hasDerivAt_of_ne hD
    · exact ((continuous_halfPlaneReflect (by norm_num : (3 : ℝ) + -2 = 1) hf).comp
        (continuous_id.prodMk continuous_const)).continuousAt
    · exact ((continuous_halfPlaneReflect (by norm_num : (-3 : ℝ) + 4 = 1) hdc).comp
        (continuous_id.prodMk continuous_const)).continuousAt
  · exact hD T hT

/-- Extension across the normal face by reflection at two scales. The
coefficients preserve both the value and the normal first derivative. -/
theorem contDiff_one_halfPlaneReflect {f dN dS : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f closedPhysicalHalfPlane)
    (hN : ContinuousOn dN closedPhysicalHalfPlane)
    (hS : ContinuousOn dS closedPhysicalHalfPlane)
    (hdN : ∀ ⦃T : ℝ⦄, 0 < T → ∀ S : ℝ, HasDerivAt (fun t => f (t, S)) (dN (T, S)) T)
    (hdS : ∀ ⦃T : ℝ⦄, 0 ≤ T → ∀ S : ℝ, HasDerivAt (fun s => f (T, s)) (dS (T, S)) S) :
    let F := halfPlaneReflect 3 (-2) f
    let D := fun q => (ContinuousLinearMap.toSpanSingleton ℝ (halfPlaneReflect (-3) 4 dN q)).coprod
      (ContinuousLinearMap.toSpanSingleton ℝ (halfPlaneReflect 3 (-2) dS q))
    ContDiff ℝ 1 F ∧ ∀ q, HasFDerivAt F (D q) q := by
  intro F D
  let N := halfPlaneReflect (-3) 4 dN
  let S := halfPlaneReflect 3 (-2) dS
  have hNc := continuous_halfPlaneReflect (by norm_num : (-3 : ℝ) + 4 = 1) hN
  have hSc := continuous_halfPlaneReflect (by norm_num : (3 : ℝ) + -2 = 1) hS
  have hIso := (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous
  have hF (q : ℝ × ℝ) : HasFDerivAt F (D q) q := by
    have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := q)
      (f := fun x y => F (x, y)) (f₁ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (N (x, y)))
      (f₂ := fun x y => ContinuousLinearMap.toSpanSingleton ℝ (S (x, y)))
      (Eventually.of_forall fun v => (hasDerivAt_halfPlaneReflect_inward hf hN hdN v.1 v.2).hasFDerivAt)
      (Eventually.of_forall fun v => (hasDerivAt_halfPlaneReflect_tangent hdS v.1 v.2).hasFDerivAt)
      ((hIso.comp hNc).continuousAt) ((hIso.comp hSc).continuousAt)
    exact h.hasFDerivAt
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨D, ?_, hF⟩, hF⟩
  have h1 : Continuous (fun q : ℝ × ℝ =>
      (ContinuousLinearMap.toSpanSingleton ℝ (N q)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) :=
    (hIso.comp hNc).clm_comp continuous_const
  have h2 : Continuous (fun q : ℝ × ℝ =>
      (ContinuousLinearMap.toSpanSingleton ℝ (S q)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    (hIso.comp hSc).clm_comp continuous_const
  exact h1.add h2

/-- Compact C¹ extension of the real part of the physical primal trial. -/
def halfPlaneRealPrimalTrial (a b c : ℝ) (g : ℝ → ℂ) (R : ℝ) (q : ℝ × ℝ) : ℝ :=
  halfPlaneReflect 3 (-2) (fun z => (halfPlaneCutoffExtension a b c g R z.2 z.1).re) q

theorem halfPlaneRealPrimalTrial_contDiff_gradient {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (R : ℝ) :
    ContDiff ℝ 1 (halfPlaneRealPrimalTrial a b c g R) ∧
      ∀ q ∈ closedPhysicalHalfPlane, halfPlaneRealGradient (halfPlaneRealPrimalTrial a b c g R) q =
        ((halfPlaneCutoffDerivativeTrace a b c g R false q).re,
          (halfPlaneCutoffDerivativeTrace a b c g R true q).re) := by
  let f := fun z : ℝ × ℝ => (halfPlaneCutoffExtension a b c g R z.2 z.1).re
  let dN := fun z : ℝ × ℝ => (halfPlaneCutoffDerivativeTrace a b c g R false z).re
  let dS := fun z : ℝ × ℝ => (halfPlaneCutoffDerivativeTrace a b c g R true z).re
  have hf : ContinuousOn f closedPhysicalHalfPlane :=
    Complex.continuous_re.comp_continuousOn (continuousOn_halfPlaneCutoffExtension hc hg R)
  have hN : ContinuousOn dN closedPhysicalHalfPlane :=
    Complex.continuous_re.comp_continuousOn (continuousOn_halfPlaneCutoffDerivativeTrace hc hg hgS hgT R false)
  have hS : ContinuousOn dS closedPhysicalHalfPlane :=
    Complex.continuous_re.comp_continuousOn (continuousOn_halfPlaneCutoffDerivativeTrace hc hg hgS hgT R true)
  have hdN ⦃T : ℝ⦄ (hT : 0 < T) (S : ℝ) : HasDerivAt (fun t => f (t, S)) (dN (T, S)) T := by
    have h := hasDerivAt_halfPlaneCutoffExtension_inward hc hg hgT R S hT
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt T h
    simpa only [f, dN, halfPlaneCutoffDerivativeTrace, Bool.false_eq_true, ite_false, Function.comp_def,
      Complex.reCLM_apply] using h'
  have hdS ⦃T : ℝ⦄ (hT : 0 ≤ T) (S : ℝ) : HasDerivAt (fun s => f (T, s)) (dS (T, S)) S := by
    have h := hasDerivAt_halfPlaneCutoffExtension_tangent (a := a) (b := b) hc hg hgS R S hT
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt S h
    simpa only [f, dS, halfPlaneCutoffDerivativeTrace, ite_true, Function.comp_def,
      Complex.reCLM_apply] using h'
  obtain ⟨hC, hD⟩ := contDiff_one_halfPlaneReflect hf hN hS hdN hdS
  refine ⟨hC, ?_⟩
  intro q hq
  have hq' : 0 ≤ q.1 := hq
  have h := (hD q).fderiv
  change fderiv ℝ (halfPlaneRealPrimalTrial a b c g R) q = _ at h
  rw [halfPlaneRealGradient, h]
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply,
    halfPlaneReflect, ite_eq_left hq', one_smul, zero_smul, zero_add, add_zero, dN, dS]

theorem halfPlaneRealPrimalTrial_hasCompactSupport {R : ℝ} (hR : 0 < R)
    (a b c : ℝ) (g : ℝ → ℂ) : HasCompactSupport (halfPlaneRealPrimalTrial a b c g R) := by
  have hcompact := (isCompact_Icc (a := -(2 * R)) (b := 2 * R)).prod
    (isCompact_Icc (a := -(2 * R)) (b := 2 * R))
  refine HasCompactSupport.intro hcompact (fun q hq => ?_)
  have hout : 2 * R ≤ |q.1| ∨ 2 * R ≤ |q.2| := by
    by_contra! h
    rcases h with ⟨hT, hS⟩
    rw [abs_lt] at hT hS
    exact hq ⟨⟨hT.1.le, hT.2.le⟩, ⟨hS.1.le, hS.2.le⟩⟩
  have hzero {z : ℝ × ℝ} (hz : 2 * R ≤ |z.1| ∨ 2 * R ≤ |z.2|) :
      halfPlaneCutoffExtension a b c g R z.2 z.1 = 0 := by
    change (halfPlaneCutoff R (z.1, z.2) : ℂ) * halfPlaneExtension a b c g z.2 z.1 = 0
    rw [halfPlaneCutoff_eq_zero hR hz, Complex.ofReal_zero, zero_mul]
  have h1 : halfPlaneCutoffExtension a b c g R q.2 (-q.1) = 0 :=
    hzero (z := (-q.1, q.2)) (by simpa only [abs_neg] using hout)
  have h2 : halfPlaneCutoffExtension a b c g R q.2 (-2 * q.1) = 0 := by
    apply hzero (z := (-2 * q.1, q.2))
    rcases hout with hqT | hqS
    · left
      change 2 * R ≤ |-2 * q.1|
      rw [abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)]
      linarith [abs_nonneg q.1]
    · exact Or.inr hqS
  unfold halfPlaneRealPrimalTrial halfPlaneReflect
  split
  · simp only [hzero hout, Complex.zero_re]
  · simp only [h1, h2, Complex.zero_re, mul_zero, add_zero]

theorem halfPlaneRealPrimalTrial_hasTrace {R : ℝ} (hR : 0 < R) (a b c : ℝ)
    (η : SchwartzMap ℝ ℂ) (hη : ∀ S, R < |S| → η S = 0) (S : ℝ) :
    halfPlaneRealPrimalTrial a b c (angularSchwartzFourier η) R (0, S) = (η S).re := by
  change halfPlaneReflect 3 (-2) _ (0, S) = _
  simp only [halfPlaneReflect, le_refl, ite_true]
  rw [halfPlaneCutoffExtension_at_zero_of_support hR a b c η hη]

theorem halfPlaneRealPrimalDensity_re_le_completion {a b c : ℝ} (hc : 0 < c)
    (hd : 0 ≤ a * c - b ^ 2) (N S : ℂ) :
    halfPlaneRealPrimalDensity a b c (N.re, S.re) ≤
      ‖((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) * S‖ ^ (2 : ℕ) +
        ‖(Real.sqrt c : ℂ) * (N + ((b / c : ℝ) : ℂ) * S)‖ ^ (2 : ℕ) := by
  let x := ((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) * S
  let y := (Real.sqrt c : ℂ) * (N + ((b / c : ℝ) : ℂ) * S)
  have hx : x.re ^ 2 ≤ ‖x‖ ^ (2 : ℕ) := by linarith [Complex.sq_norm_sub_sq_re x, sq_nonneg x.im]
  have hy : y.re ^ 2 ≤ ‖y‖ ^ (2 : ℕ) := by linarith [Complex.sq_norm_sub_sq_re y, sq_nonneg y.im]
  have heq : halfPlaneRealPrimalDensity a b c (N.re, S.re) = x.re ^ 2 + y.re ^ 2 := by
    dsimp only [halfPlaneRealPrimalDensity, x, y]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, mul_pow, div_pow, Real.sq_sqrt hc.le, halfPlaneDetFactor, Real.sq_sqrt hd]
    field_simp
    ring
  rw [heq]
  exact add_le_add hx hy

theorem integrable_halfPlaneRealPrimal_trial_density {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (a b c : ℝ) :
    Integrable (fun q => halfPlaneRealPrimalDensity a b c (halfPlaneRealGradient φ q)) halfPlaneMeasure := by
  have hcF := hφ.continuous_fderiv one_ne_zero
  have hc : Continuous (fun q => halfPlaneRealPrimalDensity a b c (halfPlaneRealGradient φ q)) := by
    have hN := hcF.clm_apply (continuous_const (y := ((1, 0) : ℝ × ℝ)))
    have hS := hcF.clm_apply (continuous_const (y := ((0, 1) : ℝ × ℝ)))
    unfold halfPlaneRealPrimalDensity halfPlaneRealGradient
    dsimp only
    fun_prop
  have hs : HasCompactSupport (fun q => halfPlaneRealPrimalDensity a b c (halfPlaneRealGradient φ q)) := by
    apply HasCompactSupport.intro hφc
    intro q hq
    simp [halfPlaneRealPrimalDensity, halfPlaneRealGradient, fderiv_of_notMem_tsupport ℝ hq]
  have hμ : halfPlaneMeasure = (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ univ) := by
    rw [halfPlaneMeasure, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  rw [hμ]
  exact (hc.integrable_of_hasCompactSupport hs).integrableOn

theorem halfPlaneRealPrimalTrial_energy_le {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (η : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 0 < R) :
    let g := angularSchwartzFourier η
    let φ := halfPlaneRealPrimalTrial a b c g R
    (∫ q, halfPlaneRealPrimalDensity a b c (halfPlaneRealGradient φ q) ∂halfPlaneMeasure) ≤
      ∫ q : ℝ × ℝ, ‖halfPlaneCutoffCompletedDerivative a b c g R true q.2 q.1‖ ^ (2 : ℕ) +
        ‖halfPlaneCutoffCompletedDerivative a b c g R false q.2 q.1‖ ^ (2 : ℕ) ∂halfPlaneMeasure := by
  intro g φ
  have hgS := schwartz_moment_tangent g
  have hgT := schwartz_moment_inward (a := a) (b := b) hc g
  have hφ := halfPlaneRealPrimalTrial_contDiff_gradient hc g.integrable hgS hgT R
  have hφi := integrable_halfPlaneRealPrimal_trial_density hφ.1
    (halfPlaneRealPrimalTrial_hasCompactSupport hR a b c g) a b c
  have hV (t : Bool) := (halfPlaneCutoffCompletedDerivative_energy_tendsto
    hc hd g.continuous.measurable g.integrable (g.memLp 2 _) hgS hgT
    (schwartz_angularEnergy_integrable g) t).1 R hR
  have hI {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 halfPlaneMeasure) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  apply integral_mono_ae hφi ((hI (hV true)).add (hI (hV false)))
  have hpos : ∀ᵐ q ∂halfPlaneMeasure, q.1 ∈ Ioi (0 : ℝ) := by
    change ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), q.1 ∈ Ioi (0 : ℝ)
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => Eventually.of_forall fun _ => h)
  filter_upwards [hpos] with q hq
  have hq' : 0 < q.1 := hq
  change halfPlaneRealPrimalDensity a b c (halfPlaneRealGradient (halfPlaneRealPrimalTrial a b c g R) q) ≤ _
  rw [hφ.2 q (show q ∈ closedPhysicalHalfPlane from hq'.le),
    halfPlaneCutoffDerivativeTrace_inward_eq hc g.integrable hgT R hq',
    halfPlaneCutoffDerivativeTrace_tangent_eq hc g.integrable hgS R
      (show q ∈ closedPhysicalHalfPlane from hq'.le)]
  exact halfPlaneRealPrimalDensity_re_le_completion hc hd.le _ _

/-- An explicit compactly supported C¹ real upper trial with the prescribed
boundary and energy arbitrarily close to the determinant-weighted value. -/
theorem halfPlane_compact_primal_upper {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (η : SchwartzMap ℝ ℂ)
    {R₀ : ℝ} (hη : ∀ S, R₀ < |S| → η S = 0) {ε : ℝ} (hε : 0 < ε) :
    let g := angularSchwartzFourier η
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧
      (∀ S, φ (0, S) = (η S).re) ∧
      (∫ q, halfPlaneRealPrimalDensity a b c (halfPlaneRealGradient φ q) ∂halfPlaneMeasure) <
        halfPlaneDetFactor a b c * (∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ)) + ε := by
  intro g
  have hgS := schwartz_moment_tangent g
  have hgT := schwartz_moment_inward (a := a) (b := b) hc g
  have ht := halfPlaneCutoffExtension_energy_tendsto hc hd g.continuous.measurable g.integrable
    (g.memLp 2 _) hgS hgT (schwartz_angularEnergy_integrable g)
  obtain ⟨R, hR, hE⟩ := ((eventually_gt_atTop (max 0 R₀)).and
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))).exists
  have hR' : 0 < R := (le_max_left _ _).trans_lt hR
  have htrace (S : ℝ) (hS : R < |S|) : η S = 0 :=
    hη S ((le_max_right _ _).trans_lt (hR.trans hS))
  refine ⟨halfPlaneRealPrimalTrial a b c g R,
    (halfPlaneRealPrimalTrial_contDiff_gradient hc g.integrable hgS hgT R).1,
    halfPlaneRealPrimalTrial_hasCompactSupport hR' a b c g,
    halfPlaneRealPrimalTrial_hasTrace hR' a b c η htrace,
    (halfPlaneRealPrimalTrial_energy_le hc hd η hR').trans_lt hE⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiff_one_halfPlaneReflect

#print axioms PLaplaceGenus.halfPlaneRealPrimalTrial_contDiff_gradient
#print axioms PLaplaceGenus.halfPlaneRealPrimalTrial_hasCompactSupport

#print axioms PLaplaceGenus.halfPlane_compact_primal_upper
