import HalfSpaceLift
import NormalTraceLimit
import ExtensionPairing
import ExtensionValue
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.IntegrationByParts

open Function MeasureTheory Set Filter Topology TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace ContDiff

namespace PLaplaceGenus

private abbrev Plane := WithLp 2 (ℝ × ℝ)

private theorem compactSupport_separated {a ψ : ℝ → ℝ}
    (ha : HasCompactSupport a) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun x : Plane => a x.fst * ψ x.snd) := by
  refine HasCompactSupport.intro ((WithLp.homeomorphProd 2 ℝ ℝ).isCompact_preimage.2
    (ha.isCompact.prod hψ.isCompact)) fun x hx => ?_
  simp only [mem_preimage, mem_prod, not_and_or] at hx
  rcases hx with hx | hx
  · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)

private theorem contDiff_separated {a ψ : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (fun x : Plane => a x.fst * ψ x.snd) :=
  (ha.comp (contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff)).mul
    (hψ.comp (contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff))

private theorem fderiv_separated_normal {a ψ : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 1 ψ)
    (x : Plane) :
    fderiv ℝ (fun q : Plane => a q.fst * ψ q.snd) x (WithLp.toLp 2 (1, 0)) =
      deriv a x.fst * ψ x.snd := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let F := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap
  let S := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap
  have hF : HasFDerivAt (fun q : Plane => q.fst) F x := F.hasFDerivAt
  have hS : HasFDerivAt (fun q : Plane => q.snd) S x := S.hasFDerivAt
  have ha' := (ha.differentiable one_ne_zero x.fst).hasDerivAt.hasFDerivAt.comp x hF
  have hψ' := (hψ.differentiable one_ne_zero x.snd).hasDerivAt.hasFDerivAt.comp x hS
  have hv := (ha'.mul hψ').fderiv
  change fderiv ℝ (fun q : Plane => a q.fst * ψ q.snd) x = _ at hv
  rw [hv]
  change a x.fst * ((0 : ℝ) * deriv ψ x.snd) +
    ψ x.snd * ((1 : ℝ) * deriv a x.fst) = _
  ring

private noncomputable def pairingCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private theorem pairingCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1) : pairingCutoff t = 1 := by
  apply pairingCutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, pairingCutoff] using ht

theorem volume_preserving_normalHalfSpace :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ℝ × ℝ))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume)
      ((volume : Measure Plane).restrict (normalHalfSpace (E := ℝ) 0)) := by
  let H := normalHalfSpace (E := ℝ) 0
  let e := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  have hm : MeasurePreserving e (volume : Measure (ℝ × ℝ)) (volume : Measure Plane) :=
    WithLp.volume_preserving_toLp ℝ ℝ
  have h := hm.restrict_preimage H.isOpen.measurableSet
  have hpre : e ⁻¹' (H : Set Plane) = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext z
    exact ⟨fun hz => ⟨(mem_normalHalfSpace 0 (e z)).1 hz, mem_univ _⟩,
      fun hz => (mem_normalHalfSpace 0 (e z)).2 hz.1⟩
  rw [hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h
  exact h

/-- A continuous limit of the normal slice pairing gives the corresponding
pairing of the Sobolev trace. -/
theorem halfSpaceTrace_pairing_eq_of_continuousAt {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : W1p (volume : Measure Plane) (normalHalfSpace (E := ℝ) 0) p)
    {ψ G : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hG : Measurable G) (hGc : ContinuousAt G 0)
    (hpair : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), G t =
      ∫ y : ℝ, W1p.value u (WithLp.toLp 2 (t, y)) * ψ y) :
    (∫ y : ℝ, W1p.halfSpaceTrace hp 0 u y * ψ y) = G 0 := by
  let H := normalHalfSpace (E := ℝ) 0
  let ν : Measure Plane := volume.restrict H
  let v : Plane := WithLp.toLp 2 (1, 0)
  let χ : ℝ → ℝ := boundaryLiftCutoff
  let a : ℕ → ℝ := fun n => (n : ℝ) + 1
  let b : ℕ → ℝ → ℝ := fun n t => χ (a n * t)
  let k : ℕ → ℝ → ℝ := fun n t => a n * deriv χ (a n * t)
  let A : ℕ → ℝ := fun n => ∫ t in Ioi (0 : ℝ), k n t * G t
  let B : ℕ → ℝ := fun n => ∫ x, (b n x.fst * ψ x.snd * ⟪v, W1p.gradient u x⟫_ℝ) ∂ν
  have ha (n : ℕ) : 1 ≤ a n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hχ : ContDiff ℝ 1 χ := boundaryLiftCutoff.contDiff
  have hχc : HasCompactSupport χ := boundaryLiftCutoff.hasCompactSupport
  have hχ0 : χ 0 = 1 := boundaryLiftCutoff_eq_one (by norm_num)
  have hχvanish (t : ℝ) (ht : 1 ≤ t) : χ t = 0 := by
    apply boundaryLiftCutoff.zero_of_le_dist
    simpa [Real.dist_eq, abs_of_nonneg (zero_le_one.trans ht), boundaryLiftCutoff] using ht
  have hχderivvanish (t : ℝ) (ht : 1 < t) : deriv χ t = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have h' := tsupport_deriv_subset h
    change t ∈ tsupport (boundaryLiftCutoff : ℝ → ℝ) at h'
    rw [boundaryLiftCutoff.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero,
      abs_of_pos (zero_lt_one.trans ht)] at h'
    exact (not_le_of_gt ht) h'
  have hb (n : ℕ) : ContDiff ℝ 1 (b n) :=
    hχ.comp (contDiff_const.mul contDiff_id)
  have hbk (n : ℕ) (t : ℝ) : deriv (b n) t = k n t := by
    have harg := (hasDerivAt_id t).const_mul (a n)
    have h' := ((hχ.differentiable one_ne_zero (a n * t)).hasDerivAt.comp t harg).deriv
    change deriv (b n) t = deriv χ (a n * t) * (a n * 1) at h'
    simpa only [k, mul_one, one_mul, mul_comm (a n)] using h'
  have hbc (n : ℕ) : HasCompactSupport (b n) := by
    change HasCompactSupport (χ ∘ fun t => a n • t)
    exact hχc.comp_smul (ne_of_gt (zero_lt_one.trans_le (ha n)))
  have hc (n : ℕ) : Continuous (k n) := by
    rw [show k n = deriv (b n) from (funext (hbk n)).symm]
    exact (hb n).continuous_deriv_one
  have hkc (n : ℕ) : HasCompactSupport (k n) := by
    rw [show k n = deriv (b n) from (funext (hbk n)).symm]
    exact (hbc n).deriv
  have hLocU : LocallyIntegrable (W1p.value u : Plane → ℝ) ν :=
    (Lp.memLp (W1p.value u)).locallyIntegrable Fact.out
  have hLocD : LocallyIntegrable (fun x => ⟪v, W1p.gradient u x⟫_ℝ) ν := by
    let L := innerSL ℝ v
    have hpgrad : MemLp (W1p.gradient u : Plane → Plane) p ν := Lp.memLp _
    have hm : MemLp (fun x => L (W1p.gradient u x)) p ν :=
      hpgrad.of_le_mul (c := ‖L‖)
        (L.continuous.comp_aestronglyMeasurable hpgrad.aestronglyMeasurable)
        (Eventually.of_forall fun x => L.le_opNorm _)
    exact hm.locallyIntegrable Fact.out
  let e := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  have he : MeasurePreserving e μ ν := volume_preserving_normalHalfSpace
  have hGG (n : ℕ) : A n + B n = -(∫ y : ℝ, W1p.halfSpaceTrace hp 0 u y * ψ y) := by
    let φ : Plane → ℝ := fun x => b n x.fst * ψ x.snd
    have h1 (x : Plane) : fderiv ℝ φ x v = k n x.fst * ψ x.snd := by
      rw [fderiv_separated_normal (hb n) hψ, hbk]
    have h2 (y : ℝ) : φ (WithLp.toLp 2 (0, y)) = ψ y := by simp [φ, b, hχ0]
    have h := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient hp 0 u
      (contDiff_separated (hb n) hψ) (compactSupport_separated (hbc n) hψc) v
    simp only [show (fun x : Plane => b n x.fst * ψ x.snd) = φ from rfl, h1,
      show v.fst = 1 from rfl, one_mul] at h
    have hI₁ : Integrable (fun x : Plane => (k n x.fst * ψ x.snd) * W1p.value u x) ν :=
      hLocU.integrable_smul_left_of_hasCompactSupport
        (((hc n).comp (contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff :
          ContDiff ℝ 1 (fun x : Plane => x.fst)).continuous).mul
          (hψ.continuous.comp (contDiff_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff :
            ContDiff ℝ 1 (fun x : Plane => x.snd)).continuous))
        (compactSupport_separated (hkc n) hψc)
    have hI₂ : Integrable (fun x => φ x * ⟪v, W1p.gradient u x⟫_ℝ) ν :=
      hLocD.integrable_smul_left_of_hasCompactSupport (contDiff_separated (hb n) hψ).continuous
        (compactSupport_separated (hbc n) hψc)
    change (∫ x, ((k n x.fst * ψ x.snd) * W1p.value u x + φ x * ⟪v, W1p.gradient u x⟫_ℝ) ∂ν) =
      -(∫ y : ℝ, W1p.halfSpaceTrace hp 0 u y * φ (WithLp.toLp 2 (0, y))) at h
    rw [integral_add hI₁ hI₂] at h
    simp_rw [h2] at h
    let Q : Plane → ℝ := fun x => (k n x.fst * ψ x.snd) * W1p.value u x
    have hI₁' : Integrable (Q ∘ e) μ := (he.integrable_comp_emb e.measurableEmbedding).2 hI₁
    have hA : A n = ∫ x, Q x ∂ν := by
      calc
        _ = ∫ t in Ioi (0 : ℝ), ∫ y : ℝ, Q (e (t, y)) := by
          apply integral_congr_ae
          filter_upwards [hpair] with t ht
          rw [ht, ← integral_const_mul]
          apply integral_congr_ae
          exact Eventually.of_forall fun y => by
            change k n t * (W1p.value u (WithLp.toLp 2 (t, y)) * ψ y) =
              (k n t * ψ y) * W1p.value u (WithLp.toLp 2 (t, y))
            ring
        _ = ∫ z, Q (e z) ∂μ := (integral_prod _ hI₁').symm
        _ = _ := he.integral_comp' Q
    rw [hA]
    exact h
  have hA : Tendsto A atTop (𝓝 (-(G 0))) := by
    have hki : IntegrableOn (deriv χ) (Ioi (0 : ℝ)) :=
      (hχ.continuous_deriv_one.integrable_of_hasCompactSupport hχc.deriv).integrableOn
    have hnorm := tendsto_setIntegral_rescaled_normal_kernel
      hχ.continuous_deriv_one.measurable hki hχderivvanish hG hGc
    have hmass : (∫ t in Ioi (0 : ℝ), deriv χ t) = -1 :=
      integral_deriv_Ioi_of_zero_after_one hχ hχderivvanish (hχvanish 1 le_rfl) hχ0
    simpa only [hmass, neg_one_mul] using hnorm
  have hB : Tendsto B atTop (𝓝 0) := by
    let g : Plane → ℝ := fun x => pairingCutoff x.fst * ψ x.snd * ⟪v, W1p.gradient u x⟫_ℝ
    have hg : Integrable g ν :=
      hLocD.integrable_smul_left_of_hasCompactSupport
        (contDiff_separated pairingCutoff.contDiff hψ).continuous
        (compactSupport_separated pairingCutoff.hasCompactSupport hψc)
    have hfst : Measurable (fun x : Plane => x.fst) :=
      (contDiff_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff :
        ContDiff ℝ 1 (fun x : Plane => x.fst)).continuous.measurable
    have hae : ∀ᵐ x ∂ν, 0 < x.fst := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) H.isOpen.measurableSet] with x hx
      exact (mem_normalHalfSpace 0 x).1 hx
    have hbound (t : ℝ) : ‖χ t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (boundaryLiftCutoff.nonneg' t)]
      exact boundaryLiftCutoff.le_one
    have hlim := tendsto_integral_rescaled_height_cutoff hχ.continuous.measurable hbound
      (fun t ht => hχvanish t ht.le) hfst hae hg
    apply hlim.congr
    intro n
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    by_cases ht : x.fst ≤ 1
    · have heq := pairingCutoff_eq_one (by rwa [abs_of_pos hx])
      simp [g, b, a, heq, mul_assoc]
    · have harg : 1 ≤ a n * x.fst := by nlinarith [ha n, le_of_not_ge ht]
      simp [g, b, a, show χ (a n * x.fst) = 0 from hχvanish _ harg]
  have hsum : Tendsto (fun n => A n + B n) atTop (𝓝 (-(G 0))) := by
    simpa only [add_zero] using hA.add hB
  have hconst := hsum.congr (fun n => hGG n)
  exact neg_injective (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- The cutoff mollifier agrees with the original boundary data under the
Tau Ceti half-space trace. -/
theorem halfSpaceTrace_eq_of_boundaryMollify {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume)
    (u : W1p (volume : Measure Plane) (normalHalfSpace (E := ℝ) 0) p)
    (hu : W1p.value u =ᵐ[(volume : Measure Plane).restrict (normalHalfSpace (E := ℝ) 0)]
      fun x => boundaryLiftCutoff x.fst * boundaryMollify f x.fst x.snd) :
    W1p.halfSpaceTrace hp 0 u =ᵐ[volume] f := by
  let T := W1p.halfSpaceTrace hp 0 u
  let η : ℝ → ℝ := boundaryLiftCutoff
  let H := normalHalfSpace (E := ℝ) 0
  let e := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  have he : MeasurePreserving e μ ((volume : Measure Plane).restrict H) :=
    volume_preserving_normalHalfSpace
  have hη : Continuous η := boundaryLiftCutoff.continuous
  have hη0 : η 0 = 1 := boundaryLiftCutoff_eq_one (by norm_num)
  have hfl := hf.locallyIntegrable (Fact.out : 1 ≤ p)
  have hTl : LocallyIntegrable (T : ℝ → ℝ) volume := (Lp.memLp T).locallyIntegrable Fact.out
  have hfund (ψ : ℝ → ℝ) (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hψc : HasCompactSupport ψ) :
      (∫ y, ψ y • (T y - f y)) = 0 := by
    let G : ℝ → ℝ := fun t => ∫ y, η t * boundaryMollify f t y * ψ y
    let J : ℝ → ℝ := fun t => ∫ y, boundaryMollify f t y * ψ y
    have hGJ (t : ℝ) : G t = η t * J t := by
      dsimp [G, J]
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    have hJ0 : J 0 = ∫ y, f y * ψ y := by simp [J, boundaryMollify_zero]
    have hG0 : G 0 = ∫ y, f y * ψ y := by rw [hGJ, hη0, one_mul, hJ0]
    have hJ : ContinuousAt J 0 := by
      rw [ContinuousAt, hJ0]
      exact tendsto_boundaryMollify_integral_mul hmf hfl hψ.continuous hψc
    have hGc : ContinuousAt G 0 := by
      simp_rw [show G = fun t => η t * J t from funext hGJ]
      exact hη.continuousAt.mul hJ
    have hmF : Measurable (fun z : ℝ × ℝ => η z.1 * boundaryMollify f z.1 z.2 * ψ z.2) :=
      ((hη.measurable.comp measurable_fst).mul (measurable_boundaryMollify hmf)).mul
        (hψ.continuous.measurable.comp measurable_snd)
    have hmG : Measurable G := hmF.stronglyMeasurable.integral_prod_right'.measurable
    have hcomp : ∀ᵐ z ∂μ, W1p.value u (e z) = η z.1 * boundaryMollify f z.1 z.2 :=
      he.quasiMeasurePreserving.ae hu
    have hcomp' := Measure.ae_ae_of_ae_prod hcomp
    have hpair : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), G t =
        ∫ y : ℝ, W1p.value u (WithLp.toLp 2 (t, y)) * ψ y := by
      filter_upwards [hcomp'] with t ht
      apply integral_congr_ae
      filter_upwards [ht] with y hy
      exact congrArg (· * ψ y) hy.symm
    have heq := halfSpaceTrace_pairing_eq_of_continuousAt hp u (hψ.of_le (by simp))
      hψc hmG hGc hpair
    rw [hG0] at heq
    have hiT := hTl.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have hif := hfl.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    simp_rw [smul_sub]
    rw [integral_sub hiT hif, sub_eq_zero]
    simpa only [smul_eq_mul, mul_comm (ψ _)] using heq
  filter_upwards [ae_eq_zero_of_integral_contDiff_smul_eq_zero (hTl.sub hfl) hfund] with y hy
  exact sub_eq_zero.1 hy

/-- Fractional boundary data are attained by the half-space trace. -/
theorem exists_halfSpace_fractional_lift_with_trace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) {f : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume)
    (hfin : boundaryDifferenceIntegral p.toReal f < ⊤) :
    ∃ u : W1p (volume : Measure Plane) (normalHalfSpace (E := ℝ) 0) p,
      (W1p.value u =ᵐ[(volume : Measure Plane).restrict (normalHalfSpace (E := ℝ) 0)]
        fun x => boundaryLiftCutoff x.fst * boundaryMollify f x.fst x.snd) ∧
      (W1p.halfSpaceTrace hpTop 0 u =ᵐ[volume] f) := by
  obtain ⟨u, hu⟩ := exists_halfSpace_fractional_lift hp hpTop hmf hf hfin
  exact ⟨u, hu, halfSpaceTrace_eq_of_boundaryMollify hpTop hmf hf u hu⟩

#print axioms PLaplaceGenus.exists_halfSpace_fractional_lift_with_trace

end PLaplaceGenus
