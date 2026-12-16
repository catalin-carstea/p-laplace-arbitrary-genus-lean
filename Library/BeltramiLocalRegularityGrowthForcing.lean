module

public import BeltramiCompactRegularity
public import PlanarCriticalSobolevIntegrability
import BeurlingNearTwo
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.CompactSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

private theorem memLp_bounded_mul
    {p : ℝ≥0∞} {μ : Measure ℂ} {f g : ℂ → ℂ} (hf : MemLp f p μ)
    (hg : AEStronglyMeasurable g μ) {K : ℝ} (hK : 0 ≤ K)
    (hgb : ∀ᵐ z ∂μ, ‖g z‖ ≤ K) :
    MemLp (fun z => g z * f z) p μ := by
  refine (hf.const_smul K).of_le (hg.mul hf.aestronglyMeasurable) ?_
  filter_upwards [hgb] with z hz
  change ‖g z * f z‖ ≤ ‖K • f z‖
  rw [norm_mul, norm_smul, Real.norm_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

private theorem memLp_continuous_bounded_mul
    {p : ℝ≥0∞} {μ : Measure ℂ} {f g : ℂ → ℂ} (hf : MemLp f p μ)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    MemLp (fun z => g z * f z) p μ := by
  obtain ⟨K, hK⟩ := hgs.exists_bound_of_continuous hgc
  exact memLp_bounded_mul hf hgc.aestronglyMeasurable
    ((norm_nonneg (g 0)).trans (hK 0)) (Eventually.of_forall hK)

private theorem smooth_real_cutoff_wirtinger_product
    (ψ : ℂ → ℝ) (u a b : ℂ) (z : ℂ) :
    let φ : ℂ → ℂ := fun x => ψ x
    ψ z • wirtingerPartsCLM a b + (fderiv ℝ ψ z).smulRight u =
      wirtingerPartsCLM (φ z * a + wirtingerDeriv φ z 1 * u)
        (φ z * b + conjWirtingerDeriv φ z 1 * u) := by
  intro φ
  have hφ : fderiv ℝ φ z = Complex.ofRealCLM.comp (fderiv ℝ ψ z) := by
    by_cases hψ : DifferentiableAt ℝ ψ z
    · exact ((Complex.ofRealCLM.hasFDerivAt (x := ψ z)).comp z hψ.hasFDerivAt).fderiv
    · have hφ' : ¬ DifferentiableAt ℝ φ z := by
        intro h
        exact hψ (Complex.reCLM.differentiableAt.comp z h)
      rw [fderiv_zero_of_not_differentiableAt hφ', fderiv_zero_of_not_differentiableAt hψ]
      simp
  have hread := fderiv_eq_wirtingerPartsCLM φ z
  rw [hφ] at hread
  ext w
  have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hread
  change ((fderiv ℝ ψ z) w : ℂ) = wirtingerPartsCLM _ _ w at h
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Complex.real_smul, wirtingerPartsCLM_apply,
    smul_eq_mul] at h ⊢
  change (ψ z : ℂ) * _ + _ = _
  rw [h]
  ring

set_option maxHeartbeats 8000000 in
/-- A lower term of size at most a constant times `1 + ‖f‖` permits the
same local near-two regularity as a bounded coefficient times the field.
The compact cutoff used in the Beurling equation supplies integrability of
the constant part of the forcing. -/
theorem exists_local_continuous_of_weakBeltrami_with_growth_forcing
    {Ω : Opens ℂ} {f a b m j : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hKΩ : closedBall c R ⊆ Ω)
    (hf : MemWkpLoc 2 Ω 1 f) (hb : MemLpLoc 2 Ω b)
    (hD : HasWeakFDerivOn CMeasure Ω f (fun z => wirtingerPartsCLM (a z) (b z)))
    {κ : ℝ≥0} (hκ : κ < 1) {A : ℝ}
    (hm : AEStronglyMeasurable m ((CMeasure).restrict Ω))
    (hj : AEStronglyMeasurable j ((CMeasure).restrict Ω))
    (hmb : ∀ᵐ z ∂(CMeasure).restrict Ω, ‖m z‖ ≤ κ)
    (hjb : ∀ᵐ z ∂(CMeasure).restrict Ω, ‖j z‖ ≤ A * (1 + ‖f z‖))
    (he : ∀ᵐ z ∂(CMeasure).restrict Ω, b z = m z * a z + j z) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ (∞ : ℝ≥0∞) ∧ ∃ S : ℂ → ℂ, Continuous S ∧
      f =ᵐ[(CMeasure).restrict (ball c (R / 2))] S ∧
      MemWkpLoc p (ball c (R / 2)) 1 f := by
  obtain ⟨p, hp, hpt, hnorm⟩ := exists_beurlingLp_norm_lt_for_ellipticity κ hκ
  let _ : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  let K := closedBall c R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKm := hK.measurableSet
  let ν := (CMeasure).restrict K
  let χ : ContDiffBump c := ⟨R / 2, R, by linarith, by linarith⟩
  let ψ : ℂ → ℝ := χ
  let φ : ℂ → ℂ := fun z => ψ z
  let α := fun z => wirtingerDeriv φ z 1
  let β := fun z => conjWirtingerDeriv φ z 1
  let F := fun z => ψ z • f z
  let d := fun z => φ z * a z + α z * f z
  let e := fun z => φ z * b z + β z * f z
  let q := fun z => φ z * j z + (β z - m z * α z) * f z
  have hψ : ContDiff ℝ ∞ ψ := χ.contDiff
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hψ
  have hsψ : tsupport ψ = K := χ.tsupport_eq
  have hsφ : tsupport φ = K := by
    rw [tsupport, show support φ = support ψ from by ext z; simp [φ]]
    exact hsψ
  have hdφ : Continuous (fderiv ℝ φ) := (hφ.fderiv_right (m := 0) (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))).continuous
  have hαc : Continuous α := by
    unfold α
    simp only [wirtingerDeriv_apply]
    fun_prop
  have hβc : Continuous β := by
    unfold β
    simp only [conjWirtingerDeriv_apply]
    fun_prop
  have hout : ∀ z ∉ K, ψ z = 0 ∧ φ z = 0 ∧ α z = 0 ∧ β z = 0 := by
    intro z hz
    have hψz := image_eq_zero_of_notMem_tsupport (by rwa [hsψ] : z ∉ tsupport ψ)
    have hφz := image_eq_zero_of_notMem_tsupport (by rwa [hsφ] : z ∉ tsupport φ)
    have hDz := fderiv_of_notMem_tsupport ℝ (by rwa [hsφ] : z ∉ tsupport φ)
    exact ⟨hψz, hφz, by simp [α, wirtingerDeriv_apply, hDz],
      by simp [β, conjWirtingerDeriv_apply, hDz]⟩
  have hF0 : ∀ z ∉ K, F z = 0 := fun z hz => by simp [F, (hout z hz).1]
  have ha0 : ∀ z ∉ K, d z = 0 := fun z hz => by simp [d, (hout z hz).2.1, (hout z hz).2.2.1]
  have hb0 : ∀ z ∉ K, e z = 0 := fun z hz => by simp [e, (hout z hz).2.1, (hout z hz).2.2.2]
  have hq0 : ∀ z ∉ K, q z = 0 := fun z hz => by
    rcases hout z hz with ⟨_, hφz, hα, hβ⟩
    simp [q, hφz, hα, hβ]
  have hsupport (g : ℂ → ℂ) (hg : ∀ z ∉ K, g z = 0) : support g ⊆ K :=
    fun z hz => by_contra fun hh => hz (hg z hh)
  have hcompact (g : ℂ → ℂ) (hg : ∀ z ∉ K, g z = 0) : HasCompactSupport g :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal (hsupport g hg) isClosed_closedBall)
  have hD' : HasWeakFDerivOn CMeasure Ω F (fun z => wirtingerPartsCLM (d z) (e z)) :=
    (hD.contDiff_smul hψ).congr_ae_deriv
      (Eventually.of_forall fun z => smooth_real_cutoff_wirtinger_product ψ (f z) (a z) (b z) z)
  have hD0 : ∀ z ∉ K, wirtingerPartsCLM (d z) (e z) = 0 := fun z hz => by
    rw [ha0 z hz, hb0 z hz]
    ext w
    simp
  have hDW := hD'.indicator_of_isCompact hK hKΩ
    (Eventually.of_forall hF0) (Eventually.of_forall hD0)
  have hFW : HasWeakFDerivOn CMeasure Whole F (fun z => wirtingerPartsCLM (d z) (e z)) := by
    apply (hDW.congr_ae (Eventually.of_forall fun z => ?_)).congr_ae_deriv
      (Eventually.of_forall fun z => ?_)
    · by_cases hz : z ∈ (Ω : Set ℂ)
      · simp [hz]
      · exact (indicator_of_notMem hz _).trans (hF0 z (fun hh => hz (hKΩ hh))).symm
    · by_cases hz : z ∈ (Ω : Set ℂ)
      · simp [hz]
      · exact (indicator_of_notMem hz _).trans (hD0 z (fun hh => hz (hKΩ hh))).symm
  have hνΩ : ν ≤ (CMeasure).restrict Ω := Measure.restrict_mono_set _ hKΩ
  have hmk : AEStronglyMeasurable m ν := hm.mono_measure hνΩ
  have hjk : AEStronglyMeasurable j ν := hj.mono_measure hνΩ
  have hφk : HasCompactSupport φ := by rwa [HasCompactSupport, hsφ]
  have hβk : HasCompactSupport β := hcompact _ (fun z hz => (hout z hz).2.2.2)
  have hαk : HasCompactSupport α := hcompact _ (fun z hz => (hout z hz).2.2.1)
  have hfb₂ : MemLp b 2 ν := (memLpLoc_iff.1 hb) K hKΩ hK
  have hff₂ : MemLp f 2 ν := (memLpLoc_iff.1 hf.memLpLoc) K hKΩ hK
  have hfbp : MemLp f p ν := by
    have hfp := MemWkpLoc.memLpLoc_complex_of_two hf p.toNNReal
    rw [ENNReal.coe_toNNReal hpt] at hfp
    exact (memLpLoc_iff.1 hfp) K hKΩ hK
  have he₂ : MemLp e 2 ν :=
    (memLp_continuous_bounded_mul hfb₂ hφ.continuous hφk).add
      (memLp_continuous_bounded_mul hff₂ hβc hβk)
  have hqp : MemLp q p ν := by
    let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    have hOne : MemLp (fun _ : ℂ => (1 : ℝ)) p ν := memLp_const 1
    have hMajor : MemLp (fun z => A * (1 + ‖f z‖)) p ν := (hOne.add hfbp.norm).const_mul A
    have hjp : MemLp j p ν := hMajor.mono' hjk (ae_mono hνΩ hjb)
    have hαf := memLp_continuous_bounded_mul hfbp hαc hαk
    have hmf := memLp_bounded_mul hαf hmk κ.coe_nonneg (ae_mono hνΩ hmb)
    have hSum := ((memLp_continuous_bounded_mul hjp hφ.continuous hφk).add
      (memLp_continuous_bounded_mul hfbp hβc hβk)).sub hmf
    exact hSum.ae_eq (Eventually.of_forall fun z => by dsimp [q]; ring)
  have ind_eq (g : ℂ → ℂ) (hg : ∀ z ∉ K, g z = 0) : K.indicator g = g := by
    funext z
    by_cases hz : z ∈ K
    · simp [hz]
    · exact (indicator_of_notMem hz _).trans (hg z hz).symm
  have he₂' : MemLp e 2 CMeasure := by
    simpa only [ind_eq e hb0] using (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 he₂
  have hqp' : MemLp q p CMeasure := by
    simpa only [ind_eq q hq0] using (memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hqp
  let m₀ := K.indicator m
  have hm₀m : AEStronglyMeasurable m₀ CMeasure := aestronglyMeasurable_indicator_iff hKm |>.2 hmk
  have hm₀b : ∀ᵐ z ∂CMeasure, ‖m₀ z‖ ≤ κ := by
    filter_upwards [(ae_restrict_iff' hKm).1 (ae_mono hνΩ hmb)] with z hz
    by_cases h : z ∈ K
    · simpa only [m₀, indicator_of_mem h] using hz h
    · simp [m₀, h]
  have hmp : MemLp m₀ (∞ : ℝ≥0∞) CMeasure := memLp_top_of_bound hm₀m κ hm₀b
  let m₁ := hmp.toLp m₀
  have hm₁ : ‖m₁‖ ≤ κ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmp.coeFn_toLp, eLpNorm_exponent_top hm₀m]
    exact ENNReal.toReal_le_of_le_ofReal κ.coe_nonneg (eLpNormEssSup_le_of_ae_bound hm₀b)
  have hm₁s : ∀ᵐ z ∂CMeasure, z ∉ K → m₁ z = 0 := by
    filter_upwards [hmp.coeFn_toLp] with z hz hzK
    exact hz.trans (indicator_of_notMem hzK _)
  have hEq : ∀ᵐ z ∂CMeasure, e z = m₁ z * d z + q z := by
    filter_upwards [hmp.coeFn_toLp, (ae_restrict_iff' hKm).1 (ae_mono hνΩ he)] with z hz hze
    by_cases h : z ∈ K
    · rw [show m₁ z = m z from hz.trans (indicator_of_mem h _)]
      dsimp [e, d, q]
      rw [hze h]
      ring
    · rw [hb0 z h, ha0 z h, hq0 z h, mul_zero, add_zero]
  have hm₁c : ‖m₁‖ * ‖beurlingLp (F := ℂ) p
      ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpt‖ < 1 :=
    (mul_le_mul_of_nonneg_right hm₁ (norm_nonneg _)).trans_lt hnorm
  obtain ⟨S, _, _, hS, hFS, hSp, _, _, _, _, _⟩ :=
    exists_continuous_ae_eq_of_compact_weakBeltrami hp hpt m₁
      (hm₁.trans_lt (by exact_mod_cast hκ)) hm₁c (hsupport F hF0) (hsupport e hb0)
      (hsupport q hq0) hm₁s he₂' hqp' hFW hEq
  have hfloc : f =ᵐ[(CMeasure).restrict (ball c (R / 2))] S := by
    filter_upwards [ae_restrict_of_ae hFS,
      ae_restrict_mem (μ := CMeasure) (measurableSet_ball (x := c) (ε := R / 2))] with z hz hzB
    have hχ : ψ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hzB)
    simpa only [F, hχ, one_smul] using hz
  exact ⟨p, hp, hpt, S, hS, hfloc, (hSp.mono (subset_univ _)).congr_ae hfloc.symm⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_local_continuous_of_weakBeltrami_with_growth_forcing
