module

public import MeasurableBeltramiHomeomorph
import BeltramiRectificationConvergence
import WeakWirtingerLimit
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Backport.DLpMisc
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Topology.UniformSpace.HeineCantor

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

/-- Stoilow straightening for a locally (W^{1,2}) continuous weak
solution with measurable coefficient on a bounded planar patch.
The homeomorphism comes from the actual normalized measured-coefficient
solution. The holomorphicity of the pullback is obtained by passing
the exact weak chain rule through smooth normalized inverses. -/
theorem exists_weak_Stoilow_of_bounded_measurable_coefficient
    {U : Opens ℂ} {F μ a : ℂ → ℂ} (hF : ContinuousOn F U)
    (hμ : Measurable μ) {r : ℝ≥0} (hUr : (U : Set ℂ) ⊆ closedBall (0 : ℂ) r)
    {K : ℝ≥0} (hK : K < 1)
    (hμK : ∀ᵐ z ∂(CMeasure).restrict (U : Set ℂ), ‖μ z‖ ≤ (K : ℝ))
    (hD : HasWeakFDerivOn CMeasure U F (fun z => wirtingerPartsCLM (a z) (μ z * a z)))
    (ha : ∀ S : Set ℂ, IsCompact S → S ⊆ U → MemLp a 2 ((CMeasure).restrict S)) :
    ∃ E : ℂ ≃ₜ ℂ, Tendsto (fun z => E z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      DifferentiableOn ℂ (F ∘ E.symm) (E.symm ⁻¹' (U : Set ℂ)) := by
  let ν := (U : Set ℂ).indicator μ
  have hν : Measurable ν := hμ.indicator U.isOpen.measurableSet
  have hνK : ∀ᵐ z ∂CMeasure, ‖ν z‖ ≤ (K : ℝ) := by
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 hμK] with z hz
    by_cases h : z ∈ (U : Set ℂ)
    · rw [show ν z = μ z from indicator_of_mem h _]
      exact hz h
    · rw [show ν z = 0 from indicator_of_notMem h _, norm_zero]
      exact K.coe_nonneg
  have hνTop : MemLp ν (∞ : ℝ≥0∞) CMeasure :=
    memLp_top_of_bound hν.aestronglyMeasurable K hνK
  let m := hνTop.toLp ν
  have hm : ‖m‖ ≤ (K : ℝ) := by
    apply Lp.norm_le_of_ae_bound_top K.coe_nonneg
    filter_upwards [hνTop.coeFn_toLp, hνK] with z hz hzK
    rwa [hz]
  have hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall (0 : ℂ) r → m z = 0 := by
    filter_upwards [hνTop.coeFn_toLp] with z hz hn
    exact hz.trans (indicator_of_notMem (fun h => hn (hUr h)) μ)
  let b := fun z => μ z * a z
  have hb : ∀ᵐ z ∂(CMeasure).restrict (U : Set ℂ), b z = m z * a z := by
    filter_upwards [ae_restrict_of_ae hνTop.coeFn_toLp, ae_restrict_mem (μ := CMeasure) U.isOpen.measurableSet]
      with z hz hin
    rw [show m z = ν z from hz, show ν z = μ z from indicator_of_mem hin _]
  obtain ⟨p, hp, hpt, E, e, μN, A, A₀, B₀, hInf, _, hA₀, _, _, he, hμt, hConv, _, hGrad⟩ :=
    exists_measurable_normalized_Beltrami_homeomorph m K hK hm r hms
  let W := E.symm ⁻¹' (U : Set ℂ)
  have hW : IsOpen W := U.isOpen.preimage E.symm.continuous
  refine ⟨E, hInf, fun y hy => ?_⟩
  obtain ⟨δ, hδ, hBW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hy)
  let T := closedBall y δ
  let V : Opens ℂ := ⟨ball y δ, isOpen_ball⟩
  have hTc : IsCompact T := isCompact_closedBall _ _
  have hVT : (V : Set ℂ) ⊆ T := ball_subset_closedBall
  have hIm : IsCompact (E.symm '' T) := hTc.image E.symm.continuous
  have hImU : E.symm '' T ⊆ (U : Set ℂ) := image_subset_iff.2 hBW
  obtain ⟨ε, hε, hεU⟩ := hIm.exists_cthickening_subset_open U.isOpen hImU
  let S := cthickening ε (E.symm '' T)
  have hS : IsCompact S := hIm.cthickening
  have hPW : MapsTo E.symm T S := fun _ hx => self_subset_cthickening (E.symm '' T) ⟨_, hx, rfl⟩
  obtain ⟨L, hL⟩ := hTc.isBounded.subset_closedBall 0
  have hInv : TendstoUniformlyOn (fun n => ((e n).symm : ℂ → ℂ)) E.symm atTop T :=
    ((hConv L).2).mono hL
  have hMapsT : ∀ᶠ n in atTop, MapsTo (e n).symm T S := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hInv ε hε] with n hn y hy
    exact mem_cthickening_of_dist_le _ (E.symm y) _ _ ⟨y, hy, rfl⟩
      (by rw [dist_comm]; exact (hn y hy).le)
  have hMapsV : ∀ᶠ n in atTop, (e n) ⁻¹' (V : Set ℂ) ⊆ S := by
    filter_upwards [hMapsT] with n hn z hz
    have ht : e n z ∈ T := hVT hz
    exact ((e n).symm_apply_apply z) ▸ hn ht
  have hFUniform := hS.uniformContinuousOn_of_continuous (hF.mono hεU)
  have hG : TendstoUniformlyOn (fun n y => F ((e n).symm y)) (F ∘ E.symm) atTop T :=
    UniformContinuousOn.comp_tendstoUniformlyOn_eventually hMapsT hPW hFUniform hInv
  have hG1 := (hG.mono hVT).tendsto_setLIntegral_enorm_sub (μ := CMeasure)
    ((measure_mono hVT).trans_lt hTc.measure_lt_top).ne
  have hA (n : ℕ) : Continuous (A n) := (he n).2.2.1
  have hμNm (n : ℕ) : Measurable (μN n) := (he n).2.2.2.1
  have hA0 (n : ℕ) (z : ℂ) : A n z ≠ 0 := ((he n).2.2.2.2 z).1
  have hμNK (n : ℕ) (z : ℂ) : ‖μN n z‖ ≤ (K : ℝ) := ((he n).2.2.2.2 z).2.1
  have hDN (n : ℕ) (z : ℂ) :
      HasFDerivAt (e n) (wirtingerPartsCLM (A n z) (μN n z * A n z)) z :=
    ((he n).2.2.2.2 z).2.2
  obtain ⟨C, hC, hAL⟩ := exists_eventually_eLpNorm_two_le_of_tendsto_supercritical hp hpt
    hA hA₀ hGrad hS
  have hErr := tendsto_lintegral_eNorm_beltramiRectificationError V.isOpen.measurableSet hεU
    e hA hA0 hμNm hK hμNK hDN hMapsV (ha S hS hεU) hC hAL m hm hb hμt
  have hWeak : ∀ᶠ n in atTop, HasWeakConjWirtingerDerivOn CMeasure V
      (fun y => F ((e n).symm y)) (beltramiRectificationError (e n) (A n) (μN n) a b) := by
    filter_upwards [hMapsT] with n hn
    have hMap : MapsTo (e n).symm V U := fun _ hz => hεU (hn (hVT hz))
    exact hasWeakConjWirtingerDerivOn_comp_beltrami_inverse (e n) (he n).2.1 hMap (hDN n) (hA0 n)
      (fun z => (hμNK n z).trans_lt (by exact_mod_cast hK)) hD
  have hGc : ContinuousOn (F ∘ E.symm) V :=
    hF.comp E.symm.continuous.continuousOn (hVT.trans hBW)
  have hHol := (hasWeakConjWirtingerDerivOn_zero_of_tendsto_lintegral hGc hWeak hG1 hErr).differentiableOn hGc
  exact (hHol.differentiableAt (ball_mem_nhds y hδ)).differentiableWithinAt

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weak_Stoilow_of_bounded_measurable_coefficient
