module

public import WeakChartDivergenceCurl
public import WeakFluxSobolevTests
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Distributions ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

set_option maxHeartbeats 4000000 in
/-- A W¹² cutoff can multiply a divergence-free L² field in the
weak divergence equation. The forcing is the gradient of the
cutoff paired with the original field. -/
theorem ae_weakDivergence_sobolev_cutoff_of_flux_tests
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {J : E → E} (hJ : MemLp J 2 (μ.restrict (Ω : Set E))) (χ : W1p μ Ω 2)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂μ = 0)
    {DJ : E → E →L[ℝ] E}
    (hDJ : HasWeakFDerivOn μ Ω (fun x => W1p.value χ x • J x) DJ) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E),
      (∑ i, ⟪e i, DJ x (e i)⟫_ℝ) = ⟪J x, W1p.gradient χ x⟫_ℝ := by
  let ν := μ.restrict (Ω : Set E)
  let F := fun x => ⟪J x, W1p.gradient χ x⟫_ℝ
  let _ : (2 : ℝ≥0∞).HolderConjugate 2 := ⟨by norm_num [ENNReal.inv_two_add_inv_two]⟩
  have hF : Integrable F ν :=
    memLp_one_iff_integrable.1 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 hJ (Lp.memLp _))
  refine ae_weakDivergence_eq_forcing_of_flux_tests e hDJ (IntegrableOn.locallyIntegrableOn hF) ?_
  intro φ
  have hφ₁ : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  obtain ⟨M, hM, hφM, hgM⟩ := hφ₁.exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  let u := W1p.contDiffSMul (φ : E → ℝ) φ.contDiff hM (fun x _ => hφM x) (fun x _ => hgM x) χ
  have hu : u ∈ w1p0Submodule μ Ω 2 := by
    apply W1p.mem_w1p0Submodule_of_isCompact (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top φ.hasCompactSupport φ.tsupport_subset
    filter_upwards [W1p.value_contDiffSMul_ae (mu := μ) φ.contDiff hM
      (fun x _ => hφM x) (fun x _ => hgM x) χ] with x hx hxS
    rw [show W1p.value u x = _ from hx, image_eq_zero_of_notMem_tsupport hxS, zero_smul]
  have hGrad (x : E) (v : E) : ⟪v, ∇ (φ : E → ℝ) x⟫_ℝ = fderiv ℝ (φ : E → ℝ) x v := by
    rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
  have h0 := integral_inner_weakFlux_gradient_eq_zero_of_mem_w1p0 hJ
    (fun ψ => by
      have hGrad' (x : E) : ⟪J x, ∇ (ψ : E → ℝ) x⟫_ℝ = fderiv ℝ (ψ : E → ℝ) x (J x) := by
        rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      simp_rw [hGrad']
      exact hweak ψ) hu
  let χv := (W1p.value χ : E → ℝ)
  let I := fun x => χv x * fderiv ℝ (φ : E → ℝ) x (J x)
  let G := fun x => (φ : E → ℝ) x * F x
  have hSum : (fun x => ⟪J x, W1p.gradient u x⟫_ℝ) =ᵐ[ν] fun x => I x + G x := by
    filter_upwards [W1p.gradient_contDiffSMul_ae (mu := μ) φ.contDiff hM
      (fun x _ => hφM x) (fun x _ => hgM x) χ] with x hx
    rw [show W1p.gradient u x = _ from hx, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hGrad]
    exact add_comm _ _
  have hGi : Integrable G ν := by
    refine (hF.norm.const_mul M).mono'
      (φ.continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    change ‖(φ : E → ℝ) x * F x‖ ≤ M * ‖F x‖
    rw [norm_mul, Real.norm_eq_abs (φ x)]
    exact mul_le_mul_of_nonneg_right (hφM x) (norm_nonneg _)
  have hSi : Integrable (fun x => I x + G x) ν :=
    (memLp_one_iff_integrable.1 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1
      hJ (Lp.memLp (W1p.gradient u)))).congr hSum
  have hIi : Integrable I ν :=
    (hSi.sub hGi).congr (Eventually.of_forall fun x => add_sub_cancel_right (I x) (G x))
  have hZ : (∫ x, I x ∂ν) + (∫ x, G x ∂ν) = 0 := by
    have h := (integral_congr_ae hSum).symm.trans h0
    rw [integral_add hIi hGi] at h
    exact h
  have hVan : ∀ x ∉ (Ω : Set E), G x = 0 := fun x hx => by
    change φ x * F x = 0
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), zero_mul]
  simp only [map_smul, smul_eq_mul]
  exact (eq_neg_of_add_eq_zero_left (by rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero hVan]))

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_weakDivergence_sobolev_cutoff_of_flux_tests
