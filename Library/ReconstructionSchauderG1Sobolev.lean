import ReconstructionSchauderG1Interp
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Reconstruction, G1: the `H¹` reading of a classical weak solution

For the interior case of G1 we use the interior Schauder estimate of Tau Ceti
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`),
stated for `u ∈ H¹(Ω)` and coefficient matrices. This module provides the dictionary:

* `rsVec`, `rsMat`: covectors as Euclidean vectors and operators as matrices, with the norm
  comparisons between the sup norm on `Fin 2 → ℝ` and the Euclidean norm;
* `rs_exists_w1p`: on an open `Ω` inside the open patch, `w` defines `u ∈ H¹(Ω)` with value `w`
  and gradient `rsVec ∘ g` almost everywhere;
* `rs_energyFormH1_eq`: the weak equation of G1 is Tau Ceti's weak equation
  `∫ ⟨a ∇u, ∇φ⟩ = ∫ ⟨G, ∇φ⟩` with `a = rsMat ∘ a` and `G = -rsVec ∘ f`.
-/

noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace Matrix
open scoped NNReal ContDiff Topology Distributions Gradient InnerProductSpace

namespace PLaplaceGenus

open TauCeti TauCeti.PDE

/-- A covector as a Euclidean vector. -/
abbrev rsVec (ξ : Covector) : ChartPlane := WithLp.toLp 2 ξ

/-- An operator on covectors as a matrix. -/
def rsMat (T : Covector →L[ℝ] Covector) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix' (T : Covector →ₗ[ℝ] Covector)

theorem rsMat_mulVec (T : Covector →L[ℝ] Covector) (ξ : Covector) :
    rsMat T *ᵥ ξ = T ξ := by
  simp [rsMat, LinearMap.toMatrix'_mulVec]

theorem rs_norm_le_norm_vec (ξ : Covector) : ‖ξ‖ ≤ ‖rsVec ξ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simpa using PiLp.norm_apply_le (p := 2) (rsVec ξ) i

theorem rs_norm_vec_le (ξ : Covector) : ‖rsVec ξ‖ ≤ 2 * ‖ξ‖ := by
  rw [EuclideanSpace.norm_eq]
  have h : ∀ i, ‖ξ i‖ ≤ ‖ξ‖ := fun i => norm_le_pi_norm ξ i
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Fin.sum_univ_two]
  have h0 := h 0
  have h1 := h 1
  have hn0 : 0 ≤ ‖ξ 0‖ := norm_nonneg _
  have hn1 : 0 ≤ ‖ξ 1‖ := norm_nonneg _
  change ‖ξ 0‖ ^ 2 + ‖ξ 1‖ ^ 2 ≤ (2 * ‖ξ‖) ^ 2
  nlinarith

theorem rbLin_eq_innerSL (ξ : Covector) : rbLin ξ = innerSL ℝ (rsVec ξ) := rfl

theorem rs_continuous_vec : Continuous rsVec := PiLp.continuous_toLp 2 _

/-- The `H¹(Ω)` reading of `w`. -/
theorem rs_exists_w1p {Ω : Opens ChartPlane} {w : ChartPlane → ℝ} {g : ChartPlane → Covector}
    {M B : ℝ} (hΩ : volume (Ω : Set ChartPlane) ≠ ⊤)
    (hdw : ∀ q ∈ (Ω : Set ChartPlane), DifferentiableAt ℝ w q ∧ chartDifferential w q = g q)
    (hg : ContinuousOn g Ω) (hwM : ∀ q ∈ (Ω : Set ChartPlane), |w q| ≤ M)
    (hgB : ∀ q ∈ (Ω : Set ChartPlane), ‖g q‖ ≤ B) :
    ∃ u : W1p volume Ω 2, W1p.value u =ᵐ[volume.restrict Ω] w ∧
      W1p.gradient u =ᵐ[volume.restrict Ω] fun q => rsVec (g q) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set ChartPlane)) := isFiniteMeasure_restrict.2 hΩ
  have hm := Ω.isOpen.measurableSet
  have hwc : ContinuousOn w Ω := fun q hq => (hdw q hq).1.continuousAt.continuousWithinAt
  have hwL : MemLp w 2 (volume.restrict (Ω : Set ChartPlane)) :=
    MemLp.of_bound (hwc.aestronglyMeasurable hm) M
      ((ae_restrict_iff' hm).2 (Eventually.of_forall fun q hq => by
        rw [Real.norm_eq_abs]; exact hwM q hq))
  have hgL : MemLp (fun q => rsVec (g q)) 2 (volume.restrict (Ω : Set ChartPlane)) :=
    MemLp.of_bound ((rs_continuous_vec.comp_continuousOn hg).aestronglyMeasurable hm) (2 * B)
      ((ae_restrict_iff' hm).2 (Eventually.of_forall fun q hq =>
        (rs_norm_vec_le _).trans (by linarith [hgB q hq])))
  have hfc : ContinuousOn (fderiv ℝ w) Ω :=
    (rbLin.continuous.comp_continuousOn hg).congr fun q hq => by
      simp only [Function.comp_apply]
      rw [rb_fderiv_eq_rbLin, (hdw q hq).2]
  have hder : HasWeakFDerivOn volume Ω w (fderiv ℝ w) :=
    hasWeakFDerivOn_of_differentiableOn (hfc.locallyIntegrableOn hm) fun q hq => (hdw q hq).1
  have hder' : HasWeakFDerivOn volume Ω (hwL.toLp w)
      (fun x => innerSL ℝ ((hgL.toLp _ : ChartPlane → ChartPlane) x)) := by
    refine (hder.congr_ae hwL.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hgL.coeFn_toLp, ae_restrict_mem hm] with x hx hxΩ
    rw [hx, rb_fderiv_eq_rbLin, (hdw x hxΩ).2, rbLin_eq_innerSL]
  exact ⟨W1p.mk _ _ hder', by simpa using hwL.coeFn_toLp, by simpa using hgL.coeFn_toLp⟩

theorem rs_dot_eq_inner (η : ChartPlane) (ξ : Covector) :
    (η : Fin 2 → ℝ) ⬝ᵥ ξ = ⟪η, rsVec ξ⟫_ℝ := by
  simp [dotProduct, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- **The weak equation in Tau Ceti's form.** -/
theorem rs_energyFormH1_eq {Ω : Opens ChartPlane} {q₀ : ChartPlane} {r : ℝ}
    (hΩ : (Ω : Set ChartPlane) ⊆ rrPatch q₀ r) {a : ChartPlane → Covector →L[ℝ] Covector}
    {f g : ChartPlane → Covector} (ha : ContinuousOn a Ω) (hf : ContinuousOn f Ω)
    (hg : ContinuousOn g Ω) (u : W1p volume Ω 2)
    (hu : W1p.gradient u =ᵐ[volume.restrict Ω] fun q => rsVec (g q))
    (hweak : ∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q))) = 0)
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun q => rsMat (a q)) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in Ω, ⟪-rsVec (f x), ∇ (φ : ChartPlane → ℝ) x⟫_ℝ := by
  have hm := Ω.isOpen.measurableSet
  set χ : ChartPlane → ℝ := (φ : ChartPlane → ℝ)
  have hχs : tsupport χ ⊆ Ω := φ.tsupport_subset
  have hχc : HasCompactSupport χ := φ.hasCompactSupport
  have hχd : ContDiff ℝ ∞ χ := φ.contDiff
  have hdχ : Continuous (fderiv ℝ χ) := hχd.continuous_fderiv (by simp)
  have hzero : ∀ (v : ChartPlane → ChartPlane) (x : ChartPlane), x ∉ tsupport χ →
      fderiv ℝ χ x (v x) = 0 := fun v x hx => by
    simp [fderiv_of_notMem_tsupport ℝ hx]
  have hint : ∀ v : ChartPlane → ChartPlane, ContinuousOn v Ω →
      Integrable fun x => fderiv ℝ χ x (v x) := fun v hv =>
    rb_integrable_of_tsupport hχc ((hdχ.continuousOn.clm_apply hv).mono hχs) (hzero v)
  have hag : ContinuousOn (fun q => rsVec (a q (g q))) Ω :=
    rs_continuous_vec.comp_continuousOn (ha.clm_apply hg)
  have hfv : ContinuousOn (fun q => rsVec (f q)) Ω := rs_continuous_vec.comp_continuousOn hf
  -- The weak equation, on `Ω`.
  have hW : ∫ x in Ω, fderiv ℝ χ x (rsVec (a x (g x))) =
      -∫ x in Ω, fderiv ℝ χ x (rsVec (f x)) := by
    have h0 := hweak χ hχd (hχs.trans hΩ)
    have hsplit : ∀ x, fderiv ℝ χ x (WithLp.toLp 2 (a x (g x) + f x)) =
        fderiv ℝ χ x (rsVec (a x (g x))) + fderiv ℝ χ x (rsVec (f x)) := fun x => by
      rw [← map_add]; rfl
    have hz : ∀ s : Set ChartPlane, tsupport χ ⊆ s → ∀ v : ChartPlane → ChartPlane,
        ∫ x in s, fderiv ℝ χ x (v x) = ∫ x, fderiv ℝ χ x (v x) := fun s hs v =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        hzero v x fun h => hx (hs h)
    simp_rw [hsplit] at h0
    rw [integral_add ((hint _ hag).integrableOn) ((hint _ hfv).integrableOn)] at h0
    rw [hz _ (hχs.trans hΩ), hz _ (hχs.trans hΩ)] at h0
    rw [hz _ hχs, hz _ hχs]
    linarith
  have hR : ∫ x in Ω, ⟪-rsVec (f x), ∇ χ x⟫_ℝ = ∫ x in Ω, fderiv ℝ χ x (rsVec (a x (g x))) := by
    rw [hW, ← integral_neg]
    congr 1
    funext x
    rw [inner_neg_left, real_inner_comm, inner_gradient_left]
  rw [hR, energyFormH1_def]
  have hφg : W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) =ᵐ[volume.restrict Ω] ∇ χ := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  refine integral_congr_ae ?_
  filter_upwards [hu, hφg] with x hx hφx
  simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
    Pi.zero_apply, inner_zero_left, zero_mul, add_zero, matrixBilinearForm_apply]
  rw [hx, hφx, rsVec, WithLp.ofLp_toLp, rsMat_mulVec, rs_dot_eq_inner, inner_gradient_left]

end PLaplaceGenus

#print axioms PLaplaceGenus.rsMat_mulVec
#print axioms PLaplaceGenus.rs_norm_vec_le
#print axioms PLaplaceGenus.rs_exists_w1p
#print axioms PLaplaceGenus.rs_energyFormH1_eq
