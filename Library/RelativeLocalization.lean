module

public import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.Leibniz
public import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

public section

noncomputable section

namespace TauCeti

section Multiplication

open _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {psi : E → ℝ} {M : ℝ}

/-! ### The two `Lᵖ` components -/

omit [FiniteDimensional ℝ E] in
/-- The value component `ψ u` of the product is `Lᵖ`, because `ψ` is bounded. -/
theorem W1p.memLp_smulOn_value (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (u : W1p mu Omega p) :
    MemLp (fun x => psi x • W1p.value u x) p (mu.restrict Omega) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M) ?_ ?_
  · exact (hpsi.continuousOn.aestronglyMeasurable Omega.isOpen.measurableSet).smul (Lp.aestronglyMeasurable _)
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hpsiM x hx) (abs_nonneg _)

/-- The gradient component `ψ ∇u + u ∇ψ` of the product is `Lᵖ`, because `ψ` and `∇ψ` are
bounded. -/
theorem W1p.memLp_smulOn_gradient (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    MemLp (fun x => psi x • W1p.gradient u x + W1p.value u x • ∇ psi x) p (mu.restrict Omega) := by
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M) ?_ ?_
    · exact (hpsi.continuousOn.aestronglyMeasurable Omega.isOpen.measurableSet).smul (Lp.aestronglyMeasurable _)
    · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hpsiM x hx) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M) ?_ ?_
    · have hgrad : ContinuousOn (∇ psi) Omega :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
          (hpsi.continuousOn_fderiv_of_isOpen Omega.isOpen (by simp))
      exact (Lp.aestronglyMeasurable _).smul
        (hgrad.aestronglyMeasurable Omega.isOpen.measurableSet)
    · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hgradM x hx) (abs_nonneg _)

/-! ### The product -/

/-- **Multiplication by a smooth cutoff.**  If `ψ` is smooth with `|ψ| ≤ M` and `‖∇ψ‖ ≤ M` on
`Ω`, the product `ψ u` of `ψ` with a Sobolev function `u ∈ W^{1,p}(Ω)` is again in `W^{1,p}(Ω)`;
its weak gradient is `ψ ∇u + u ∇ψ` by the Leibniz rule. -/
def W1p.contDiffOnSMul (psi : E → ℝ) (hpsi : ContDiffOn ℝ ∞ psi Omega) {M : ℝ}
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) (u : W1p mu Omega p) :
    W1p mu Omega p :=
  W1p.mk ((W1p.memLp_smulOn_value hpsi hM hpsiM u).toLp _)
    ((W1p.memLp_smulOn_gradient hpsi hM hpsiM hgradM u).toLp _)
    (by
      have hv := (W1p.memLp_smulOn_value (mu := mu) (Omega := Omega) (p := p)
        hpsi hM hpsiM u).coeFn_toLp
      have hg := (W1p.memLp_smulOn_gradient (mu := mu) (Omega := Omega) (p := p)
        hpsi hM hpsiM hgradM u).coeFn_toLp
      refine (((W1p.hasWeakFDerivOn u).contDiffOn_smul_gradient hpsi).congr_ae
        hv.symm).congr_ae_deriv (hg.mono fun x hx => ?_)
      simp only [hx])

/-- The value component of `ψ u` is `ψ u`. -/
theorem W1p.value_contDiffOnSMul_ae (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • W1p.value u x := by
  rw [W1p.contDiffOnSMul, W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- **The Leibniz rule in `W^{1,p}(Ω)`**: the weak gradient of `ψ u` is `ψ ∇u + u ∇ψ`. -/
theorem W1p.gradient_contDiffOnSMul_ae (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient (W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • W1p.gradient u x + W1p.value u x • ∇ psi x := by
  rw [W1p.contDiffOnSMul, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-! ### Linearity and boundedness -/

/-- Multiplication by `ψ` is additive. -/
theorem W1p.contDiffOnSMul_add (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u v : W1p mu Omega p) :
    W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM (u + v)
      = W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u
        + W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM v := by
  have hvalue : ∀ w z : W1p mu Omega p, W1p.value (w + z) = W1p.value w + W1p.value z := by
    intro w z
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hvalue]
  filter_upwards [W1p.value_contDiffOnSMul_ae hpsi hM hpsiM hgradM (u + v),
    W1p.value_contDiffOnSMul_ae hpsi hM hpsiM hgradM u,
    W1p.value_contDiffOnSMul_ae hpsi hM hpsiM hgradM v,
    Lp.coeFn_add (W1p.value (W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u))
      (W1p.value (W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM v)),
    Lp.coeFn_add (W1p.value u) (W1p.value v)] with x h h₁ h₂ hadd hadd'
  simp only [h, h₁, h₂, hadd, hadd', hvalue u v, Pi.add_apply, smul_eq_mul]
  ring

/-- Multiplication by `ψ` commutes with scalars. -/
theorem W1p.contDiffOnSMul_smul (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (c : ℝ) (u : W1p mu Omega p) :
    W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM (c • u)
      = c • W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u := by
  have hvalue : ∀ (a : ℝ) (w : W1p mu Omega p), W1p.value (a • w) = a • W1p.value w := by
    intro a w
    rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hvalue]
  filter_upwards [W1p.value_contDiffOnSMul_ae hpsi hM hpsiM hgradM (c • u),
    W1p.value_contDiffOnSMul_ae hpsi hM hpsiM hgradM u,
    Lp.coeFn_smul c (W1p.value (W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u)),
    Lp.coeFn_smul c (W1p.value u)] with x h h₁ hsmul hsmul'
  simp only [h, h₁, hsmul, hsmul', hvalue c u, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The operator bound.**  Multiplication by `ψ` increases the `W^{1,p}` norm by a factor of at
most `2 M`, where `M` bounds both `|ψ|` and `‖∇ψ‖`.  The two bounds enter separately: `M` scales
the value and the `ψ ∇u` half of the gradient, while the second `M` pays for the Leibniz error
`u ∇ψ`, which is why a bound on `ψ` alone cannot suffice. -/
theorem W1p.norm_contDiffOnSMul_le (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ‖W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u‖ ≤ 2 * M * ‖u‖ := by
  have hle : ‖(W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u : Sobolev1JetLp mu Omega p)‖
      ≤ ‖(2 * M) • (u : Sobolev1JetLp mu Omega p)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [W1p.norm_apply_sq_ae (W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u),
      W1p.norm_apply_sq_ae u, W1p.value_contDiffOnSMul_ae hpsi hM hpsiM hgradM u,
      W1p.gradient_contDiffOnSMul_ae hpsi hM hpsiM hgradM u,
      Lp.coeFn_smul (2 * M) (u : Sobolev1JetLp mu Omega p),
      ae_restrict_mem Omega.isOpen.measurableSet] with x hsq hsq' hv hg hsmul hx
    have ha : (0 : ℝ) ≤ ‖W1p.value u x‖ := norm_nonneg _
    have hb : (0 : ℝ) ≤ ‖W1p.gradient u x‖ := norm_nonneg _
    have h₁ : ‖psi x • W1p.value u x‖ ≤ M * ‖W1p.value u x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hpsiM x hx) ha
    have h₂ : ‖psi x • W1p.gradient u x + W1p.value u x • ∇ psi x‖
        ≤ M * ‖W1p.gradient u x‖ + ‖W1p.value u x‖ * M := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hpsiM x hx) hb
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hgradM x hx) (norm_nonneg _)
    have hsqle : ‖(W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u : Sobolev1JetLp mu Omega p) x‖ ^ 2
        ≤ (2 * M * ‖(u : Sobolev1JetLp mu Omega p) x‖) ^ 2 := by
      rw [hsq, hv, hg, mul_pow, hsq']
      have hs₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      have hs₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      nlinarith [sq_nonneg (‖W1p.value u x‖ - ‖W1p.gradient u x‖), sq_nonneg M,
        mul_nonneg ha hb, mul_nonneg (mul_nonneg hM hM) (mul_nonneg ha hb)]
    have hBnn : (0 : ℝ) ≤ 2 * M * ‖(u : Sobolev1JetLp mu Omega p) x‖ := by positivity
    have hfinal := Real.sqrt_le_sqrt hsqle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hBnn] at hfinal
    rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hfinal
  calc ‖W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u‖
      ≤ ‖(2 * M) • (u : Sobolev1JetLp mu Omega p)‖ := hle
    _ = 2 * M * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * M)]
        rfl

/-- **Multiplication by a smooth cutoff, as a continuous linear operator** on `W^{1,p}(Ω)`, of
norm at most `2 M`. -/
def W1p.contDiffOnSMulL (psi : E → ℝ) (hpsi : ContDiffOn ℝ ∞ psi Omega) {M : ℝ}
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) :
    W1p mu Omega p →L[ℝ] W1p mu Omega p :=
  LinearMap.mkContinuous
    { toFun := W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM
      map_add' := W1p.contDiffOnSMul_add hpsi hM hpsiM hgradM
      map_smul' := W1p.contDiffOnSMul_smul hpsi hM hpsiM hgradM }
    (2 * M) (W1p.norm_contDiffOnSMul_le hpsi hM hpsiM hgradM)

@[simp]
theorem W1p.contDiffOnSMulL_apply (hpsi : ContDiffOn ℝ ∞ psi Omega) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    W1p.contDiffOnSMulL psi hpsi hM hpsiM hgradM u
      = W1p.contDiffOnSMul psi hpsi hM hpsiM hgradM u :=
  (rfl)

end Multiplication

section Localization
open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ψ : E → ℝ} {M : ℝ}

private theorem localizeOn_mem (hU : U ≤ Ω) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    Sobolev1JetLp.extendByZeroₗᵢ hU
      (W1p.contDiffOnSMul ψ hψ hM hψM hgM u : Sobolev1JetLp μ U p) ∈
      w1pSubmodule μ Ω p := by
  let w := W1p.contDiffOnSMul ψ hψ hM hψM hgM u
  have hv : ∀ᵐ x ∂μ.restrict U, x ∉ tsupport ψ → W1p.value w x = 0 := by
    filter_upwards [W1p.value_contDiffOnSMul_ae hψ hM hψM hgM u] with x hx hxs
    simp [w, hx, image_eq_zero_of_notMem_tsupport hxs]
  have hg : ∀ᵐ x ∂μ.restrict U, x ∉ tsupport ψ → innerSL ℝ (W1p.gradient w x) = 0 := by
    filter_upwards [W1p.gradient_contDiffOnSMul_ae hψ hM hψM hgM u] with x hx hxs
    have hgrad : ∇ ψ x = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ hxs, map_zero]
    simp [w, hx, image_eq_zero_of_notMem_tsupport hxs, hgrad]
  have hw := (W1p.hasWeakFDerivOn w).indicator_of_isClosed (isClosed_tsupport ψ) hs hv hg
  rw [mem_w1pSubmodule_iff_hasWeakFDerivOn]
  have hvalue := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hU) (W1p.value w)
  have hgradient := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hU) (W1p.gradient w)
  simp only [Sobolev1JetLp.value_extendByZeroₗᵢ, ← W1p.value_coe]
  refine (hw.congr_ae hvalue.symm).congr_ae_deriv ?_
  filter_upwards [hgradient] with x hx
  dsimp only [w] at hx ⊢
  rw [Sobolev1JetLp.candidateWeakFDeriv_def, Sobolev1JetLp.gradient_extendByZeroₗᵢ,
    ← W1p.gradient_coe]
  by_cases hxU : x ∈ (U : Set E) <;>
    simp [hx, hxU]

/-- Multiply a Sobolev function on `U` by a smooth cutoff, then extend it by zero to `Ω`.
The relative support condition permits nonzero values on the physical boundary of `Ω`.
The operator is bounded for every `1 ≤ p ≤ ∞`, including both endpoints. -/
def W1p.localizeOnL (hU : U ≤ Ω) (ψ : E → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) : W1p μ U p →L[ℝ] W1p μ Ω p :=
  ContinuousLinearMap.codRestrict
    ((Sobolev1JetLp.extendByZeroₗᵢ hU).toContinuousLinearMap.comp
      ((w1pSubmodule μ U p).toSubmodule.subtypeL.comp (W1p.contDiffOnSMulL ψ hψ hM hψM hgM)))
    (w1pSubmodule μ Ω p).toSubmodule (by
      intro u
      simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        W1p.contDiffOnSMulL_apply, LinearIsometry.coe_toContinuousLinearMap,
        ClosedSubmodule.mem_toSubmodule_iff] using
        localizeOn_mem (μ := μ) (p := p) hU hψ hM hψM hgM hs u)

/-- The ambient jet of a localized function is the zero extension of its cutoff product. -/
@[simp]
theorem W1p.coe_localizeOnL (hU : U ≤ Ω) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    (W1p.localizeOnL hU ψ hψ hM hψM hgM hs u : Sobolev1JetLp μ Ω p) =
      Sobolev1JetLp.extendByZeroₗᵢ hU
        (W1p.contDiffOnSMul ψ hψ hM hψM hgM u : Sobolev1JetLp μ U p) := by
  simp [W1p.localizeOnL]

/-- The value of a localized function is `ψ u` on `U` and zero outside `U`. -/
theorem W1p.value_localizeOnL_ae (hU : U ≤ Ω) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    W1p.value (W1p.localizeOnL hU ψ hψ hM hψM hgM hs u) =ᵐ[μ.restrict Ω]
      (U : Set E).indicator (fun x => ψ x • W1p.value u x) := by
  rw [W1p.value_coe, W1p.coe_localizeOnL, Sobolev1JetLp.value_extendByZeroₗᵢ, ← W1p.value_coe]
  exact (coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet _ _).trans
    (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq U.isOpen.measurableSet).1
      (W1p.value_contDiffOnSMul_ae hψ hM hψM hgM u)))

/-- The weak gradient of localization is the zero extension of `ψ ∇u + u ∇ψ`. -/
theorem W1p.gradient_localizeOnL_ae (hU : U ≤ Ω) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    W1p.gradient (W1p.localizeOnL hU ψ hψ hM hψM hgM hs u) =ᵐ[μ.restrict Ω]
      (U : Set E).indicator (fun x => ψ x • W1p.gradient u x + W1p.value u x • ∇ ψ x) := by
  rw [W1p.gradient_coe, W1p.coe_localizeOnL, Sobolev1JetLp.gradient_extendByZeroₗᵢ,
    ← W1p.gradient_coe]
  exact (coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet _ _).trans
    (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq U.isOpen.measurableSet).1
      (W1p.gradient_contDiffOnSMul_ae hψ hM hψM hgM u)))

/-- Localization has the same norm as the cutoff product on the source domain. -/
theorem W1p.norm_localizeOnL (hU : U ≤ Ω) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    ‖W1p.localizeOnL hU ψ hψ hM hψM hgM hs u‖ = ‖W1p.contDiffOnSMul ψ hψ hM hψM hgM u‖ := by
  rw [← Submodule.norm_coe, W1p.coe_localizeOnL, LinearIsometry.norm_map, Submodule.norm_coe]

/-- The explicit cutoff bound `‖localizeOnL u‖ ≤ 2 M ‖u‖`. -/
theorem W1p.norm_localizeOnL_le (hU : U ≤ Ω) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) (u : W1p μ U p) :
    ‖W1p.localizeOnL hU ψ hψ hM hψM hgM hs u‖ ≤ 2 * M * ‖u‖ := by
  rw [W1p.norm_localizeOnL]
  exact W1p.norm_contDiffOnSMul_le hψ hM hψM hgM u

/-- The localization operator has norm at most `2 M`. -/
theorem W1p.opNorm_localizeOnL_le (hU : U ≤ Ω) (hψ : ContDiffOn ℝ ∞ ψ U) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ U, |ψ x| ≤ M) (hgM : ∀ x ∈ U, ‖∇ ψ x‖ ≤ M)
    (hs : (Ω : Set E) ∩ tsupport ψ ⊆ U) :
    ‖W1p.localizeOnL (μ := μ) (p := p) hU ψ hψ hM hψM hgM hs‖ ≤ 2 * M :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (W1p.norm_localizeOnL_le hU hψ hM hψM hgM hs)

end Localization

end TauCeti
