module

public import WeakFluxSobolevTests
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Calculus.Gradient.Basic

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Distributions Gradient ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V Ω : Opens E} {h : E} {J : E → E}

omit [μ.IsAddHaarMeasure] in
private theorem setIntegral_inner_gradient_test_eq
    (φ : 𝓓(V, ℝ)) :
    (∫ x in (V : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) =
      ∫ x, ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
  rw [← integral_indicator V.isOpen.measurableSet]
  apply congrArg (fun F : E → ℝ => ∫ x, F x ∂μ)
  funext x
  by_cases hx : x ∈ (V : Set E)
  · exact indicator_of_mem hx _
  · have hd := fderiv_of_notMem_tsupport ℝ (fun hx' => hx (φ.tsupport_subset hx'))
    rw [indicator_of_notMem hx, gradient, hd, map_zero, inner_zero_right]

/-- The translated flux of a weak solution satisfies the shifted weak
law on every open subdomain translated inside the original domain. -/
theorem integral_inner_weakFlux_gradient_test_translate_eq_zero
    (hV : MapsTo (· + h) V Ω)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0)
    (φ : 𝓓(V, ℝ)) :
    ∫ x in (V : Set E), ⟪J (x + h), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  let ψ := translateTestFunction hV φ
  have hs := hweak ψ
  rw [setIntegral_inner_gradient_test_eq] at hs ⊢
  have hshift : (∫ x, ⟪J (x + h), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) =
      ∫ y, ⟪J y, ∇ (ψ : E → ℝ) y⟫_ℝ ∂μ := by
    simpa only [gradient, ψ, fderiv_translateTestFunction, add_sub_cancel_right] using
      (integral_add_right_eq_self (fun y => ⟪J y, ∇ (ψ : E → ℝ) y⟫_ℝ) h)
  exact hshift.trans hs

/-- Restricting a weak flux law to a smaller open set preserves its
form for all supported smooth tests. -/
theorem integral_inner_weakFlux_gradient_test_restrict_eq_zero
    (hV : V ≤ Ω)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0)
    (φ : 𝓓(V, ℝ)) :
    ∫ x in (V : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0 := by
  have h := integral_inner_weakFlux_gradient_test_translate_eq_zero
    (h := (0 : E)) (fun x hx => by change x + 0 ∈ (Ω : Set E); rw [add_zero]; exact hV hx) hweak φ
  simpa only [add_zero] using h

/-- Testing the translated and unshifted laws with the same cutoff
times the value difference gives the exact nonlinear difference
identity. All shifted inputs are actual local Sobolev representatives. -/
theorem integrable_inner_weakFlux_gradient_cutoff_value_difference
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hp : p ≠ (∞ : ℝ≥0∞)) (hV : V ≤ Ω) (hshift : MapsTo (· + h) V Ω)
    (u : W1p μ Ω p) (hJ : MemLp J q (μ.restrict (Ω : Set E)))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V)
    (hψK : support ψ ⊆ K) {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ V, |ψ x| ≤ M) (hgradM : ∀ x ∈ V, ‖∇ ψ x‖ ≤ M) :
    let a := fun x => W1p.gradient u (x + h) - W1p.gradient u x
    let δ := fun x => W1p.value u (x + h) - W1p.value u x
    let F := fun x => J (x + h) - J x
    let I := fun x => ⟪F x, ψ x • a x + δ x • ∇ ψ x⟫_ℝ
    Integrable I (μ.restrict (V : Set E)) ∧ (∫ x in (V : Set E), I x ∂μ) = 0 := by
  intro a δ F I
  let ν := μ.restrict (V : Set E)
  let ū := W1p.restrictL hV u
  let uₕ := W1p.translate hshift u
  let d := uₕ - ū
  let w := W1p.contDiffSMul ψ hψ hM hψM hgradM d
  have hw := W1p.mem_w1p0Submodule_of_isCompact hp hK hKV (u := w) (by
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgradM d] with x hx h
    rw [show W1p.value w x = _ from hx,
      Function.notMem_support.mp (fun hs => h (hψK hs)), zero_smul])
  have hVJ : MemLp J q ν := hJ.mono_measure (Measure.restrict_mono_set _ hV)
  have hHJ : MemLp (fun x => J (x + h)) q ν := hJ.comp_add_right_restrict_of_mapsTo hshift
  have hG : MemLp (fun x => W1p.gradient w x) p ν := Lp.memLp _
  have hVI : Integrable (fun x => ⟪J x, W1p.gradient w x⟫_ℝ) ν :=
    memLp_one_iff_integrable.1 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 hVJ hG)
  have hHI : Integrable (fun x => ⟪J (x + h), W1p.gradient w x⟫_ℝ) ν :=
    memLp_one_iff_integrable.1 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 hHJ hG)
  have hvz := integral_inner_weakFlux_gradient_eq_zero_of_mem_w1p0 hVJ
    (integral_inner_weakFlux_gradient_test_restrict_eq_zero hV hweak) hw
  have hhz := integral_inner_weakFlux_gradient_eq_zero_of_mem_w1p0 hHJ
    (integral_inner_weakFlux_gradient_test_translate_eq_zero hshift hweak) hw
  have hdz : (∫ x, ⟪F x, W1p.gradient w x⟫_ℝ ∂ν) = 0 := by
    simp only [F, inner_sub_left]
    rw [integral_sub hHI hVI, hhz, hvz, sub_zero]
  have hgd : (W1p.gradient d : E → E) =ᵐ[ν] W1p.gradient uₕ - W1p.gradient ū := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hI : I =ᵐ[ν] fun x => ⟪F x, W1p.gradient w x⟫_ℝ := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM d, hgd,
      W1p.gradient_translate_ae hshift u, W1p.gradient_restrictL_ae hV u,
      W1p.value_sub_ae uₕ ū, W1p.value_translate_ae hshift u, W1p.value_restrictL_ae hV u]
      with x hx hg hga hgb hd hda hdb
    change ⟪F x, ψ x • a x + δ x • ∇ ψ x⟫_ℝ = ⟪F x, W1p.gradient w x⟫_ℝ
    rw [show W1p.gradient w x = _ from hx, hg, hd, Pi.sub_apply, Pi.sub_apply, hga, hgb, hda, hdb]
  refine ⟨?_, (integral_congr_ae hI).trans hdz⟩
  exact (hHI.sub hVI).congr (hI.symm.mono fun x hx => by
    simpa only [F, inner_sub_left, Pi.sub_apply] using hx)

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_inner_weakFlux_gradient_cutoff_value_difference
