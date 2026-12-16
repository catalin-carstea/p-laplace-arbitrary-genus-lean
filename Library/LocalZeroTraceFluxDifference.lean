import LocalZeroTraceFluxTest
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Distribution.TestFunction.Translation
import Mathlib.Analysis.Calculus.Gradient.Basic

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Distributions Gradient ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω V D : Opens E} {h : E} {J : E → E}

/-- The cutoff difference of the zero-trace remainder tests the original
flux using only its law on a patch containing the cutoff and its translate. -/
theorem integrable_inner_localWeakFlux_gradient_cutoff_zeroTrace_difference
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hshift : MapsTo (· + h) Ω Ω) (hback : ∀ x, x + h ∈ Ω → x ∈ Ω)
    (z : W1p μ Ω p) (hz : z ∈ w1p0Submodule μ Ω p)
    (hJ : MemLp J q (μ.restrict (Ω : Set E)))
    (hD : D ≤ Ω) (hV : V ≤ D) (hVD : MapsTo (· + h) V D)
    (hweak : ∀ φ : 𝓓(D, ℝ), ∫ x in (D : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψV : tsupport ψ ∩ (Ω : Set E) ⊆ V)
    {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) :
    let a := fun x => W1p.gradient z (x + h) - W1p.gradient z x
    let δ := fun x => W1p.value z (x + h) - W1p.value z x
    let F := fun x => J (x + h) - J x
    let I := fun x => ⟪F x, ψ x • a x + δ x • ∇ ψ x⟫_ℝ
    Integrable I (μ.restrict (Ω : Set E)) ∧ (∫ x in (Ω : Set E), I x ∂μ) = 0 := by
  intro a δ F I
  let ν := μ.restrict (Ω : Set E)
  let uₕ := W1p.translate hshift z
  let d := uₕ - z
  let w := W1p.contDiffSMul ψ hψ hM hψM hgradM d
  have hd := (w1p0Submodule μ Ω p).sub_mem (W1p.translate_mem_w1p0Submodule hshift hback hz) hz
  have hVJ : MemLp J q ν := hJ
  have hHJ : MemLp (fun x => J (x + h)) q ν := hJ.comp_add_right_restrict_of_mapsTo hshift
  have hG : MemLp (fun x => W1p.gradient w x) p ν := Lp.memLp _
  have hVI : Integrable (fun x => ⟪J x, W1p.gradient w x⟫_ℝ) ν :=
    memLp_one_iff_integrable.1 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 hVJ hG)
  have hHI : Integrable (fun x => ⟪J (x + h), W1p.gradient w x⟫_ℝ) ν :=
    memLp_one_iff_integrable.1 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 hHJ hG)
  have hvz := integral_inner_weakFlux_gradient_cutoff_zeroTrace_eq_zero hD hVJ
    hweak hψ (hψV.trans hV) hM hψM hgradM hd
  have hhz := integral_inner_weakFlux_gradient_cutoff_zeroTrace_eq_zero (hV.trans hD) hHJ
    (integral_inner_weakFlux_gradient_test_translate_eq_zero hVD hweak) hψ hψV hM hψM hgradM hd
  have hdz : (∫ x, ⟪F x, W1p.gradient w x⟫_ℝ ∂ν) = 0 := by
    simp only [F, inner_sub_left]
    rw [integral_sub hHI hVI, hhz, hvz, sub_zero]
  have hgd : (W1p.gradient d : E → E) =ᵐ[ν] W1p.gradient uₕ - W1p.gradient z := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hI : I =ᵐ[ν] fun x => ⟪F x, W1p.gradient w x⟫_ℝ := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hψ hM hψM hgradM d, hgd,
      W1p.gradient_translate_ae hshift z,
      W1p.value_sub_ae uₕ z, W1p.value_translate_ae hshift z]
      with x hx hg hga hd hda
    change ⟪F x, ψ x • a x + δ x • ∇ ψ x⟫_ℝ = ⟪F x, W1p.gradient w x⟫_ℝ
    rw [show W1p.gradient w x = _ from hx, hg, hd, Pi.sub_apply, Pi.sub_apply, hga, hda]
  refine ⟨?_, (integral_congr_ae hI).trans hdz⟩
  exact (hHI.sub hVI).congr (hI.symm.mono fun x hx => by
    simpa only [F, inner_sub_left, Pi.sub_apply] using hx)

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_inner_localWeakFlux_gradient_cutoff_zeroTrace_difference
