import FactoredPFluxEnergySupport
import LocalZeroTraceFluxTest
import FieldMap
import GradientLp
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal NNReal ContDiff InnerProductSpace Distributions Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 4300000 in
/-- The actual unregularized factored weak solution minimizes its weighted
Lᵖ gradient norm on the same homogeneous Dirichlet affine class. -/
theorem weak_factoredPFlux_minimizes_weighted_gradient
    {Ω : Opens E} {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate (ENNReal.ofReal p)]
    (u : W1p Vol Ω (ENNReal.ofReal p))
    (A : E → E →L[ℝ] E) (M : ℝ≥0)
    (hA : AEStronglyMeasurable A ((Vol).restrict (Ω : Set E)))
    (hMA : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖A x‖ ≤ M)
    (hJ : MemLp (fun x => factoredGradientFlux (p - 2) (A x) (W1p.gradient u x)) q
      ((Vol).restrict (Ω : Set E)))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E),
      ⟪factoredGradientFlux (p - 2) (A x) (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ = 0)
    (z : W1p0 Vol Ω (ENNReal.ofReal p)) :
    let L := lpFieldMap A hA M hMA
    ‖L (W1p.gradient u)‖ ≤
      ‖L (W1p.gradient (u + (z : W1p Vol Ω (ENNReal.ofReal p))))‖ := by
  intro L
  let ν := (Vol).restrict (Ω : Set E)
  let P := ENNReal.ofReal p
  let J := fun x => factoredGradientFlux (p - 2) (A x) (W1p.gradient u x)
  let v := u + (z : W1p Vol Ω P)
  let zw := (z : W1p Vol Ω P)
  have h₁ : ContDiff ℝ ∞ (fun _ : E => (1 : ℝ)) := contDiff_const
  have hg₁ : ∇ (fun _ : E => (1 : ℝ)) = 0 := by ext x; simp [gradient]
  have hcut := integral_inner_weakFlux_gradient_cutoff_zeroTrace_eq_zero
    (V := Ω) (Ω := Ω) le_rfl hJ hweak h₁ (fun _ hx => hx.2) zero_le_one
    (fun _ _ => by norm_num) (fun _ _ => by rw [hg₁]; simp) z.property
  have hZero : ∫ x, ⟪J x, W1p.gradient zw x⟫_ℝ ∂ν = 0 := by
    have hga := W1p.gradient_contDiffSMul_ae h₁ zero_le_one (fun _ _ => by norm_num)
      (fun _ _ => by rw [hg₁]; simp) zw
    refine (integral_congr_ae ?_).trans hcut
    filter_upwards [hga] with x hx
    rw [hx]
    simp only [hg₁, Pi.zero_apply, smul_zero, one_smul, add_zero, J]
  have hR : (fun x => W1p.gradient v x - W1p.gradient u x) =ᵐ[ν] W1p.gradient zw := by
    have hG : W1p.gradient v = W1p.gradient u + W1p.gradient zw :=
      map_add (W1p.gradientL (mu := Vol) (Omega := Ω) (p := P)) u zw
    rw [hG]
    filter_upwards [Lp.coeFn_add (W1p.gradient u) (W1p.gradient zw)] with x hx
    rw [hx]
    change W1p.gradient u x + W1p.gradient zw x - W1p.gradient u x = _
    abel
  have hZ : Integrable (fun x => inner ℝ (J x) (W1p.gradient zw x)) ν := memLp_one_iff_integrable.1 ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).memLp_of_bilin 1 hJ (Lp.memLp (W1p.gradient zw)))
  have hExp : (P.toReal : ℝ) = p := ENNReal.toReal_ofReal (by linarith)
  have hP₀ : P ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hExt (w : W1p Vol Ω P) :
      (∫ x, ‖A x (W1p.gradient w x)‖ ^ p ∂ν) = ‖L (W1p.gradient w)‖ ^ p := by
    have he := norm_lpFieldMap_rpow A hA M hMA (W1p.gradient w) hP₀ ENNReal.ofReal_ne_top
    change ‖L (W1p.gradient w)‖ ^ P.toReal = (∫ x, ‖A x (W1p.gradient w x)‖ ^ P.toReal ∂ν) at he
    rw [hExp] at he
    exact he.symm
  have hJw (w : W1p Vol Ω P) : MemLp (fun x => A x (W1p.gradient w x)) P ν := by
    exact (Lp.memLp (L (W1p.gradient w))).ae_eq (lpFieldMap_ae A hA M hMA (W1p.gradient w))
  have hInt (w : W1p Vol Ω P) : Integrable (fun x => ‖A x (W1p.gradient w x)‖ ^ p / p) ν := by
    have h := (hJw w).integrable_norm_rpow hP₀ ENNReal.ofReal_ne_top
    rw [hExp] at h
    exact h.div_const p
  have hI : (∫ x, ‖A x (W1p.gradient u x)‖ ^ p / p ∂ν) ≤
      ∫ x, ‖A x (W1p.gradient v x)‖ ^ p / p ∂ν := by
    have hpt : ∀ᵐ x ∂ν, ‖A x (W1p.gradient u x)‖ ^ p / p + ⟪J x, W1p.gradient zw x⟫_ℝ ≤
        ‖A x (W1p.gradient v x)‖ ^ p / p := by
      filter_upwards [hR] with x hx
      rw [← hx]
      exact factoredPFlux_energy_support hp (A x) (W1p.gradient u x) (W1p.gradient v x)
    have h := integral_mono_ae ((hInt u).add hZ) (hInt v) hpt
    change (∫ x, ‖A x (W1p.gradient u x)‖ ^ p / p + ⟪J x, W1p.gradient zw x⟫_ℝ ∂ν) ≤ _ at h
    rwa [integral_add (hInt u) hZ, hZero, add_zero] at h
  rw [integral_div, integral_div, hExt u, hExt v] at hI
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) (by linarith : 0 < p)).1
    ((div_le_div_iff_of_pos_right (by linarith : 0 < p)).1 hI)

end PLaplaceGenus

#print axioms PLaplaceGenus.weak_factoredPFlux_minimizes_weighted_gradient
