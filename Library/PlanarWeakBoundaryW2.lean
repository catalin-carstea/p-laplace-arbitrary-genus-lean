import PlanarRegularizedW2FromTangentialFlux
import PlanarNormalFluxReadout
import TangentialGradientFromFluxDifference
import TangentialFluxFromGradientQuotient
import LiftedQuotientBounds

open Filter Set Function MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
local instance : ENNReal.HolderConjugate 2 (ENNReal.ofReal (2 : ℝ)) := by
  simpa only [ENNReal.ofReal_ofNat] using (inferInstance : ENNReal.HolderConjugate 2 2)

private theorem inner_gradient_eq_fderiv (f : E → ℝ) (x z : E) :
    inner ℝ z (∇ f x) = fderiv ℝ f x z := by
  rw [show inner ℝ z (∇ f x) = inner ℝ (∇ f x) z from real_inner_comm _ _]
  exact toDual_symm_apply

set_option maxHeartbeats 5000000 in
/-- Weak solutions of a strongly monotone Lipschitz regularized constitutive
law with a smooth trace lift have the actual H² jet on the smaller patch.
The cutoffs are allowed to meet the flat face. -/
theorem exists_Wkp_two_of_planar_weak_flux_smooth_lift
    {U W V D : Opens E} (hUD : U ≤ D) (hDH : D ≤ chartNormalHalfSpace)
    (hWU : W ≤ U) (hVD : V ≤ D)
    [IsFiniteMeasure ((Vol).restrict (W : Set E))]
    (hshift : ∀ t : ℝ, MapsTo (· + t • e 1) chartNormalHalfSpace chartNormalHalfSpace)
    (hback : ∀ (t : ℝ) x, x + t • e 1 ∈ chartNormalHalfSpace → x ∈ chartNormalHalfSpace)
    (u lift : W1p Vol chartNormalHalfSpace 2)
    (hz : u - lift ∈ w1p0Submodule Vol chartNormalHalfSpace 2)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hfval : (W1p.value lift : E → ℝ) =ᵐ[(Vol).restrict (chartNormalHalfSpace : Set E)] f)
    {F : E → E → E} {m L M : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hmono : ∀ x a b, m * ‖b - a‖ ^ 2 ≤ ⟪F x b - F x a, b - a⟫_ℝ)
    (hLip : ∀ x a b, ‖F x b - F x a‖ ≤ L * ‖b - a‖)
    (hSpace : ∀ x y a, ‖F y a - F x a‖ ≤ M * ‖y - x‖ * ‖a‖)
    (hJ : MemLp (fun x => F x (W1p.gradient u x)) 2 ((Vol).restrict (chartNormalHalfSpace : Set E)))
    (hweak : ∀ {P : Opens E}, P ≤ D → ∀ φ : 𝓓(P, ℝ),
      ∫ x in (P : Set E), fderiv ℝ (φ : E → ℝ) x (F x (W1p.gradient u x)) = 0)
    {η ξ : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηU : ∀ x ∈ U, η x = 1)
    {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖∇ η x‖ ≤ B)
    (hηV : tsupport η ∩ (chartNormalHalfSpace : Set E) ⊆ V)
    (htV : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • e 1) V D)
    (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ∩ (chartNormalHalfSpace : Set E) ⊆ U)
    (hξW : EqOn ξ 1 W) :
    ∃ w : Wkp Vol W 2 2, Wkp.firstOrder 1 w = W1p.restrictL (hWU.trans (hUD.trans hDH)) u := by
  let J := fun x => F x (W1p.gradient u x)
  have hUH := hUD.trans hDH
  have hv : ‖e 1‖ = 1 := OrthonormalBasis.norm_eq_one e _
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg := W1p.gradient_ae_eq_of_contDiffOn lift hf₁.contDiffOn hfval
  have hLifted := exists_uniform_lifted_tangential_quotient_energies (μ := Vol)
    (show (1 : ℝ) ≤ 2 by norm_num) hv hshift hback
  simp only [ENNReal.ofReal_ofNat] at hLifted
  obtain ⟨Q, hQ, hEnergy⟩ := hLifted u lift hz hf hfc hg
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hEst := exists_weakLineDerivOn_naturalGradient_of_local_flux_difference_bounds
    (μ := Vol) (p := 2) (q := 2) (D := D) (V := V) le_rfl e hv hUH hshift hback (J := J) hm (add_nonneg hL hM)
  simp only [ENNReal.ofReal_ofNat, sub_self, zero_div, div_self (show (2 : ℝ) ≠ 0 by norm_num),
    Real.rpow_zero, Real.rpow_one, one_mul, mul_one, radialGradientPower, one_smul] at hEst
  have hweakD (φ : 𝓓(D, ℝ)) : ∫ x in (D : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ = 0 := by
    simp only [inner_gradient_eq_fderiv]
    exact hweak le_rfl φ
  have hsec (x y : E) := regularizedFlux_secants hL hM hmono hLip hSpace x y
    (W1p.gradient u x) (W1p.gradient u y)
  obtain ⟨G, hGTan, _, hG, K, _, hK⟩ := hEst u lift hz hη hηc hη01 hηU hB hgB hQ
    (hpos.mono fun t ht => hEnergy t ht) hJ hDH hVD hηV htV hweakD (fun x _ y _ => hsec x y)
  obtain ⟨T, hJTan, hT⟩ := exists_weakTangentialFlux_two_of_gradient_difference e hv hUH
    hshift (Lp.memLp (W1p.gradient u)) hJ hK (fun x _ y _ => (hsec x y).2)
  obtain ⟨hmN, htN, hspN⟩ := planar_normal_flux_readout hM hmono hLip hSpace
  let v := W1p.restrictL hUH u
  have hvG := W1p.gradient_restrictL_ae hUH u
  have hGTan' : HasWeakLineDerivOn Vol U (W1p.gradient v) G (e 1) :=
    hGTan.congr_ae hvG.symm
  rw [← W1p.restrictL_restrictL hUH hWU u]
  refine exists_Wkp_two_of_planar_regularized_tangential hUH hWU v
    (hJ.mono_measure (Measure.restrict_mono_set _ hUH)) hT hG hJTan hGTan'
    (hweak hUD) hm hM ?_ hmN htN hspN hξ hξc hξU hξW
  filter_upwards [hvG] with x hx
  rw [hx, planar_eq_normal_tangent_basis]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_of_planar_weak_flux_smooth_lift
