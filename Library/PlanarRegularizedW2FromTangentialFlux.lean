import ChartHalfSpaceW12EvenExtension
import PlanarNormalCurrentSobolev
import PlanarTangentialGradientSobolev
import PlanarW2FromCurrentSecant
import WeakSobolevCutoffAcrossInteriorFace
import NormalFluxInverseSecant

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal ContDiff Distributions InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 4700000 in
/-- Recover the full H² jet from the tangential weak regularization jets.
Only scalar normal monotonicity, a tangential Lipschitz bound and linear
spatial growth of the normal constitutive law are used for the inversion. -/
theorem exists_Wkp_two_of_planar_regularized_tangential
    {U W : Opens E} (hUH : U ≤ chartNormalHalfSpace) (hWU : W ≤ U)
    [IsFiniteMeasure ((Vol).restrict (W : Set E))]
    (u : W1p Vol U 2) {J T D : E → E}
    (hJ : MemLp J 2 ((Vol).restrict (U : Set E)))
    (hT : MemLp T 2 ((Vol).restrict (U : Set E)))
    (hD : MemLp D 2 ((Vol).restrict (U : Set E)))
    (hJTan : HasWeakLineDerivOn Vol U J T (e 1))
    (haTan : HasWeakLineDerivOn Vol U (W1p.gradient u) D (e 1))
    (hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x (J x) = 0)
    {Φ : E → ℝ → ℝ → ℝ} {m L C : ℝ} (hm : 0 < m) (hC : 0 ≤ C)
    (hφ : ∀ᵐ x ∂(Vol).restrict (U : Set E), J x 0 = Φ x (W1p.gradient u x 0) (W1p.gradient u x 1))
    (hmono : ∀ x a b t, m * |a - b| ≤ |Φ x a t - Φ x b t|)
    (htan : ∀ x a t v, |Φ x a t - Φ x a v| ≤ L * |t - v|)
    (hspace : ∀ x y a t, |Φ y a t - Φ x a t| ≤ C * ‖y - x‖ * (1 + |a| + |t|))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hSupp : tsupport η ∩ (chartNormalHalfSpace : Set E) ⊆ U) (hOne : EqOn η 1 W) :
    ∃ w : Wkp Vol W 2 2, Wkp.firstOrder 1 w = W1p.restrictL hWU u := by
  obtain ⟨j, hj⟩ := exists_W12_normal_current_of_tangential hJ hT hJTan hweak
  obtain ⟨q, hq⟩ := exists_W12_tangentialGradient_of_weakTangential u hD haTan
  obtain ⟨jH, hjH, _⟩ := exists_w1p_of_cutoff_relative_support hUH j hη hηc hSupp
  obtain ⟨qH, hqH, _⟩ := exists_w1p_of_cutoff_relative_support hUH q hη hηc hSupp
  obtain ⟨jE, hjE⟩ := exists_chartHalfSpace_W12_extension jH
  obtain ⟨qE, hqE⟩ := exists_chartHalfSpace_W12_extension qH
  let v := W1p.restrictL hWU u
  let a := fun x => W1p.gradient v x 0
  let b := fun x => W1p.gradient v x 1
  let G := fun x => W1p.value jE x = Φ x (a x) (b x) ∧ W1p.value qE x = b x
  have hν := ae_mono (Measure.restrict_mono_set Vol hWU)
  have hνH := ae_mono (Measure.restrict_mono_set Vol (hWU.trans hUH))
  have hG : ∀ᵐ x ∂(Vol).restrict (W : Set E), G x := by
    filter_upwards [hjE.filter_mono hνH, hqE.filter_mono hνH, hjH.filter_mono hνH,
      hqH.filter_mono hνH, hj.filter_mono hν, hq.filter_mono hν, hφ.filter_mono hν,
      W1p.gradient_restrictL_ae hWU u, ae_restrict_mem (μ := Vol) W.isOpen.measurableSet]
      with x hxj hxq hxjH hxqH hjx hqx hφx hvx hxW
    have hηx : η x = 1 := hOne hxW
    have hgv : W1p.gradient v x = W1p.gradient u x := hvx
    constructor
    ·
      rw [hxj, hxjH, hηx, one_mul, hjx, hφx, show a x = _ from congrArg (fun z : E => z 0) hgv,
        show b x = _ from congrArg (fun z : E => z 1) hgv]
    ·
      rw [hxq, hxqH, hηx, one_mul, hqx, show b x = _ from congrArg (fun z : E => z 1) hgv]
  let R := fun x => (C / m) * (1 + |a x| + |b x|)
  have ha : MemLp a 2 ((Vol).restrict (W : Set E)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).comp_memLp' (Lp.memLp (W1p.gradient v))
  have hb : MemLp b 2 ((Vol).restrict (W : Set E)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).comp_memLp' (Lp.memLp (W1p.gradient v))
  have hR : MemLp R 2 ((Vol).restrict (W : Set E)) := by
    exact (((memLp_const (1 : ℝ)).add (by simpa only [Real.norm_eq_abs] using ha.norm)).add
      (by simpa only [Real.norm_eq_abs] using hb.norm)).const_mul _
  refine exists_Wkp_two_of_planar_current_secant v hR hG jE qE (A := m⁻¹) (B := L / m) (hG.mono fun _ hx => hx.2) ?_
  intro x _ hx y _ hy
  have H := normalFluxInverse_secant hm hmono htan hspace x y (a x) (a y) (b x) (b y)
  change |a y - a x| ≤ m⁻¹ * |W1p.value jE y - W1p.value jE x| +
    (L / m) * |W1p.value qE y - W1p.value qE x| + ‖y - x‖ * |R x|
  have hRx : 0 ≤ R x := mul_nonneg (div_nonneg hC hm.le) (by positivity)
  rw [hx.1, hy.1, hx.2, hy.2, abs_of_nonneg hRx]
  refine H.trans_eq ?_
  dsimp only [R]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_of_planar_regularized_tangential
