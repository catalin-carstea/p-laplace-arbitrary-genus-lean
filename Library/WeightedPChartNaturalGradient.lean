import FactoredWeakNaturalGradient
import WeightedChartFluxFactorBounds
import TauCeti.Analysis.Sobolev.W1p.Restriction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter Set MeasureTheory TopologicalSpace TauCeti Matrix Metric
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions ContDiff Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

local notation "Vol" => (volume : Measure Plane)

set_option maxHeartbeats 4000000 in
theorem memLp_factoredGradientFlux_of_le
    {μ : Measure Plane} {p : ℝ} (hp : 1 < p) {a : Plane → Plane}
    (ha : MemLp a (ENNReal.ofReal p) μ)
    {L : Plane → Plane →L[ℝ] Plane} (hL : AEStronglyMeasurable L μ)
    {M : ℝ} (hM : 0 ≤ M) (hLM : ∀ᵐ x ∂μ, ‖L x‖ ≤ M) :
    MemLp (fun x => factoredGradientFlux (p - 2) (L x) (a x))
      (ENNReal.ofReal (p / (p - 1))) μ := by
  have hp₁ : 0 < p - 1 := by linarith
  have hpower : MemLp (fun x => ‖a x‖ ^ (p - 1))
      (ENNReal.ofReal (p / (p - 1))) μ := by
    rw [ENNReal.ofReal_div_of_pos hp₁]
    simpa only [ENNReal.toReal_ofReal hp₁.le] using ha.norm_rpow_div (ENNReal.ofReal (p - 1))
  let K := M ^ p
  have hK : 0 ≤ K := Real.rpow_nonneg hM _
  let G := fun x => factoredGradientFlux (p - 2) (L x) (a x)
  have hLa : AEStronglyMeasurable (fun x => L x (a x)) μ :=
    (ContinuousLinearMap.apply ℝ Plane).continuous₂.comp_aestronglyMeasurable₂
      ha.aestronglyMeasurable hL
  have hR : AEStronglyMeasurable (fun x => radialGradientPower (p - 2) (L x (a x))) μ :=
    (continuous_radialGradientPower (E := Plane) (by linarith : -1 < p - 2)).comp_aestronglyMeasurable
      hLa
  have hG : AEStronglyMeasurable G μ :=
    (ContinuousLinearMap.apply ℝ Plane).continuous₂.comp_aestronglyMeasurable₂ hR
      (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hL)
  refine (hpower.const_mul K).of_le hG ?_
  filter_upwards [hLM] with x hx
  have hz : ‖L x (a x)‖ ≤ M * ‖a x‖ :=
    ((L x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have had : ‖(L x).adjoint‖ ≤ M := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hx
  have haux : ‖radialGradientPower (p - 2) (L x (a x))‖ ≤ (M * ‖a x‖) ^ (p - 1) := by
    rw [norm_radialGradientPower_of_neg_one_lt (by linarith : -1 < p - 2),
      show p - 2 + 1 = p - 1 by ring]
    exact Real.rpow_le_rpow (norm_nonneg _) hz hp₁.le
  change ‖G x‖ ≤ ‖K * ‖a x‖ ^ (p - 1)‖
  rw [Real.norm_of_nonneg (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))]
  calc
    _ ≤ M * (M * ‖a x‖) ^ (p - 1) :=
      ((L x).adjoint.le_opNorm _).trans (mul_le_mul had haux (norm_nonneg _) hM)
    _ = _ := by
      rw [Real.mul_rpow hM (norm_nonneg _)]
      change M * (M ^ (p - 1) * ‖a x‖ ^ (p - 1)) = M ^ p * ‖a x‖ ^ (p - 1)
      rw [← mul_assoc]
      conv_lhs => enter [1, 1]; rw [← Real.rpow_one M]
      rw [← Real.rpow_add_of_nonneg hM zero_le_one hp₁.le, show 1 + (p - 1) = p by ring]

private theorem exists_lipschitz_pChartFluxFactor_closedBall
    {Ω : Opens Plane} {A : Plane → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hAp : ∀ x ∈ Ω, (A x).PosDef) {z : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hKΩ : closedBall z r ⊆ Ω) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
      ‖pChartFluxFactor (A y) - pChartFluxFactor (A x)‖ ≤ Λ * ‖y - x‖ := by
  let L := fun x => pChartFluxFactor (A x)
  have hLc : ContDiffOn ℝ 1 L Ω := contDiffOn_pChartFluxFactor.comp hA
    (fun x hx => ⟨(hAp x hx).diag_pos, (hAp x hx).det_pos⟩)
  have hd := (hLc.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).norm.mono hKΩ
  obtain ⟨x₀, _, hMax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z, mem_closedBall_self hr⟩ hd
  exact ⟨‖fderiv ℝ L x₀‖, norm_nonneg (fderiv ℝ L x₀), fun x hx y hy =>
    (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (hLc.differentiableOn one_ne_zero u (hKΩ hu)).differentiableAt
        (Ω.isOpen.mem_nhds (hKΩ hu))) (fun u hu => hMax hu) hx hy⟩

set_option maxHeartbeats 10000000 in
/-- The actual weighted planar p-chart flux has an L² weak natural
gradient on each smaller interior disk in the superquadratic and
linear regimes. The only equation hypothesis is the weak flux law. -/
theorem exists_weakFDerivOn_naturalGradient_of_weak_pChartFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens Plane} {A : Plane → Mat₂} (hA : ContDiffOn ℝ 1 A Ω)
    (hAp : ∀ x ∈ Ω, (A x).PosDef)
    (u : W1p Vol Ω (ENNReal.ofReal p)) {z : Plane} {r : ℝ} (hr : 0 < r)
    (hKΩ : closedBall z r ⊆ Ω)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set Plane),
      fderiv ℝ (φ : Plane → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0) :
    let U : Opens Plane := ⟨ball z (r / 8), isOpen_ball⟩
    let N := fun x => radialGradientPower ((p - 2) / 2) (W1p.gradient u x)
    ∃ DN : Plane → Plane →L[ℝ] Plane, HasWeakFDerivOn Vol U N DN ∧
      MemLp N 2 ((Vol).restrict (U : Set Plane)) ∧ MemLp DN 2 ((Vol).restrict (U : Set Plane)) := by
  intro U N
  let L := fun x => pChartFluxFactor (A x)
  let P := ENNReal.ofReal p
  let q := ENNReal.ofReal (p / (p - 1))
  have hqc := (Real.HolderConjugate.conjExponent (show 1 < p by linarith)).symm
  let _ : q.HolderConjugate P := hqc.ennrealOfReal
  let _ : Fact (1 ≤ q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hqc.lt.le⟩
  let W : Opens Plane := ⟨ball z r, isOpen_ball⟩
  let V : Opens Plane := ⟨ball z (r / 4), isOpen_ball⟩
  let K := closedBall z (r / 2)
  let S := closedBall z (r / 8)
  have hWΩ : W ≤ Ω := ball_subset_closedBall.trans hKΩ
  have hK₁ : K ⊆ W := closedBall_subset_ball (by linarith)
  have hKV : (V : Set Plane) ⊆ K := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith))
  have hSV : S ⊆ V := closedBall_subset_ball (by linarith)
  have hUS : (U : Set Plane) ⊆ S := ball_subset_closedBall
  let u' := W1p.restrictL hWΩ u
  let ν := (Vol).restrict (W : Set Plane)
  have hLc : ContDiffOn ℝ 1 L Ω := contDiffOn_pChartFluxFactor.comp hA
    (fun x hx => ⟨(hAp x hx).diag_pos, (hAp x hx).det_pos⟩)
  obtain ⟨m, M, hm, hM, hLM⟩ := exists_pChartFluxFactor_positive_bounds (isCompact_closedBall z r)
    ⟨z, mem_closedBall_self hr.le⟩ (hA.continuousOn.mono hKΩ) (fun x hx => hAp x (hKΩ hx))
  obtain ⟨Λ, hΛ, hLL⟩ := exists_lipschitz_pChartFluxFactor_closedBall hA hAp hr.le hKΩ
  let J := fun x => factoredGradientFlux (p - 2) (L x) (W1p.gradient u' x)
  have hJ : MemLp J q ν := memLp_factoredGradientFlux_of_le (by linarith : 1 < p) (Lp.memLp (W1p.gradient u'))
    ((hLc.continuousOn.mono hWΩ).aestronglyMeasurable W.isOpen.measurableSet)
    hM (ae_restrict_of_forall_mem W.isOpen.measurableSet fun x hx => (hLM x (ball_subset_closedBall hx)).1)
  have hWeakFact : ∀ φ : 𝓓(W, ℝ), (∫ x, ⟪J x, ∇ (φ : Plane → ℝ) x⟫_ℝ ∂ν) = 0 := by
    intro φ
    let χ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hWΩ⟩
    have hχ := hweak χ
    let F := fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))
    have hvanish (x : Plane) (hx : x ∉ (W : Set Plane)) : fderiv ℝ (φ : Plane → ℝ) x (F x) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]
    have heq : (∫ x, ⟪J x, ∇ (φ : Plane → ℝ) x⟫_ℝ ∂ν) =
        ∫ x in (W : Set Plane), fderiv ℝ (φ : Plane → ℝ) x (F x) := by
      apply integral_congr_ae
      filter_upwards [W1p.gradient_restrictL_ae hWΩ u,
        ae_restrict_mem (μ := Vol) W.isOpen.measurableSet] with x hx hxW
      rw [show J x = F x from by
        dsimp [J, F, L]
        rw [hx, factoredGradientFlux_pChartFluxFactor p (hAp x (hWΩ hxW))],
        real_inner_comm]
      exact (InnerProductSpace.toDual ℝ Plane).apply_symm_apply (fderiv ℝ (φ : Plane → ℝ) x) |>
        congrArg (fun f : Plane →L[ℝ] ℝ => f (F x))
    rw [heq, setIntegral_eq_integral_of_forall_compl_eq_zero hvanish]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at hχ
    · exact hχ
    · exact fun x hx => hvanish x (fun h => hx (hWΩ h))
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hShift (i : Fin 2) : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • e i) V K := by
    have hlt : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < r / 4 := eventually_lt_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds hlt, self_mem_nhdsWithin] with t ht ht₀ x hx
    rw [mem_closedBall, dist_eq_norm]
    calc
      _ = ‖(x - z) + t • e i‖ := congrArg norm (add_sub_right_comm x (t • e i) z)
      _ ≤ ‖x - z‖ + ‖t • e i‖ := norm_add_le _ _
      _ ≤ r / 2 := by
        have hx' : ‖x - z‖ < r / 4 := by
          change x ∈ ball z (r / 4) at hx
          simpa only [mem_ball, dist_eq_norm] using hx
        simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (show 0 < t from ht₀),
          e.orthonormal.norm_eq_one, mul_one] using (by linarith : ‖x - z‖ + t ≤ r / 2)
  obtain ⟨DN, hDN, hN, hD⟩ := exists_weakFDerivOn_naturalGradient_factored_weakFlux hp
    (isCompact_closedBall z (r / 2)) hK₁ hKV (isCompact_closedBall z (r / 8)) hSV hUS e hShift
    hm hM hΛ
    (fun x hx => hLM x (closedBall_subset_closedBall (by linarith) hx))
    (fun x hx y hy => hLL x (closedBall_subset_closedBall (by linarith) hx)
      y (closedBall_subset_closedBall (by linarith) hy)) u' hJ hWeakFact
  have hUEq : (fun x => radialGradientPower ((p - 2) / 2) (W1p.gradient u' x)) =ᵐ[
      (Vol).restrict (U : Set Plane)] N := by
    have heq : (W1p.gradient u' : Plane → Plane) =ᵐ[(Vol).restrict (U : Set Plane)] W1p.gradient u :=
      ae_mono (Measure.restrict_mono_set _ (hUS.trans (hSV.trans (hKV.trans hK₁))))
        (W1p.gradient_restrictL_ae hWΩ u)
    exact heq.mono fun _ hx => congrArg _ hx
  exact ⟨DN, hDN.congr_ae hUEq, hN.ae_eq hUEq, hD⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakFDerivOn_naturalGradient_of_weak_pChartFlux
