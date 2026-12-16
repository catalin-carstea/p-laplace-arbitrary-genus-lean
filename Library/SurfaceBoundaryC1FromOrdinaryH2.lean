import HalfSpaceOrdinaryPotentialLocalization
import HalfSpaceOrdinaryGradientBoundaryC1
import BoundaryNormalActualGradient
import BoundaryChartNaturalComponents
import FlatChartRecoveryGeometry
import WkpTwoIsometryTransfer

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev E := ChartPlane
private abbrev F := NormalPlane
private abbrev facePoint (y : ℝ) : F := WithLp.toLp 2 (0, y)
private abbrev H := normalHalfSpace (E := ℝ) 0
private abbrev i := chartToNormalPlane
local notation "Vol" => (volume : Measure E)
local notation "NVol" => (volume : Measure F)
local notation "ν" => (volume : Measure ℝ)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 8700000 in
/-- The ordinary Hessian jet of the actual singular-range potential
feeds the flat-face reflection and Sobolev trace argument through the
exponent-two ordinary-gradient trace graph. -/
theorem exists_boundaryC1_extension_of_ordinaryH2
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    (hc : c.center.val 0 = 0) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : W1p Vol c.domain p) {v f : E → ℝ} (hv : ContDiffOn ℝ 1 v c.domain)
    (hvu : (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (c.domain : Set E)] v)
    (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂(ν).restrict c.innerBoundaryWindow,
      (c.chartFractionalTraceL hp hpTop u).1.1 y = f (i.symm (facePoint y)))
    (w : Wkp Vol (flatChartHalfBall c.center.val (c.radius / 32)) 2 2)
    (hw : (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (flatChartHalfBall c.center.val (c.radius / 32) : Set E)]
      W1p.value u)
    (hG : (W1p.gradient (Wkp.firstOrder 1 w) : E → E) =ᵐ[
      (Vol).restrict (flatChartHalfBall c.center.val (c.radius / 32) : Set E)] W1p.gradient u)
    {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d)
    (hDist : ∀ᵐ x ∂(Vol).restrict (flatChartHalfBall c.center.val (c.radius / 32) : Set E),
      ‖chartDerivativeBarZ (Wkp.iteratedGradient 1 w x)‖ ≤
        k * ‖chartDerivativeZ (Wkp.iteratedGradient 1 w x)‖ +
          d * ‖conjugateChartIso (W1p.gradient (Wkp.firstOrder 1 w) x)‖) :
    let O := ball (i c.center.val) (c.radius / 4096)
    ∃ F₀ : F → ℝ, ContDiffOn ℝ 1 F₀ O ∧
      ∀ᵐ q ∂(Vol).restrict (c.domain : Set E), i q ∈ O → W1p.value u q = F₀ (i q) := by
  intro O
  let z := i c.center.val
  let r := c.radius / 64
  have hr : 0 < r := div_pos c.radius_pos (by norm_num)
  have hz : z.fst = 0 := hc
  let U := flatChartHalfBall c.center.val (c.radius / 32)
  let UN : Opens F := ⟨ball z (c.radius / 32), isOpen_ball⟩ ⊓ H
  let V : Opens F := ⟨ball z (r / 16), isOpen_ball⟩ ⊓ H
  have hUNH : UN ≤ H := inf_le_right
  have hVUN : V ≤ UN := inter_subset_inter_left _ (ball_subset_ball (by dsimp [r]; linarith [c.radius_pos]))
  have hUc : U ≤ c.domain := fun _ hx =>
    ⟨ball_subset_ball (by linarith [c.radius_pos]) hx.2, hx.1⟩
  have hUN : (UN : Set F) = i.symm ⁻¹' (U : Set E) := flatNormalHalfBall_preimage _ _
  obtain ⟨uN, lift, vN, g, hres, hvN, hvalN, hg, hgc, hgVal, hRead, _⟩ :=
    c.exists_boundaryNormal_representative_localization hp hpTop u hv hvu hf htrace
  have hzN : uN - lift ∈ w1p0Submodule NVol H p :=
    (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero hpTop 0 (uN - lift)).2 hres
  have hEqN : EqOn (v ∘ i.symm) vN UN := by
    intro x hx
    exact (hRead ⟨ball_subset_ball (by linarith [c.radius_pos]) hx.1, hx.2⟩).symm
  have hGread := ae_boundaryNormal_gradient_of_chart_value hUc hUN u hvu (hvN.mono hUNH) hEqN
  have hMP : MeasurePreserving i.symm ((NVol).restrict (UN : Set F)) ((Vol).restrict (U : Set E)) := by
    rw [hUN]
    exact i.symm.measurePreserving.restrict_preimage U.isOpen.measurableSet
  obtain ⟨wN, hw₁, _⟩ := exists_Wkp_two_of_linearIsometryEquiv i.symm hUN w
  have hwN : (Wkp.value 2 wN : F → ℝ) =ᵐ[(NVol).restrict (UN : Set F)] W1p.value uN := by
    rw [← Wkp.value_firstOrder 1 wN, hw₁]
    have hW := W1p.value_compAffineIsometryEquivL_ae i.symm.toAffineIsometryEquiv hUN (Wkp.firstOrder 1 w)
    rw [Wkp.value_firstOrder] at hW
    filter_upwards [hW, hMP.quasiMeasurePreserving.ae_eq_comp hw,
      hMP.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hUc hvu),
      ae_restrict_of_ae_restrict_of_subset hUNH hvalN,
      ae_restrict_mem (μ := NVol) UN.isOpen.measurableSet] with x hx ha hb hc hxU
    have he : v (i.symm x) = vN x := hEqN hxU
    change _ = W1p.value uN x
    rw [hx]
    change Wkp.value 2 w (i.symm x) = W1p.value uN x
    rw [show Wkp.value 2 w (i.symm x) = W1p.value u (i.symm x) from ha,
      show W1p.value u (i.symm x) = v (i.symm x) from hb, he, hc]
  let ζ : ContDiffBump z := ⟨r, 3 * r / 2, hr, by linarith⟩
  have hζU : (H : Set F) ∩ tsupport (ζ : F → ℝ) ⊆ UN := by
    rw [ζ.tsupport_eq]
    exact fun _ hx => ⟨closedBall_subset_ball (by dsimp [ζ, r]; linarith [c.radius_pos]) hx.2, hx.1⟩
  obtain ⟨b₀, l₀, hb₀, hv₂, hvVal, hl₀⟩ := exists_halfSpace_localized_ordinary_potential
    hUNH uN lift hzN hvN hvalN hg hgc hgVal wN hwN
    (isCompact_closedBall z (c.radius / 32)) (fun _ hx => ball_subset_closedBall hx.1)
    ζ.contDiff ζ.hasCompactSupport hζU
  let v₂ := fun x => ζ x * (vN x - g x) + g x
  have hV₂ : EqOn v₂ vN (ball z r ∩ (H : Set F)) := by
    intro x hx
    change ζ x * (vN x - g x) + g x = vN x
    rw [ζ.one_of_mem_closedBall (ball_subset_closedBall hx.1), one_mul, sub_add_cancel]
  let N := (W1p.gradient (Wkp.firstOrder 1 w) : E → E)
  let D := (Wkp.iteratedGradient 1 w : E → E →L[ℝ] E)
  have hD : HasWeakFDerivOn Vol U N D := by
    simpa only [N, D, Wkp.gradient_firstOrder_one] using Wkp.hasWeakFDerivOn_iteratedGradient 0 w
  have hP : ContinuousOn (∇ vN) H :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp_continuousOn
      (hvN.continuousOn_fderiv_of_isOpen H.isOpen le_rfl)
  have hNP : (fun x => i (N (i.symm x))) =ᵐ[(NVol).restrict (UN : Set F)] ∇ vN := by
    filter_upwards [hMP.quasiMeasurePreserving.ae_eq_comp hG, hGread] with x hx hy
    change i (N (i.symm x)) = ∇ vN x
    have h : N (i.symm x) = W1p.gradient u (i.symm x) := hx
    rw [h, hy]
  let χ : ContDiffBump z := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  have hχU : tsupport (χ : F → ℝ) ∩ (H : Set F) ⊆ UN := by
    rw [χ.tsupport_eq]
    exact fun _ hx => ⟨closedBall_subset_ball (by dsimp [χ, r]; linarith [c.radius_pos]) hx.1, hx.2⟩
  have hχV : EqOn (χ : F → ℝ) 1 V := fun _ hx =>
    χ.one_of_mem_closedBall (ball_subset_closedBall (ball_subset_ball (show r / 16 ≤ r / 2 by linarith) hx.1))
  obtain ⟨a, b, K, C, hK, hC, _, _, ha, hb, hI⟩ := exists_boundaryChartNatural_components
    hUN hUNH hVUN (hP.mono hUNH) hNP hD (Lp.memLp _) (Lp.memLp _) hk hk₁ hd hDist
    χ.contDiff χ.hasCompactSupport hχU hχV
  let Pχ := fun x => χ x • ∇ vN x
  have hPχ : ContinuousOn Pχ H := χ.continuous.continuousOn.smul hP
  have hPχread : EqOn Pχ (∇ v₂) (ball z (r / 2) ∩ (H : Set F)) := by
    intro x hx
    have hxR : x ∈ ball z r ∩ (H : Set F) := ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
    have he := Filter.eventuallyEq_of_mem ((isOpen_ball.inter H.isOpen).mem_nhds hxR) hV₂
    have hGrad : ∇ v₂ x = ∇ vN x :=
      congrArg (InnerProductSpace.toDual ℝ F).symm he.fderiv_eq
    change χ x • ∇ vN x = _
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx.1), one_smul, hGrad]
  obtain ⟨F₀, hF₀, hFRead⟩ := exists_halfSpace_contDiffOne_of_ordinaryGradient_jet
    (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num) b₀ l₀ hb₀ hz hr hK hC hv₂ hg hvVal hl₀ a b
    hPχ ha hb hPχread hI
  have hR : r / 64 = c.radius / 4096 := by dsimp [r]; ring
  rw [hR] at hF₀ hFRead
  let P : Set F := O ∩ H
  have hVO : (v ∘ i.symm) =ᵐ[(NVol).restrict P] F₀ := by
    have he : EqOn (v ∘ i.symm) v₂ P := by
      intro x hx
      have hx₀ : x ∈ ball z r ∩ (H : Set F) :=
        ⟨ball_subset_ball (by dsimp [r]; linarith [c.radius_pos]) hx.1, hx.2⟩
      rw [hV₂ hx₀]
      exact (hRead ⟨ball_subset_ball (by dsimp [r]; linarith [c.radius_pos]) hx₀.1, hx.2⟩).symm
    exact EventuallyEq.trans (ae_restrict_of_forall_mem (μ := NVol) (isOpen_ball.inter H.isOpen).measurableSet he) hFRead
  have hMpWhole : MeasurePreserving (i : E → F) (Vol) (NVol) := i.measurePreserving
  have hPull := hMpWhole.quasiMeasurePreserving.ae ((ae_restrict_iff' (isOpen_ball.inter H.isOpen).measurableSet).1 hVO)
  refine ⟨F₀, hF₀, ?_⟩
  filter_upwards [hvu, ae_restrict_of_ae hPull, ae_restrict_mem (μ := Vol) (c.domain).isOpen.measurableSet]
    with x hx hy hxD hxO
  have hxH : i x ∈ H := by exact hxD.2
  have he := hy (show i x ∈ P from ⟨hxO, hxH⟩)
  change v (i.symm (i x)) = F₀ (i x) at he
  rw [hx, ← he, i.symm_apply_apply]

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_boundaryC1_extension_of_ordinaryH2
