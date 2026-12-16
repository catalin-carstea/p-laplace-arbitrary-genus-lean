import BoundaryNormalActualGradient
import BoundaryChartNaturalComponents
import BoundaryNormalTraceParameterCutoff
import HalfSpaceNaturalTraceGraph
import HalfSpaceNaturalGradientBoundaryC1
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev E := ChartPlane
private abbrev F := NormalPlane
local notation "Vol" => (volume : Measure E)
local notation "NVol" => (volume : Measure F)
local notation "ν" => (volume : Measure ℝ)
local notation "H" => normalHalfSpace (E := ℝ) 0
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private abbrev facePoint (y : ℝ) : F := WithLp.toLp 2 (0, y)

set_option maxHeartbeats 8200000 in
/-- The actual interior representative extends C¹ through a flat
chart face with smooth nonconstant Dirichlet data, given the actual
natural-gradient jet from the weighted weak equation. -/
theorem exists_boundaryC1_extension_of_naturalChartJet
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    (hc : c.center.val 0 = 0) {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p Vol c.domain (ENNReal.ofReal p)) {v f : E → ℝ}
    (hv : ContDiffOn ℝ 1 v c.domain)
    (hvu : (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (c.domain : Set E)] v)
    (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂(ν).restrict c.innerBoundaryWindow,
      (c.chartFractionalTraceL (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (by linarith))
        ENNReal.ofReal_ne_top u).1.1 y = f (chartToNormalPlane.symm (facePoint y)))
    {D : E → E →L[ℝ] E} {κ B : ℝ} (hκ : 0 ≤ κ) (hκ' : κ < 1) (hB : 0 ≤ B)
    (hjet : let Ω : Opens E := chartNormalHalfSpace ⊓ ⟨ball c.center.val (c.radius / 32), isOpen_ball⟩
      let N := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u
      HasWeakFDerivOn Vol Ω N D ∧ MemLp N 2 ((Vol).restrict (Ω : Set E)) ∧
        MemLp D 2 ((Vol).restrict (Ω : Set E)) ∧
        ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
          κ * ‖chartDerivativeZ (D x)‖ + B * ‖conjugateChartIso (N x)‖) :
    ∃ V : E → ℝ, ContDiffOn ℝ 1 V (ball c.center.val (c.radius / 2048)) ∧
      EqOn V v (chartNormalHalfSpace ∩ ball c.center.val (c.radius / 2048)) := by
  let i := chartToNormalPlane
  let z := i c.center.val
  let r := c.radius / 32
  let Ω : Opens E := chartNormalHalfSpace ⊓ ⟨ball c.center.val r, isOpen_ball⟩
  let O : Opens F := ⟨ball z r ∩ (H : Set F), isOpen_ball.inter (H).isOpen⟩
  let W : Opens F := ⟨ball z (r / 2) ∩ (H : Set F), isOpen_ball.inter (H).isOpen⟩
  let Oτ : Opens ℝ := ⟨ball z.snd (r / 4), isOpen_ball⟩
  have hcp := c.radius_pos
  have hr : 0 < r := div_pos hcp (by norm_num)
  have hz : z.fst = 0 := hc
  have hΩc : Ω ≤ c.domain := fun _ hx => ⟨ball_subset_ball (by dsimp [r]; linarith) hx.2, hx.1⟩
  have hOH : O ≤ H := inter_subset_right
  have hWO : W ≤ O := inter_subset_inter_left _ (ball_subset_ball (half_le_self hr.le))
  have hWH : W ≤ H := hWO.trans hOH
  have hO : (O : Set F) = i.symm ⁻¹' (Ω : Set E) := by
    ext x
    change (dist x z < r ∧ 0 < x.fst) ↔ (0 < (i.symm x) 0 ∧ dist (i.symm x) c.center.val < r)
    have hi : (i.symm x) 0 = x.fst := by
      change _ = (i (i.symm x)).fst
      rfl
    rw [hi, ← i.dist_map, i.apply_symm_apply, and_comm]
  have hp₁ : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 (by linarith)
  obtain ⟨uₙ, lift, vₙ, g, hres, hvₙ, hvEq, hg, hgc, hLg, hRead, hGR⟩ :=
    c.exists_boundaryNormal_representative_localization hp₁ ENNReal.ofReal_ne_top u hv hvu hf htrace
  have hrep : EqOn (v ∘ i.symm) vₙ O := by
    intro x hx
    have hxD : x ∈ ball z (c.radius / 4) ∩ (H : Set F) :=
      ⟨ball_subset_ball (by dsimp [r]; linarith) hx.1, hx.2⟩
    exact (hRead hxD).symm
  have hGrad := ae_boundaryNormal_gradient_of_chart_value hΩc hO u hvu (hvₙ.mono hOH) hrep
  let s := (p - 2) / 2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  let P := radialGradientPower s ∘ ∇ vₙ
  have hPc : ContinuousOn P H :=
    (continuous_radialGradientPower (by linarith : -1 < s)).comp_continuousOn
      ((InnerProductSpace.toDual ℝ F).symm.continuous.comp_continuousOn
        (hvₙ.continuousOn_fderiv_of_isOpen (H).isOpen le_rfl))
  let N := radialGradientPower s ∘ W1p.gradient u
  have hNP : (fun x => i (N (i.symm x))) =ᵐ[(NVol).restrict (O : Set F)] P := by
    filter_upwards [hGrad] with x hx
    change i (radialGradientPower s (W1p.gradient u (i.symm x))) = radialGradientPower s (∇ vₙ x)
    rw [← hx]
    simp [radialGradientPower, i]
  let χ : ContDiffBump z := ⟨r / 2, 3 * r / 4, half_pos hr, by linarith⟩
  have hχO : tsupport (χ : F → ℝ) ∩ (H : Set F) ⊆ O := by
    rw [χ.tsupport_eq]
    exact fun _ hx => ⟨closedBall_subset_ball (by dsimp [χ]; linarith) hx.1, hx.2⟩
  have hχW : EqOn (χ : F → ℝ) 1 W := fun _ hx => χ.one_of_mem_closedBall (ball_subset_closedBall hx.1)
  obtain ⟨hD, hN₂, hD₂, hI⟩ := hjet
  obtain ⟨a, b, K, C, hK, hC, _, _, ha, hb, hI'⟩ := exists_boundaryChartNatural_components
    hO hOH hWO (hPc.mono hOH) hNP hD hN₂ hD₂ hκ hκ' hB hI χ.contDiff χ.hasCompactSupport hχO hχW
  let β := fun y : ℝ => deriv (g ∘ facePoint) y
  obtain ⟨Q, M₀, L, hM, hL, hQc, hQcc, hQstrip, hQface, hQread⟩ := exists_boundaryTraceParameter_cutoff hz hr hg
  have hfaceC : ContDiffOn ℝ 1 (g ∘ facePoint) Oτ := by
    let j : ℝ →L[ℝ] F := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ)
    exact ((hg.of_le (by norm_num)).comp j.contDiff).contDiffOn
  have hTraceLift := W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofReal_ne_top 0
    hg.continuous.continuousOn hLg
  have hτ : W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 uₙ =
      W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 lift := by
    rw [map_sub, sub_eq_zero] at hres
    exact hres
  have hTraceU : (W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 uₙ : ℝ → ℝ) =ᵐ[(ν).restrict (Oτ : Set ℝ)]
      (g ∘ facePoint) := by
    rw [hτ]
    exact hTraceLift.filter_mono (ae_mono Measure.restrict_le_self)
  let Pχ := fun x => χ x • P x
  have hPχ : ContinuousOn Pχ H := χ.continuous.continuousOn.smul hPc
  have hStrip (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (r / 4)) (y : ℝ) (hy : y ∈ Oτ) :
      Pχ (WithLp.toLp 2 (t, y)) = radialGradientPower s (∇ vₙ (WithLp.toLp 2 (t, y))) := by
    have hDy : |y - z.snd| < r / 4 := by simpa [Oτ, Real.dist_eq] using hy
    have h := normalPlane_dist_le_add hz t y
    rw [abs_of_pos ht.1] at h
    have hball : WithLp.toLp 2 (t, y) ∈ closedBall z (r / 2) := by
      rw [mem_closedBall]
      linarith [ht.2]
    change χ (WithLp.toLp 2 (t, y)) • P (WithLp.toLp 2 (t, y)) = _
    rw [χ.one_of_mem_closedBall hball, one_smul]
    rfl
  have hTraceGraph := halfSpace_naturalGradient_trace_graph hp (div_pos hr (by norm_num)) uₙ a b
    hvₙ hvEq hPχ ha hb hStrip hfaceC hTraceU
  let d₀ := uₙ - lift
  let U : Opens F := ⟨ball z (r / 16) ∩ (H : Set F), isOpen_ball.inter (H).isOpen⟩
  have hUW : U ≤ W := inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hUH : U ≤ H := hUW.trans hWH
  have hVgrad := W1p.gradient_ae_eq_of_contDiffOn uₙ hvₙ hvEq
  have hGgrad := W1p.gradient_ae_eq_of_contDiffOn lift (hg.of_le (by norm_num)).contDiffOn hLg
  have hDgrad : (W1p.gradient d₀ : F → F) =ᵐ[(NVol).restrict (H : Set F)]
      (fun x => W1p.gradient uₙ x - W1p.gradient lift x) := by
    change (W1p.gradient (uₙ - lift) : F → F) =ᵐ[_] _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hActual : ∀ᵐ x ∂(NVol).restrict (U : Set F),
      WithLp.toLp 2 (W1p.value a x, W1p.value b x) =
        radialGradientPower s (W1p.gradient d₀ x + ∇ g x) := by
    have hμ := ae_mono (Measure.restrict_mono_set NVol hUH)
    filter_upwards [ha.filter_mono hμ, hb.filter_mono hμ, hVgrad.filter_mono hμ,
      hGgrad.filter_mono hμ, hDgrad.filter_mono hμ, ae_restrict_mem (μ := NVol) U.isOpen.measurableSet] with
      x hax hbx hvx hgx hdx hx
    have hχx : χ x = 1 := hχW (hUW hx)
    rw [hax, hbx, hχx, one_mul, one_mul, hdx, hgx, sub_add_cancel, hvx]
    rfl
  let ψ : ContDiffBump z := ⟨r / 16, r / 8, by positivity, by linarith⟩
  have hψO (y : ℝ) (hy : ψ (facePoint y) ≠ 0) : y ∈ Oτ := by
    have hsupp : facePoint y ∈ Function.support (ψ : F → ℝ) := hy
    rw [ψ.support_eq] at hsupp
    change dist y z.snd < r / 4
    rw [Real.dist_eq, ← normalPlane_face_dist hz y]
    exact (mem_ball.mp hsupp).trans (by dsimp [ψ]; linarith)
  have hψOne : EqOn (ψ : F → ℝ) 1 U :=
    fun _ hx => ψ.one_of_mem_closedBall (ball_subset_closedBall hx.1)
  obtain ⟨V, hVc, hV⟩ := exists_halfSpace_contDiffOne_of_naturalGradient_jet_traceGraph hp d₀ hres hz
    (show 0 < r / 16 by positivity) (show 0 < r / 4 by positivity) hM hL hK hC
    (O := Oτ) a b (show ContinuousOn (fun x => χ x * (P x).fst) H from
      χ.continuous.continuousOn.mul ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp_continuousOn hPc))
    ha (hg.of_le (by norm_num)) hQc hQcc hQstrip hQface (fun x hx => hQread x hx.1)
    hActual hTraceGraph (hI'.filter_mono (ae_mono (Measure.restrict_mono_set NVol hUW)))
    ψ.contDiff ψ.hasCompactSupport hψO hψOne
  have hrFinal : r / 16 / 4 = c.radius / 2048 := by dsimp [r]; ring
  rw [hrFinal] at hVc hV
  let U' : Opens F := ⟨ball z (c.radius / 2048) ∩ (H : Set F), isOpen_ball.inter (H).isOpen⟩
  have hU'H : U' ≤ H := inter_subset_right
  have hEqV : (vₙ : F → ℝ) =ᵐ[(NVol).restrict (U' : Set F)] V := by
    have hdVal : (W1p.value d₀ : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)]
        (fun x => W1p.value uₙ x - W1p.value lift x) := by
      change (W1p.value (uₙ - lift) : F → ℝ) =ᵐ[_] _
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
      exact Lp.coeFn_sub _ _
    have hμ := ae_mono (Measure.restrict_mono_set NVol hU'H)
    filter_upwards [hV, hdVal.filter_mono hμ, hvEq.filter_mono hμ, hLg.filter_mono hμ] with
      x hx hd₀ hv₀ hg₀
    rw [← hx, hd₀, hg₀, sub_add_cancel, hv₀]
  have hPt := Measure.eqOn_open_of_ae_eq hEqV U'.isOpen
    (hvₙ.continuousOn.mono hU'H) (hVc.continuousOn.mono inter_subset_left)
  have hNear (x : E) (hx : x ∈ ball c.center.val (c.radius / 2048)) :
      i x ∈ ball z (c.radius / 2048) := by
    change dist (i x) (i c.center.val) < c.radius / 2048
    rw [i.dist_map]
    exact mem_ball.mp hx
  refine ⟨V ∘ i, hVc.comp i.toContinuousLinearMap.contDiff.contDiffOn hNear, ?_⟩
  intro x hx
  have hi : i x ∈ U' := ⟨hNear x hx.2, by exact hx.1⟩
  have hiz : i x ∈ ball z (c.radius / 4) ∩ (H : Set F) :=
    ⟨ball_subset_ball (by linarith) hi.1, hi.2⟩
  have hReadx := hRead hiz
  change vₙ (i x) = v (i.symm (i x)) at hReadx
  rw [i.symm_apply_apply] at hReadx
  exact (hPt hi).symm.trans hReadx

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_boundaryC1_extension_of_naturalChartJet
