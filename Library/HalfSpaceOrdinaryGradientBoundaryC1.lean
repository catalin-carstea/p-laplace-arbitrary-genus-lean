import HalfSpaceNaturalGradientBoundaryC1
import HalfSpaceNaturalTraceGraph
import BoundaryNormalTraceParameterCutoff
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Kernel
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
private abbrev facePoint (y : ℝ) : F := WithLp.toLp 2 (0, y)
private abbrev H := normalHalfSpace (E := ℝ) 0
local notation "Vol" => (volume : Measure F)
local notation "ν" => (volume : Measure ℝ)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

set_option maxHeartbeats 7000000 in
/-- An ordinary gradient with a square-integrable weak jet and planar
distortion gives a C¹ extension across a smooth nonconstant Dirichlet
face. The trace graph is the exponent-two graph for the gradient,
regardless of the exponent of the original elliptic equation. -/
theorem exists_halfSpace_contDiffOne_of_ordinaryGradient_jet
    {P : ℝ≥0∞} (hP : P = ENNReal.ofReal 2) [Fact (1 ≤ P)]
    (d lift : W1p Vol H P) (hd : d ∈ w1p0Submodule Vol H P)
    {z : F} (hz : z.fst = 0) {r K C : ℝ} (hr : 0 < r) (hK : 0 < K) (hC : 0 ≤ C)
    {v g : F → ℝ} (hv : ContDiffOn ℝ 1 v H) (hg : ContDiff ℝ 2 g)
    (hval : (W1p.value (d + lift) : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] v)
    (hLift : (W1p.value lift : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] g)
    (a b : W1p Vol H 2) {N : F → F} (hN : ContinuousOn N H)
    (ha : (W1p.value a : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] fun x => (N x).fst)
    (hb : (W1p.value b : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] fun x => (N x).snd)
    (hNread : EqOn N (∇ v) (ball z (r / 2) ∩ (H : Set F)))
    (hI : ∀ᵐ x ∂(Vol).restrict (ball z (r / 16) ∩ (H : Set F)),
      boundaryNaturalDistortion K C (W1p.value a x) (W1p.value b x)
        (W1p.gradient a x) (W1p.gradient b x)) :
    ∃ f : F → ℝ, ContDiffOn ℝ 1 f (ball z (r / 64)) ∧
      v =ᵐ[(Vol).restrict (ball z (r / 64) ∩ (H : Set F))] f := by
  subst P
  let O : Opens ℝ := ⟨ball z.snd (r / 4), isOpen_ball⟩
  let V := ball z (r / 16) ∩ (H : Set F)
  let h2 : (2 : ℝ) ≤ 2 := le_rfl
  have hs : ((2 : ℝ) - 2) / 2 = 0 := by ring
  have hId (x : F) : radialGradientPower (((2 : ℝ) - 2) / 2) x = x := by
    simp only [hs, radialGradientPower, Real.rpow_zero, one_smul]
  obtain ⟨Q, M, L, hM, hL, hQc, hQcc, hStripQ, hFaceQ, hReadQ⟩ :=
    exists_boundaryTraceParameter_cutoff hz hr hg
  have hG₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hfaceC : ContDiffOn ℝ 1 (g ∘ facePoint) O := by
    let j : ℝ →L[ℝ] F := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ ℝ)
    exact (hG₁.comp j.contDiff).contDiffOn
  have hdT : W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 d = 0 :=
    (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero ENNReal.ofReal_ne_top 0 d).1 hd
  have hT : W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 (d + lift) =
      W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 lift := by rw [map_add, hdT, zero_add]
  have hTraceU : (W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 (d + lift) : ℝ → ℝ) =ᵐ[(ν).restrict (O : Set ℝ)]
      (g ∘ facePoint) := by
    rw [hT]
    exact (W1p.halfSpaceTrace_apply_ae_of_continuousOn ENNReal.ofReal_ne_top 0
      hg.continuous.continuousOn hLift).filter_mono (ae_mono Measure.restrict_le_self)
  have hStrip (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (r / 4)) (y : ℝ) (hy : y ∈ O) :
      N (WithLp.toLp 2 (t, y)) = radialGradientPower (((2 : ℝ) - 2) / 2) (∇ v (WithLp.toLp 2 (t, y))) := by
    rw [hId]
    apply hNread
    have hDy : |y - z.snd| < r / 4 := by simpa [O, Real.dist_eq] using hy
    have h := normalPlane_dist_le_add hz t y
    rw [abs_of_pos ht.1] at h
    exact ⟨mem_ball.2 (by linarith [ht.2]), ht.1⟩
  have hTraceGraph := halfSpace_naturalGradient_trace_graph h2 (div_pos hr (by norm_num))
    (d + lift) a b hv hval hN ha hb hStrip hfaceC hTraceU
  have hVH : V ⊆ (H : Set F) := inter_subset_right
  have hμ := ae_mono (Measure.restrict_mono_set Vol hVH)
  have hNplateau : V ⊆ ball z (r / 2) ∩ (H : Set F) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hNV : ∀ᵐ x ∂(Vol).restrict V, WithLp.toLp 2 (W1p.value a x, W1p.value b x) =
      radialGradientPower (((2 : ℝ) - 2) / 2) (W1p.gradient d x + ∇ g x) := by
    have hSum : (W1p.gradient (d + lift) : F → F) =ᵐ[(Vol).restrict (H : Set F)]
        fun x => W1p.gradient d x + W1p.gradient lift x := by
      rw [map_add]
      exact Lp.coeFn_add _ _
    have hdg := W1p.gradient_ae_eq_of_contDiffOn (d + lift) hv hval
    have hlg := W1p.gradient_ae_eq_of_contDiffOn lift hG₁.contDiffOn hLift
    filter_upwards [ha.filter_mono hμ, hb.filter_mono hμ, hSum.filter_mono hμ, hdg.filter_mono hμ,
      hlg.filter_mono hμ, ae_restrict_mem (μ := Vol) (isOpen_ball.inter H.isOpen).measurableSet]
      with x hax hbx hsx hdx hlx hxV
    rw [hId, hax, hbx, ← hlx, ← hsx, hdx, ← hNread (hNplateau hxV)]
    rfl
  let ψ : ContDiffBump z := ⟨r / 16, r / 8, by positivity, by linarith⟩
  have hψO (y : ℝ) (hy : ψ (facePoint y) ≠ 0) : y ∈ O := by
    have h : facePoint y ∈ Function.support (ψ : F → ℝ) := hy
    rw [ψ.support_eq] at h
    change dist y z.snd < r / 4
    rw [Real.dist_eq, ← normalPlane_face_dist hz y]
    exact (mem_ball.mp h).trans (by dsimp [ψ]; linarith)
  have hψ₁ : EqOn (ψ : F → ℝ) 1 V :=
    fun _ hx => ψ.one_of_mem_closedBall (ball_subset_closedBall hx.1)
  obtain ⟨f, hf, hEq⟩ := exists_halfSpace_contDiffOne_of_naturalGradient_jet_traceGraph h2 d hdT hz
    (show 0 < r / 16 by positivity) (show 0 < r / 4 by positivity) hM hL hK hC
    (O := O) a b ((WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp_continuousOn hN) ha hG₁
    hQc hQcc hStripQ hFaceQ (fun x hx => hReadQ x hx.1)
    hNV hTraceGraph hI ψ.contDiff ψ.hasCompactSupport hψO hψ₁
  have h₀ : r / 16 / 4 = r / 64 := by ring
  rw [h₀] at hf hEq
  have hν := ae_mono (Measure.restrict_mono_set Vol
    (inter_subset_right : ball z (r / 64) ∩ (H : Set F) ⊆ (H : Set F)))
  refine ⟨f, hf, ?_⟩
  have hAdd : (W1p.value (d + lift) : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)]
      fun x => W1p.value d x + W1p.value lift x := by
    rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
    exact Lp.coeFn_add _ _
  filter_upwards [hEq, hAdd.filter_mono hν, hval.filter_mono hν, hLift.filter_mono hν] with x hx ha hv hg
  rw [← hv, ha, hg]
  exact hx

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_contDiffOne_of_ordinaryGradient_jet
