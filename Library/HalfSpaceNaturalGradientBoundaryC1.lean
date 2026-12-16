import HalfSpaceNaturalShearWithDistortion
import HalfSpaceReflectedDistortionContinuity
import HalfSpaceC1FromNaturalShear

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "ν" => (volume : Measure ℝ)
local notation "H" => normalHalfSpace (E := ℝ) 0
private abbrev N₀ : F := WithLp.toLp 2 (1, 0)
private abbrev N₁ : F := WithLp.toLp 2 (0, 1)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem neTopTwo : (2 : ℝ≥0∞) ≠ ⊤ := by simp

set_option maxHeartbeats 4200000 in
/-- The flat-face C¹ conclusion from the actual full natural-gradient
Sobolev jet and its trace graph, on a ball through the face. The smooth
trace is represented by a lift of the zero-trace potential residual. -/
theorem exists_halfSpace_contDiffOne_of_naturalGradient_jet_traceGraph
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p Vol H (ENNReal.ofReal p)) (hu : W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 u = 0)
    {z : F} (hz : z.fst = 0) {r R M L K C : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hM : 0 < M) (hL : 0 ≤ L) (hK : 0 < K) (hC : 0 ≤ C)
    {O : Opens ℝ} (a b : W1p Vol H 2) {A : F → ℝ} (hA : ContinuousOn A H)
    (hAv : (W1p.value a : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] A)
    {g : F → ℝ} (hg : ContDiff ℝ 1 g)
    {B : F → ℝ} (hB : ContDiff ℝ 1 B) (hBc : HasCompactSupport B) {β : ℝ → ℝ}
    (hBstrip : ∀ t ∈ Ioo (0 : ℝ) R, ∀ y ∈ O, B (WithLp.toLp 2 (t, y)) = β y)
    (hBface : ∀ x ∈ ball z r, x.fst = 0 → B x = (∇ g x).snd)
    (hB' : ∀ x ∈ ball z r ∩ (H : Set F), |B x| < M ∧ (fderiv ℝ B x) N₀ = 0 ∧ |(fderiv ℝ B x) N₁| ≤ L)
    (hNat : ∀ᵐ x ∂(Vol).restrict (ball z r ∩ (H : Set F)),
      WithLp.toLp 2 (W1p.value a x, W1p.value b x) =
        radialGradientPower ((p - 2) / 2) (W1p.gradient u x + ∇ g x))
    (hTrace : let hs : 0 ≤ (p - 2) / 2 := by linarith
      ∀ᵐ y ∂(ν).restrict (O : Set ℝ), W1p.halfSpaceTrace neTopTwo 0 b y =
        naturalTraceGraph hs (β y) (W1p.halfSpaceTrace neTopTwo 0 a y))
    (hI : ∀ᵐ x ∂(Vol).restrict (ball z r ∩ (H : Set F)),
      boundaryNaturalDistortion K C (W1p.value a x) (W1p.value b x)
        (W1p.gradient a x) (W1p.gradient b x))
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hSupp : ∀ y, ψ (WithLp.toLp 2 (0, y)) ≠ 0 → y ∈ O)
    (hOne : EqOn ψ 1 (ball z r ∩ (H : Set F))) :
    ∃ f : F → ℝ, ContDiffOn ℝ 1 f (ball z (r / 4)) ∧
      (fun x => W1p.value u x + g x) =ᵐ[(Vol).restrict (ball z (r / 4) ∩ (H : Set F))] f := by
  let W : Opens F := ⟨ball z r ∩ (H : Set F), isOpen_ball.inter (H).isOpen⟩
  have hs : 0 ≤ (p - 2) / 2 := by linarith
  obtain ⟨v, K', C', hK', hC', hvT, hvR, hI'⟩ := exists_halfSpace_naturalShear_zeroTrace_distortion
    hs hR hM hL hK hC (W := W) inter_subset_right a b hA hAv hB hBc hBstrip hB' hTrace hI hψ hψc hSupp hOne
  obtain ⟨S, hS, hSEq, hSface⟩ := exists_continuous_halfSpacePair_of_reflected_distortion
    hz hr hK' hC' a v hvT hI'
  have hsub : ball z (r / 4) ∩ (H : Set F) ⊆ (W : Set F) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have hsubH : ball z (r / 4) ∩ (H : Set F) ⊆ (H : Set F) := inter_subset_right
  have hFaceS (x : F) (hx : x ∈ ball z (r / 4)) (hx₀ : x.fst = 0) : (S x).snd = 0 := by
    have he : WithLp.toLp 2 (0, x.snd) = x := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext hx₀.symm rfl
    exact he ▸ hSface x.snd (he.symm ▸ hx)
  refine exists_halfSpace_contDiffOne_of_continuousNaturalShear hp u hu hz hg hB.continuous
    (fun x hx => hBface x (ball_subset_ball (by linarith) hx)) hS hFaceS ?_
  filter_upwards [hSEq, hvR.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub)),
    hNat.filter_mono (ae_mono (Measure.restrict_mono_set _ hsub)),
    hAv.filter_mono (ae_mono (Measure.restrict_mono_set _ hsubH))]
    with x hx hvx hnx hax
  have hnx₀ := congrArg WithLp.fst hnx
  have hnx₁ := congrArg WithLp.snd hnx
  change W1p.value a x = _ at hnx₀
  change W1p.value b x = _ at hnx₁
  rw [← hx, hvx, ← hax, hnx₀, hnx₁]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_contDiffOne_of_naturalGradient_jet_traceGraph
