import HalfSpaceZeroTraceC1FromGradient
import BoundaryNaturalTraceInverse
import NaturalTraceGraphContinuity

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "H" => normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 2600000 in
/-- Invert the continuous reflected and sheared natural field. Subtracting
the prescribed smooth lift leaves a continuous gradient with vanishing
tangential face values, so its zero-trace residual has a C¹ extension. -/
theorem exists_halfSpace_contDiffOne_of_continuousNaturalShear
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : W1p Vol H (ENNReal.ofReal p)) (hu : W1p.halfSpaceTrace ENNReal.ofReal_ne_top 0 u = 0)
    {z : F} (hz : z.fst = 0) {r : ℝ}
    {g : F → ℝ} (hg : ContDiff ℝ 1 g) {B : F → ℝ} (hB : Continuous B)
    (hFaceB : ∀ x ∈ ball z r, x.fst = 0 → B x = (∇ g x).snd)
    {S : F → F} (hS : Continuous S)
    (hFaceS : ∀ x ∈ ball z r, x.fst = 0 → (S x).snd = 0)
    (hEq : let hs : 0 ≤ (p - 2) / 2 := by linarith
      ∀ᵐ x ∂(Vol).restrict (ball z r ∩ (H : Set F)),
        let v := radialGradientPower ((p - 2) / 2) (W1p.gradient u x + ∇ g x)
        S x = WithLp.toLp 2 (v.fst, v.snd - naturalTraceGraph hs (B x) v.fst)) :
    ∃ f : F → ℝ, ContDiffOn ℝ 1 f (ball z r) ∧
      (fun x => W1p.value u x + g x) =ᵐ[(Vol).restrict (ball z r ∩ (H : Set F))] f := by
  let s := (p - 2) / 2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  let V := fun x => WithLp.toLp 2 ((S x).fst, (S x).snd + naturalTraceGraph hs (B x) (S x).fst)
  let A := fun x => inverseNaturalPower p (V x) - ∇ g x
  have hG : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hSF : Continuous (fun x => (S x).fst) := (WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp hS
  have hST : Continuous (fun x => (S x).snd) := (WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp hS
  have hGraph : Continuous (fun x => naturalTraceGraph hs (B x) (S x).fst) := by
    change Continuous ((fun q : ℝ × ℝ => naturalTraceGraph hs q.1 q.2) ∘ fun x => (B x, (S x).fst))
    exact (continuous_naturalTraceGraph hs).comp (hB.prodMk hSF)
  have hV : Continuous V :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous).comp (hSF.prodMk (hST.add hGraph))
  have hInv : Continuous (inverseNaturalPower (E := F) p) := by
    apply continuous_radialGradientPower
    linarith [inv_pos.mpr (show 0 < s + 1 by linarith)]
  have hA : Continuous A := (hInv.comp hV).sub hG
  have hAE : (W1p.gradient u : F → F) =ᵐ[(Vol).restrict (ball z r ∩ (H : Set F))] A := by
    filter_upwards [hEq] with x hx
    let v := radialGradientPower s (W1p.gradient u x + ∇ g x)
    change S x = WithLp.toLp 2 (v.fst, v.snd - naturalTraceGraph hs (B x) v.fst) at hx
    have hVx : V x = v := by
      dsimp only [V]
      rw [hx]
      change WithLp.toLp 2 (v.fst, v.snd - naturalTraceGraph hs (B x) v.fst +
        naturalTraceGraph hs (B x) v.fst) = v
      rw [sub_add_cancel]
      rfl
    change W1p.gradient u x = inverseNaturalPower p (V x) - ∇ g x
    rw [hVx]
    change W1p.gradient u x = radialGradientPower ((s + 1)⁻¹ - 1)
      (radialGradientPower s (W1p.gradient u x + ∇ g x)) - ∇ g x
    rw [radialGradientPower_inverse (show -1 < s by linarith), add_sub_cancel_right]
  have hAface (x : F) (hx : x ∈ ball z r) (hx₀ : x.fst = 0) : (A x).snd = 0 := by
    have hVx : V x = WithLp.toLp 2 ((S x).fst, naturalTraceGraph hs (B x) (S x).fst) := by
      dsimp only [V]
      rw [hFaceS x hx hx₀, zero_add]
    change (inverseNaturalPower p (V x)).snd - (∇ g x).snd = 0
    rw [hVx, inverseNaturalPower_snd_of_naturalTraceGraph hp, hFaceB x hx hx₀, sub_self]
  obtain ⟨f, hf, hfEq⟩ := exists_halfSpace_zeroTrace_contDiffOne_of_continuous_gradient
    ENNReal.ofReal_ne_top u hu hz hA hAE hAface
  exact ⟨f + g, hf.add hg.contDiffOn, hfEq.mono fun x hx => congrArg (fun y => y + g x) hx⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_contDiffOne_of_continuousNaturalShear
