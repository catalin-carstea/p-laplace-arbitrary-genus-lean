import HalfSpaceLocalZeroTraceCutoff
import HalfSpaceWeakNaturalTraceShear
import BoundaryNaturalShearWeakDistortion
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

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

set_option maxHeartbeats 4500000 in
/-- A flat-face trace graph and signed-distortion bound give an actual
zero-trace sheared tangential Sobolev field, with a new signed-distortion
bound on the same window. -/
theorem exists_halfSpace_naturalShear_zeroTrace_distortion
    {s R M L K C : ℝ} (hs : 0 ≤ s) (hR : 0 < R) (hM : 0 < M) (hL : 0 ≤ L)
    (hK : 0 < K) (hC : 0 ≤ C) {O : Opens ℝ} {W : Opens F} (hWH : W ≤ H)
    (u v : W1p Vol H 2) {n : F → ℝ} (hn : ContinuousOn n H)
    (hN : (W1p.value u : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] n)
    {b : ℝ → ℝ} {B : F → ℝ} (hB : ContDiff ℝ 1 B) (hBc : HasCompactSupport B)
    (hBface : ∀ t ∈ Ioo (0 : ℝ) R, ∀ y ∈ O, B (WithLp.toLp 2 (t, y)) = b y)
    (hB' : ∀ x ∈ W, |B x| < M ∧ (fderiv ℝ B x) N₀ = 0 ∧ |(fderiv ℝ B x) N₁| ≤ L)
    (htrace : ∀ᵐ y ∂(ν).restrict (O : Set ℝ), W1p.halfSpaceTrace neTopTwo 0 v y =
      naturalTraceGraph hs (b y) (W1p.halfSpaceTrace neTopTwo 0 u y))
    (hI : ∀ᵐ x ∂(Vol).restrict (W : Set F),
      boundaryNaturalDistortion K C (W1p.value u x) (W1p.value v x)
        (W1p.gradient u x) (W1p.gradient v x))
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hSupp : ∀ y, ψ (WithLp.toLp 2 (0, y)) ≠ 0 → y ∈ O) (hOne : EqOn ψ 1 W) :
    ∃ w : W1p Vol H 2, ∃ K' C' : ℝ, 0 < K' ∧ 0 ≤ C' ∧
      W1p.halfSpaceTrace neTopTwo 0 w = 0 ∧
      (W1p.value w : F → ℝ) =ᵐ[(Vol).restrict (W : Set F)]
        (fun x => W1p.value v x - naturalTraceGraph hs (B x) (n x)) ∧
      ∀ᵐ x ∂(Vol).restrict (W : Set F),
        boundaryNaturalDistortion K' C' (W1p.value u x) (W1p.value w x)
          (W1p.gradient u x) (W1p.gradient w x) := by
  obtain ⟨g, hg⟩ := exists_halfSpace_weakNaturalTraceGraph hs u hB hBc
  let Fg := fun x => naturalTraceGraph hs (B x) (n x)
  have hFg : ContinuousOn Fg H := by
    change ContinuousOn ((fun q : ℝ × ℝ => naturalTraceGraph hs q.1 q.2) ∘ fun x => (B x, n x)) H
    exact (continuous_naturalTraceGraph hs).comp_continuousOn (hB.continuous.continuousOn.prodMk hn)
  have hgf : (W1p.value g : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] Fg :=
    hg.trans (hN.mono fun x hx => congrArg (naturalTraceGraph hs (B x)) hx)
  have htg := halfSpaceTrace_naturalTraceGraph hs hR u g hn hFg hN hgf
    (fun t ht y hy => by dsimp [Fg]; rw [hBface t ht y hy])
  let d := v - g
  have hdtrace : ∀ᵐ y ∂(ν).restrict (O : Set ℝ), W1p.halfSpaceTrace neTopTwo 0 d y = 0 := by
    rw [show W1p.halfSpaceTrace neTopTwo 0 d =
      (W1p.halfSpaceTrace neTopTwo 0 v) - (W1p.halfSpaceTrace neTopTwo 0 g) from map_sub _ _ _]
    filter_upwards [htrace, htg, (Lp.coeFn_sub (W1p.halfSpaceTrace neTopTwo 0 v)
      (W1p.halfSpaceTrace neTopTwo 0 g)).filter_mono (ae_mono Measure.restrict_le_self)] with y hy hgy hx
    rw [hx, Pi.sub_apply, hy, hgy, sub_self]
  obtain ⟨w, htw, hwval, hwgrad⟩ :=
    exists_halfSpace_zeroTrace_cutoff_of_local neTopTwo d hdtrace hψ hψc hSupp hWH hOne
  have hμ : (Vol).restrict (W : Set F) ≤ (Vol).restrict (H : Set F) := Measure.restrict_mono_set _ hWH
  have hdval : (W1p.value d : F → ℝ) =ᵐ[(Vol).restrict (W : Set F)]
      (fun x => W1p.value v x - Fg x) := by
    change (W1p.value (v - g) : F → ℝ) =ᵐ[_] _
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    filter_upwards [(Lp.coeFn_sub (W1p.value v) (W1p.value g)).filter_mono (ae_mono hμ),
      hgf.filter_mono (ae_mono hμ)] with x hx hgx
    rw [hx, Pi.sub_apply, hgx]
  have hdgrad : (W1p.gradient d : F → F) =ᵐ[(Vol).restrict (W : Set F)]
      (fun x => W1p.gradient v x - W1p.gradient g x) := by
    change (W1p.gradient (v - g) : F → F) =ᵐ[_] _
    rw [map_sub]
    exact (Lp.coeFn_sub (W1p.gradient v) (W1p.gradient g)).filter_mono (ae_mono hμ)
  have hDB : MemLp (fderiv ℝ B) 2 ((Vol).restrict (W : Set F)) :=
    ((hB.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hBc.fderiv ℝ)).mono_measure
      Measure.restrict_le_self
  have hI₀ : ∀ᵐ x ∂(Vol).restrict (W : Set F),
      boundaryNaturalDistortion K C (n x) (W1p.value v x) (W1p.gradient u x) (W1p.gradient v x) := by
    filter_upwards [hI, hN.filter_mono (ae_mono hμ)] with x hx hnx
    rwa [← hnx]
  obtain ⟨K', C', hK', hC', hI'⟩ := exists_ae_boundaryNaturalDistortion_shear hs hM hL hK hC
    hB.continuous.continuousOn (hn.mono hWH) (hB.contDiffOn.hasWeakFDerivOn_fderiv)
    (((W1p.hasWeakFDerivOn u).congr_ae hN).mono hWH)
    (((W1p.hasWeakFDerivOn g).congr_ae hgf).mono hWH) hDB
    ((Lp.memLp (W1p.gradient u)).mono_measure hμ)
    (((Lp.memLp (W1p.value g)).ae_eq hgf).mono_measure hμ)
    ((Lp.memLp (W1p.gradient g)).mono_measure hμ)
    ((ae_restrict_mem (μ := Vol) W.isOpen.measurableSet).mono hB') hI₀
  have hwEq := hwval.trans hdval
  have hgEq := hwgrad.trans hdgrad
  refine ⟨w, K', C', hK', hC', htw, hwEq, ?_⟩
  filter_upwards [hI', hN.filter_mono (ae_mono hμ), hwEq, hgEq] with x hx hnx hvx hgx
  rwa [hnx, hvx, hgx]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_naturalShear_zeroTrace_distortion
