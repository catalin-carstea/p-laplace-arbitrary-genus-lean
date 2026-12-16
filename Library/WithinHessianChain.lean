import HessianOverlapTransportBound
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.MetricSpace.Holder

noncomputable section

set_option maxHeartbeats 1700000

open Function Metric Set TauCeti
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative chain rule within one-sided coordinate sets of
unique differentiability. -/
theorem fderivWithin_fderivWithin_comp_eq
    {S T : Set E} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {φ : E → E} {f : E → ℝ} (hφ : ContDiffOn ℝ 2 φ S) (hf : ContDiffOn ℝ 2 f T)
    (hmaps : MapsTo φ S T) {x : E} (hx : x ∈ S) :
    fderivWithin ℝ (fderivWithin ℝ (f ∘ φ) S) S x =
      composeHessianReading (fderivWithin ℝ φ S x)
        (fderivWithin ℝ (fderivWithin ℝ φ S) S x)
        (fderivWithin ℝ f T (φ x))
        (fderivWithin ℝ (fderivWithin ℝ f T) T (φ x)) := by
  let D := fderivWithin ℝ φ S
  let F := fderivWithin ℝ f T
  have hd (y : E) (hy : y ∈ S) := hφ.differentiableOn (by norm_num) y hy
  have hfD := hf.fderivWithin hT (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))
  have hφD := hφ.fderivWithin hS (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))
  have hFirst : EqOn (fderivWithin ℝ (f ∘ φ) S) (fun y => (F (φ y)).comp (D y)) S := by
    intro y hy
    exact fderivWithin_comp y (hf.differentiableOn (by norm_num) (φ y) (hmaps hy)) (hd y hy)
      hmaps (hS y hy)
  have h1 : HasFDerivWithinAt (F ∘ φ)
      ((fderivWithin ℝ F T (φ x)).comp (D x)) S x :=
    ((hfD.differentiableOn (by norm_num) (φ x) (hmaps hx)).hasFDerivWithinAt).comp x
      (hd x hx).hasFDerivWithinAt hmaps
  have h2 : HasFDerivWithinAt D (fderivWithin ℝ D S x) S x :=
    (hφD.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  have h := ((h1.clm_comp h2).congr hFirst (hFirst hx)).fderivWithin (hS x hx)
  ext u v
  have he := DFunLike.congr_fun (DFunLike.congr_fun h u) v
  simpa [D, F, add_comm] using he

/-- Hölder bounds for the Hessian chain-rule terms follow from bounded
derivative fields and Hölder bounds for their differences. -/
theorem exists_holderOnWith_composeHessianReading
    {S : Set E} {α : ℝ≥0}
    (L : E → E →L[ℝ] E) (P : E → E →L[ℝ] E →L[ℝ] E)
    (D : E → E →L[ℝ] ℝ) (Q : E → E →L[ℝ] E →L[ℝ] ℝ)
    {a b M N CL CP CD CQ : ℝ≥0}
    (ha : ∀ x ∈ S, ‖L x‖ ≤ a) (hb : ∀ x ∈ S, ‖P x‖ ≤ b)
    (hM : ∀ x ∈ S, ‖Q x‖ ≤ M) (hN : ∀ x ∈ S, ‖D x‖ ≤ N)
    (hL : HolderOnWith CL α L S) (hP : HolderOnWith CP α P S)
    (hD : HolderOnWith CD α D S) (hQ : HolderOnWith CQ α Q S) :
    ∃ C, HolderOnWith C α (fun x => composeHessianReading (L x) (P x) (D x) (Q x)) S := by
  let c : ℝ := (a : ℝ) ^ 2 * CQ + 2 * (M : ℝ) * a * CL + (b : ℝ) * CD + (N : ℝ) * CP
  have hnon : 0 ≤ c := by unfold c; positivity
  refine ⟨c.toNNReal, HolderOnWith.of_dist_le ?_⟩
  intro x hx y hy
  have hq := hQ.dist_le hx hy
  have hl := hL.dist_le hx hy
  have hd := hD.dist_le hx hy
  have hp := hP.dist_le hx hy
  rw [dist_eq_norm] at hq hl hd hp ⊢
  rw [Real.coe_toNNReal _ hnon]
  calc
    _ ≤ (a : ℝ) ^ 2 * ‖Q x - Q y‖ + 2 * M * a * ‖L x - L y‖ +
        b * ‖D x - D y‖ + N * ‖P x - P y‖ :=
      norm_composeHessianReading_sub_le _ _ _ _ _ _ _ _ a.coe_nonneg b.coe_nonneg
        M.coe_nonneg N.coe_nonneg (ha x hx) (ha y hy) (hb x hx) (hM y hy) (hN y hy)
    _ ≤ (a : ℝ) ^ 2 * ((CQ : ℝ) * dist x y ^ (α : ℝ)) +
        2 * M * a * ((CL : ℝ) * dist x y ^ (α : ℝ)) +
        b * ((CD : ℝ) * dist x y ^ (α : ℝ)) + N * ((CP : ℝ) * dist x y ^ (α : ℝ)) := by
      gcongr
    _ = _ := by unfold c; ring

#print axioms fderivWithin_fderivWithin_comp_eq
#print axioms exists_holderOnWith_composeHessianReading

end PLaplaceGenus
