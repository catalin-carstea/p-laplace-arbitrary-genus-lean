import WithinHessianChain
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 150000

open Filter Function Metric Set TauCeti
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem exists_nnReal_norm_bound {Y : Type*} [NormedAddCommGroup Y]
    {S : Set E} (hs : IsCompact S) {g : E → Y} (hg : ContinuousOn g S) :
    ∃ A : ℝ≥0, ∀ x ∈ S, ‖g x‖ ≤ A := by
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn hg
  exact ⟨A.toNNReal, fun x hx => (hA x hx).trans (Real.le_coe_toNNReal _)⟩

/-- On compact convex coordinate patches, composing with a smooth change
of variables preserves the Hölder estimate of the one-sided Hessian. -/
theorem exists_holderOnWith_secondWithin_comp_of_compact
    {S T : Set E} (hS : IsCompact S) (hT : IsCompact T)
    (hSc : Convex ℝ S) (hTc : Convex ℝ T) (hSU : UniqueDiffOn ℝ S) (hTU : UniqueDiffOn ℝ T)
    {φ : E → E} {f : E → ℝ} (hφ : ContDiffOn ℝ 3 φ S) (hf : ContDiffOn ℝ 2 f T)
    (hmaps : MapsTo φ S T) {α C : ℝ≥0} (hα : α ≤ 1)
    (hC : HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ f T) T) T) :
    ∃ A, HolderOnWith A α (fderivWithin ℝ (fderivWithin ℝ (f ∘ φ) S) S) S := by
  let L := fderivWithin ℝ φ S
  let P := fderivWithin ℝ L S
  let D := fderivWithin ℝ f T
  let Q := fderivWithin ℝ D T
  have hL : ContDiffOn ℝ 2 L S := hφ.fderivWithin hSU (by norm_num)
  have hP : ContDiffOn ℝ 1 P S := hL.fderivWithin hSU (by norm_num)
  have hD : ContDiffOn ℝ 1 D T := hf.fderivWithin hTU (by norm_num)
  have hQ : ContinuousOn Q T := hD.continuousOn_fderivWithin hTU (by norm_num)
  obtain ⟨a, ha⟩ := exists_nnReal_norm_bound hS hL.continuousOn
  obtain ⟨b, hb⟩ := exists_nnReal_norm_bound hS hP.continuousOn
  obtain ⟨d, hd⟩ := exists_nnReal_norm_bound hT hD.continuousOn
  obtain ⟨e, he⟩ := exists_nnReal_norm_bound (Y := E →L[ℝ] E →L[ℝ] ℝ) hT hQ
  obtain ⟨Kφ, hKφ⟩ := hφ.exists_lipschitzOnWith (by norm_num) hSc hS
  obtain ⟨KL, hKL⟩ := hL.exists_lipschitzOnWith (by norm_num) hSc hS
  obtain ⟨KP, hKP⟩ := hP.exists_lipschitzOnWith (by norm_num) hSc hS
  obtain ⟨KD, hKD⟩ := hD.exists_lipschitzOnWith (by norm_num) hTc hT
  have hHL := hKL.holderOnWith_of_norm_le ha hα
  have hHP := hKP.holderOnWith_of_norm_le hb hα
  have hHD := (hKD.comp hKφ hmaps).holderOnWith_of_norm_le
    (fun x hx => hd (φ x) (hmaps hx)) hα
  let CQ : ℝ≥0 := C * Kφ ^ (α : ℝ)
  have hHQ : HolderOnWith CQ α (Q ∘ φ) S := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    calc
      _ ≤ (C : ℝ) * dist (φ x) (φ y) ^ (α : ℝ) := hC.dist_le (hmaps hx) (hmaps hy)
      _ ≤ (C : ℝ) * ((Kφ : ℝ) * dist x y) ^ (α : ℝ) := by
        gcongr
        exact hKφ.dist_le_mul x hx y hy
      _ = _ := by
        rw [Real.mul_rpow Kφ.coe_nonneg dist_nonneg]
        simp [CQ, mul_assoc]
  obtain ⟨A, hA⟩ := exists_holderOnWith_composeHessianReading L P (D ∘ φ) (Q ∘ φ)
    ha hb (fun x hx => he (φ x) (hmaps hx)) (fun x hx => hd (φ x) (hmaps hx)) hHL hHP hHD hHQ
  refine ⟨A, ?_⟩
  intro x hx y hy
  rw [fderivWithin_fderivWithin_comp_eq hSU hTU (hφ.of_le (by norm_num)) hf hmaps hx,
    fderivWithin_fderivWithin_comp_eq hSU hTU (hφ.of_le (by norm_num)) hf hmaps hy]
  exact hA x hx y hy

#print axioms exists_holderOnWith_secondWithin_comp_of_compact

end PLaplaceGenus
