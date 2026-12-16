import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Support

open Filter Set TopologicalSpace Function
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth cutoff preserves the regularity of a local representative
where its support meets the larger domain. -/
theorem contDiffOn_smul_of_relative_support {n : ℕ∞ω} {ψ : E → ℝ} {f : E → F}
    {O H : Opens E} (hψ : ContDiff ℝ n ψ) (hf : ContDiffOn ℝ n f O)
    (hSupp : tsupport ψ ∩ (H : Set E) ⊆ O) :
    ContDiffOn ℝ n (fun x => ψ x • f x) H := by
  intro x hx
  by_cases h : x ∈ tsupport ψ
  · have hxO := hSupp ⟨h, hx⟩
    exact (hψ.contDiffAt.smul (hf.contDiffAt (O.isOpen.mem_nhds hxO))).contDiffWithinAt
  · have he : (fun y => ψ y • f y) =ᶠ[𝓝 x] (0 : E → F) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds h] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact ((contDiffAt_const : ContDiffAt ℝ n (0 : E → F) x).congr_of_eventuallyEq he).contDiffWithinAt

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_smul_of_relative_support
