import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace PLaplaceGenus

/-- A smooth cutoff on `ℝ²`, equal to `1` near a compact `K` and vanishing outside a compact
`K' ⊆ W` (`W` open). -/
theorem exists_strip_cutoff {K W : Set (ℝ × ℝ)} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) :
    ∃ χ : ℝ × ℝ → ℝ, ∃ K' : Set (ℝ × ℝ), ContDiff ℝ 2 χ ∧ IsCompact K' ∧ K' ⊆ W ∧
      (∀ p ∈ K, χ =ᶠ[𝓝 p] fun _ => 1) ∧ ∀ p ∉ K', χ p = 0 := by
  obtain ⟨K', hK'c, hKK', hK'W⟩ := exists_compact_between hK hW hKW
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℝ × ℝ)) (n := 2) hK.isClosed hKK'
  refine ⟨f, K', contMDiff_iff_contDiff.1 f.contMDiff, hK'c, hK'W, fun p hp => ?_, hf0⟩
  exact (hf1.filter_mono (nhds_le_nhdsSet hp))

/-- **Globalization of a strip coefficient.** If `f` is `C¹` on an open `W ⊇ K` (`K` compact),
the cutoff product `χ f` is globally `C¹` and agrees with `f` near every point of `K`. -/
theorem contDiff_cutoff_mul {K W K' : Set (ℝ × ℝ)} {χ : ℝ × ℝ → ℝ} (hW : IsOpen W)
    (hχ : ContDiff ℝ 2 χ) (hK' : IsCompact K') (hK'W : K' ⊆ W) (hχ0 : ∀ p ∉ K', χ p = 0)
    (hχ1 : ∀ p ∈ K, χ =ᶠ[𝓝 p] fun _ => 1) {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ 1 f W) :
    ContDiff ℝ 1 (fun q => (χ q : ℂ) * f q) ∧
      ∀ p ∈ K, (fun q => (χ q : ℂ) * f q) =ᶠ[𝓝 p] f := by
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ W
    · have hc : ContDiffAt ℝ 1 (fun q => (χ q : ℂ)) p :=
        (Complex.ofRealCLM.contDiff.comp (hχ.of_le (by simp))).contDiffAt
      exact hc.mul (hf.contDiffAt (hW.mem_nhds hp))
    · have hpK : p ∉ K' := fun h => hp (hK'W h)
      have hev : (fun q => (χ q : ℂ) * f q) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hpK] with q hq
        rw [hχ0 q hq]; simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [hχ1 p hp] with q hq
    rw [hq]; simp

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_strip_cutoff
#print axioms PLaplaceGenus.contDiff_cutoff_mul
