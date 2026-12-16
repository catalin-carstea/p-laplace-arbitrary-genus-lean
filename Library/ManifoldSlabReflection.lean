import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti TauCeti.HalfSpaceExtension

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump (ℝ × E)]
  [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]

set_option quotPrecheck false in
local notation "P" => (𝓘(ℝ).prod 𝓘(ℝ, E))

/-- Reflect only the time variable of a function on a manifold cylinder. -/
def slabReflection (k : ℕ) (u : ℝ × B → ℝ) (q : ℝ × B) : ℝ :=
  higherReflection k (fun t ↦ u (t, q.2)) q.1

omit [TopologicalSpace B] in
theorem slabReflection_of_nonneg (k : ℕ) (u : ℝ × B → ℝ) {q : ℝ × B} (hq : 0 ≤ q.1) :
    slabReflection k u q = u q :=
  higherReflection_of_nonneg k _ hq

/-- Finite time reflection preserves finite smoothness on the signed
cylinder. The tangential parameter remains on its original manifold. -/
theorem contMDiffOn_slabReflection {n k : ℕ} (hk : n < k)
    (u : ℝ × B → ℝ) {a : ℝ}
    (hu : ContMDiffOn P 𝓘(ℝ) n u (Ico 0 a ×ˢ univ)) :
    ContMDiffOn P 𝓘(ℝ) n (slabReflection k u) (Ioo (-a) a ×ˢ univ) := by
  intro q hq
  let c := chartAt E q.2
  let v : ℝ × E → ℝ := fun p ↦ u (p.1, c.symm p.2)
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n c.symm c.target :=
    contMDiffOn_chart_symm
  have hpair : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) P n
      (fun p : ℝ × E ↦ (p.1, c.symm p.2)) (Ico 0 a ×ˢ c.target) :=
    contMDiff_fst.contMDiffOn.prodMk
      (hc.comp contMDiff_snd.contMDiffOn (fun _ hp ↦ hp.2))
  have hv : ContDiffOn ℝ n v (Ico 0 a ×ˢ c.target) := by
    have h := hu.comp hpair (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffOn
  have hr := contDiffOn_halfSpaceReflection_slab hk v c.open_target hv
  have hcs : q.2 ∈ c.source := mem_chart_source E q.2
  have hcoord : ContMDiffAt P 𝓘(ℝ, ℝ × E) n (fun p : ℝ × B ↦ (p.1, c p.2)) q := by
    have hchart : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n c c.source := contMDiffOn_chart
    have hsnd : ContMDiffAt P 𝓘(ℝ, E) n (Prod.snd : ℝ × B → B) q :=
      contMDiff_snd.contMDiffAt
    have hprod : ContMDiffAt P (𝓘(ℝ).prod 𝓘(ℝ, E)) n (fun p : ℝ × B ↦ (p.1, c p.2)) q :=
      contMDiff_fst.contMDiffAt.prodMk
        ((hchart.contMDiffAt (c.open_source.mem_nhds hcs)).comp q hsnd)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hprod
    exact hprod
  have htarget : (q.1, c q.2) ∈ Ioo (-a) a ×ˢ c.target := ⟨hq.1, c.map_source hcs⟩
  have hfa : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) n (halfSpaceReflection k v) (q.1, c q.2) :=
    (hr.contDiffAt ((isOpen_Ioo.prod c.open_target).mem_nhds htarget)).contMDiffAt
  refine ((hfa.comp q hcoord).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [continuous_snd.continuousAt.eventually (c.open_source.mem_nhds hcs)] with p hp
  change slabReflection k u p = halfSpaceReflection k v (p.1, c p.2)
  unfold slabReflection halfSpaceReflection
  simp only [v, c.left_inv hp]

end PLaplaceGenus.SurfaceExtension
