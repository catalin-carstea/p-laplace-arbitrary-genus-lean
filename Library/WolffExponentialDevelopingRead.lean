import WolffDevelopingCorrectedC1
import WolffExponentialRepresentativeC1

noncomputable section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Add the common approximate background to a scalar correction with
matching developed-chart values. -/
theorem exists_developingCorrected_contMDiffOn_one_of_correction
    {D : Opens M} (hD : Nonempty D) {ν : Measure D}
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) 1 κ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    {h : ℝ} (R : ι → E → ℝ)
    (hCorrection : ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f D ∧
      ∀ i x, x ∈ ((e i).subtypeRestr hD).target → f (A.read i x) = R i x)
    (u₀ : M → ℝ) (hu₀ : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u₀ D)
    (bg : ι → E → ℝ)
    (hbg : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u₀ (A.read i x) = bg i x) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D ∧
      ∀ i x, x ∈ ((e i).subtypeRestr hD).target →
        u (A.read i x) = bg i x + Real.exp (x 0 / h) * R i x := by
  obtain ⟨f, hf, hChart⟩ := hCorrection
  let u (y : M) := u₀ y + Real.exp (κ y 0 / h) * f y
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ContMDiff I 𝓘(ℝ, ℝ) 1 (π ∘ κ) := π.contDiff.contMDiff.comp hκ
  refine ⟨u, contMDiffOn_one_exponential_reconstruction hf hu₀ hp.contMDiffOn, ?_⟩
  intro i x hx
  have hxe : x ∈ (e i).target := by
    rw [developingBranch_subtypeRestr_target] at hx
    exact hx.1
  have hSrc : (A.read i x : M) ∈ (e i).source := hRead i x hx ▸ (e i).map_target hxe
  have hκx : κ (A.read i x : M) = x := by
    rw [← he i hSrc, hRead i x hx, (e i).right_inv hxe]
  change u₀ (A.read i x) + Real.exp (κ (A.read i x : M) 0 / h) * f (A.read i x) = _
  rw [hbg i x hx, hκx, hChart i x hx]


#print axioms exists_developingCorrected_contMDiffOn_one_of_correction
end PLaplaceGenus.Wolff
