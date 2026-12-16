import WolffSolveSignedCarrier
import WolffSolvePreparedFamily

noncomputable section

set_option maxHeartbeats 12000000
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)] [ConnectedSpace M]

/-- Solve the developed weighted equation on a signed carrier inside the
domain of the supplied developing immersion. -/
theorem Data.exists_solveSignedCarrier
    (d : Data M) {p : ℝ} (hp : 1 < p)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (γ : U → ℝ) (hγ : ContMDiff IA IR ∞ γ) (hγpos : ∀ y, 0 < γ y) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hSU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space)),
      let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
      letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
      letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
      letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
      let jU (x : S) : U := ⟨x.val,hSU x.property⟩
      ∃ (s : Finset S) (c : s → RelativelyCompactSurfaceChart S)
        (sol : DevelopedCorrectionSolution (ι := s) p (κ ∘ jU) (γ ∘ jU)),
        IsCompact S ∧ (∀ i, (c i).chart ∈ atlas H S) ∧ (⋃ i, (c i).innerSource) = univ ∧
        ContMDiff HS IA ∞ (κ ∘ jU) ∧ (∀ x, Injective (mfderiv HS IA (κ ∘ jU) x)) ∧
        ContMDiff HS IR ∞ (γ ∘ jU) ∧ (∀ x, 0 < γ (jU x)) ∧
        range d.inclusion ⊆ Subtype.val '' (sol.regular : Set S) := by
  have solve : PreparedDevelopedFamilySolver := @exists_solvePreparedDevelopedFamily
  exact d.exists_solveSignedCarrier_of_preparedSolver solve hp U hU κ hκ hImm γ hγ hγpos

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_solveSignedCarrier
