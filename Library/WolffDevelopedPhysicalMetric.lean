import WolffDevelopingBranchLocalRead
import SurfaceDevelopingCovector
import WolffIntrinsicAdaptedJacobian
import WolffOffCriticalCorrectedInputs
import Proof.WolffAdaptedChartMetric

noncomputable section

open Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The exact global adaptation and conductivity give smooth positive
weighted matrices on every actual inverse sheet. -/
theorem developingBranch_physicalMetric
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCover : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (κ Φ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hΦ : ContMDiff HS IE ∞ Φ)
    (hκI : ∀ x, Injective (mfderiv HS IE κ x)) (hΦI : ∀ x, Injective (mfderiv HS IE Φ x))
    (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    (hDet : ∀ x, 0 < (intrinsicAdaptedJacobian κ Φ x).det)
    (e : OpenPartialHomeomorph M E) (he : EqOn e Φ e.source)
    (hInt : e.source ⊆ (HS).interior M) (p : ℝ) :
    let Q := intrinsicAdaptedJacobian κ Φ ∘ e.symm
    let A (z : E) := weightedPChartMatrix p (γ (e.symm z)) ((Q z)⁻¹ᵀ * (Q z)⁻¹)
    ContDiffOn ℝ ∞ A e.target ∧ ∀ z ∈ e.target, (A z).PosDef := by
  intro Q A
  let X (z : E) := (Q z)⁻¹ᵀ * (Q z)⁻¹
  have hQ (i j : Fin 2) : ContDiffOn ℝ ∞ (fun z => Q z i j) e.target :=
    contDiffOn_developingBranch_read c hc hCover Φ hΦ hΦI e he hInt _
      (contMDiff_surfaceDevelopingDualDerivative κ hκ hκI
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp hΦ) j)
  have hQDet (z : E) (_hz : z ∈ e.target) : (Q z).det ≠ 0 := (hDet (e.symm z)).ne'
  have hX : ContDiffOn ℝ ∞ X e.target :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 (contDiffOn_adaptedChartMetric Q hQ hQDet i)
  exact correctedWeightedPChartMatrix_smooth_posDef (Ω := ⟨e.target,e.open_target⟩)
    (contDiffOn_developingBranch_read c hc hCover Φ hΦ hΦI e he hInt γ hγ)
    (fun z _ => hγpos (e.symm z)) hX (fun z hz => adaptedChartMetric_posDef (hQDet z hz))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.developingBranch_physicalMetric
