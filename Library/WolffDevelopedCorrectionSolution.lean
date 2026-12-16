import WolffIntrinsicAdaptedJacobian
import WolffOffCriticalBootstrap

noncomputable section

open Function Matrix MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions Gradient Manifold Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The smooth physical correction with its tested developed chart equations.
The original developing map and conductivity remain visible for the pullback
to the original metric. -/
structure DevelopedCorrectionSolution
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (p : ℝ) (κ : M → E) (γ : M → ℝ) where
  phase : M → E
  phase_smooth : ContMDiff HS IE ∞ phase
  phase_immersive : ∀ x, Injective (mfderiv HS IE phase x)
  phase_pos : ∀ x, 0 < (intrinsicAdaptedJacobian κ phase x).det
  domain : Opens M
  domain_interior : (domain : Set M) ⊆ (HS).interior M
  regular : Opens M
  regular_subset : regular ≤ domain
  value : M → ℝ
  value_C1 : ContMDiffOn HS IR 1 value domain
  value_smooth : ContMDiffOn HS IR ∞ value regular
  noncritical : ∀ x ∈ regular, mfderiv HS IR value x ≠ 0
  sheet : ι → OpenPartialHomeomorph M E
  source_subset : ∀ i, (sheet i).source ⊆ domain
  source_cover : (domain : Set M) ⊆ ⋃ i, (sheet i).source
  sheet_phase : ∀ i, EqOn (sheet i) phase (sheet i).source
  weak : ∀ i (f : 𝓓({carrier := (sheet i).target, is_open' := (sheet i).open_target},ℝ)),
    (∫ z in (sheet i).target, fderiv ℝ (f : E → ℝ) z
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ ((sheet i).symm z))
        ((intrinsicAdaptedJacobian κ phase ((sheet i).symm z))⁻¹ᵀ *
          (intrinsicAdaptedJacobian κ phase ((sheet i).symm z))⁻¹))
        (WithLp.ofLp (gradient (value ∘ (sheet i).symm) z))))) = 0

end PLaplaceGenus.Wolff
