import WolffPreparedGraphSolve
import WolffActualCorrectionRemainder
import SurfaceDevelopingTestHilbert

noncomputable section

set_option maxHeartbeats 650000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "Mat" => (Fin 2 × Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M]

set_option linter.defProp false in
/-- The actual full-disc estimates and tested inverse produce the correction,
its restricted remainder and its protected closed jets. -/
def PreparedCorrectionWindows.physicalChartCorrectionAtWavelength
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {D G : Opens M} {Ω W : ι → Opens E}
    {g : ι → OpenPartialHomeomorph M E} {A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω}
    {δ h : ℝ} {N : ℕ} (windows : PreparedCorrectionWindows μ D G Ω W g A δ h N)
    {J : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i)}
    (hJ : ∀ f i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (f : D → ℝ) ∘ A.read i)
    (err : ChartSobolevGraph Ω 2 J)
    (R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph windows.V 4 (developingAtlasChartReadL windows.atlas))
    (P_D : Module.End ℝ (SurfaceCompactSmoothTests (D : Set M)))
    (hTest : ∀ f (t : SurfaceCompactSmoothTests (D : Set M)),
      ⟪developingNestedSubdomainLpRestrictionL μ windows.subset (R f).val.1,
        developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • P_D t))⟫_ℝ =
      ⟪f.val.1, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t)⟫_ℝ)
    {p A₀ H₀ radius K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hEstimate : FullDiscSharedEstimate p A₀ H₀ N radius K₀)
    (a : M → E) (P Wgt : Mat → M → ℝ) (q : M → ℝ)
    (hData : ∀ i, ∀ C : WolffAffineRemainderCover (windows.V i) h (↥(↑(windows.centers i) : Set E)),
      (∀ j, C.rescaled j = discHalfDiscModel 0 2 false) → C.overlap ≤ N →
      Nonempty (FullDiscRemainderChartData (U := windows.V i) (h := h) H₀ A₀ N
        (↥(↑(windows.centers i) : Set E)) (a ∘ (g i).symm) adaptedCoordinateFrame
        (fun k => P k ∘ (g i).symm) (fun k => Wgt k ∘ (g i).symm) (q ∘ (g i).symm)))
    {C_R C_E : ℝ} (hh : 0 < h) (hOne : h ≤ 1) (hRadius : h^2 ≤ radius)
    (hCR : 0 ≤ C_R)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hE : normalizedSurfaceGraphNorm h err ≤ C_E * h^4)
    (hSelf : C_R * (C_E + Real.sqrt 2 * K₀) * h ≤ 1)
    (hContr : 2 * C_R * (Real.sqrt 2 * K₀) * h < 1) :=
  let φ (t : SurfaceCompactSmoothTests (D : Set M)) :=
    developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) t)
  let ψ (t : SurfaceCompactSmoothTests (D : Set M)) :=
    developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • P_D t))
  let hL f i := developingAtlasChartReadL_ae windows.atlas f i
  PreparedCorrectionWindows.exists_protected_solution_of_pair
    (J := J) (K := developingAtlasChartReadL windows.atlas)
    (C_R := C_R) (C_E := C_E) (C_N := Real.sqrt 2 * K₀) (radius := radius)
    windows hJ hL R err φ ψ hTest
    p (fun x : windows.U => a x) (fun k _ => adaptedCoordinateFrame k 0)
    (fun k (x : windows.U) => P k x) (fun k (x : windows.U) => Wgt k x) (fun x : windows.U => q x)
    hh hOne hRadius hCR (mul_nonneg (Real.sqrt_nonneg _) hK₀) hR hE
    (fun r s hr hs => windows.actualRemainderPair hK₀ hEstimate hh a P Wgt q hData r s hr hs)
    hSelf hContr

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.physicalChartCorrectionAtWavelength
