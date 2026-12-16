import SurfaceDevelopingOrientedAtlas
import WolffIntrinsicAdaptedJacobian

noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M V : Type*} [TopologicalSpace M] [cs : ChartedSpace H M] [IsManifold HS ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Maximalizing the carrier atlas preserves the smoothness of a map
with values in a normed space. -/
theorem contMDiff_surfaceMaximalChartedSpace (f : M → V)
    (hf : ContMDiff HS 𝓘(ℝ,V) ∞ f) :
    letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    ContMDiff HS 𝓘(ℝ,V) ∞ f := by
  have hPoint (x : M) := contMDiffWithinAt_surfaceMaximalChartedSpace f univ x
  have hOrig (x : M) : ContMDiffWithinAt HS 𝓘(ℝ,V) ∞ f univ x :=
    contMDiffWithinAt_univ.mpr (hf x)
  let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
  intro x
  exact contMDiffWithinAt_univ.mp ((hPoint x).mpr (hOrig x))

/-- Finite atlas enlargement leaves the developed dual derivatives of
the carrier fields unchanged. -/
theorem developingDualRead_surfaceMaximalChartedSpace
    (κ : M → E) (f : M → V) (i : Fin 2) (x : M) :
    let d := mfderiv HS 𝓘(ℝ,V) f x (surfaceDevelopingDualVector κ i x)
    letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    mfderiv HS 𝓘(ℝ,V) f x (surfaceDevelopingDualVector κ i x) = d := by
  have hκ := mfderiv_surfaceMaximalChartedSpace κ x
  have hf := mfderiv_surfaceMaximalChartedSpace f x
  dsimp only at hκ hf ⊢
  unfold surfaceDevelopingDualVector
  rw [hκ,hf]
  rfl

/-- The matrix of the adapted differential in the original developing
coframe is independent of maximalizing the reference atlas. -/
theorem intrinsicAdaptedJacobian_surfaceMaximalChartedSpace (κ Φ : M → E) (x : M) :
    let Q := intrinsicAdaptedJacobian κ Φ x
    letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    intrinsicAdaptedJacobian κ Φ x = Q := by
  let Q := intrinsicAdaptedJacobian κ Φ x
  have h (i j : Fin 2) := developingDualRead_surfaceMaximalChartedSpace κ (fun y => Φ y i) j x
  let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
  exact Matrix.ext fun i j => h i j

/-- The original inclusion remains smooth when only the target carrier
atlas is enlarged. Its preferred coordinate charts are unchanged. -/
theorem contMDiff_targetSurfaceMaximalChartedSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {n : ℕ∞ω} (f : N → M) (hf : ContMDiff HS HS n f) :
    letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    ContMDiff HS HS n f := by
  intro x
  have hx := hf x
  simp only [ContMDiffAt,ContMDiffWithinAt,ChartedSpace.liftPropWithinAt_iff'] at hx ⊢
  exact hx

/-- Enlarging the target atlas of the physical inclusion preserves its
manifold differential. -/
theorem mfderiv_targetSurfaceMaximalChartedSpace
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (f : N → M) (x : N) :
    let D := mfderiv HS HS f x
    letI : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
    mfderiv HS HS f x = D := by
  let D := mfderiv HS HS f x
  let P := MDifferentiableAt HS HS f x
  let : ChartedSpace H M := surfaceDevelopingMaximalChartedSpace M
  have hP : MDifferentiableAt HS HS f x ↔ P := by
    simp only [P,MDifferentiableAt,ChartedSpace.LiftPropAt,ChartedSpace.liftPropWithinAt_iff']
    rfl
  change mfderiv HS HS f x = D
  unfold D mfderiv
  by_cases hx : P
  · rw [ite_eq_left (hP.mpr hx),ite_eq_left hx]
    rfl
  · rw [ite_eq_right (fun hx' => hx (hP.mp hx')),ite_eq_right hx]
    rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contMDiff_surfaceMaximalChartedSpace
#print axioms PLaplaceGenus.Wolff.developingDualRead_surfaceMaximalChartedSpace
#print axioms PLaplaceGenus.Wolff.intrinsicAdaptedJacobian_surfaceMaximalChartedSpace

#print axioms PLaplaceGenus.Wolff.contMDiff_targetSurfaceMaximalChartedSpace
#print axioms PLaplaceGenus.Wolff.mfderiv_targetSurfaceMaximalChartedSpace
