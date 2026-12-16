import SurfaceSignedCylinder
import SurfaceHalfSpaceRestriction
import TauCeti.Geometry.Manifold.ModelTransport.Interior

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

instance boundaryless_interior : BoundarylessManifold HS (Interior M) :=
  ⟨fun x ↦ (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (I := HS)).2 x.property⟩

abbrev intCopy (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold HS ∞ M] := TauCeti.BoundarylessModel HS (Interior M)

instance : ChartedSpace E₂ (intCopy M) :=
  TauCeti.BoundarylessModel.interiorChartedSpace HS

instance : IsManifold (𝓡 2) ∞ (intCopy M) :=
  TauCeti.BoundarylessModel.instIsManifoldInteriorChartedSpace HS

/-- The boundaryless model of the original interior. -/
def interiorDiffeomorph : Diffeomorph HS (𝓡 2) (Interior M) (intCopy M) ∞ :=
  TauCeti.BoundarylessModel.interiorDiffeomorph HS ∞

private def cylinderLinearEquiv : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] E₂ :=
  (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) ℝ).trans surfaceNormalSplit

private def CM := (CP).transContinuousLinearEquiv cylinderLinearEquiv

instance cylinderModel_boundaryless : CM.Boundaryless := by
  constructor
  simp only [CM, ModelWithCorners.transContinuousLinearEquiv_range,
    ModelWithCorners.range_eq_univ, image_univ]
  exact cylinderLinearEquiv.surjective.range_eq

instance {a : ℝ} : IsManifold CP ∞ (Cylinder M a) := by
  let : IsManifold (𝓡 1) ∞ (Boundary M) :=
    TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)
  infer_instance

abbrev cylCopy (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold HS ∞ M] (a : ℝ) := TauCeti.BoundarylessModel CM (Cylinder M a)

instance {a : ℝ} : IsManifold CM ∞ (Cylinder M a) :=
  inferInstanceAs (IsManifold ((CP).transContinuousLinearEquiv cylinderLinearEquiv) ∞ (Cylinder M a))

instance {a : ℝ} : IsManifold (𝓡 2) ∞ (cylCopy M a) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, E₂) ∞ (TauCeti.BoundarylessModel CM (Cylinder M a)))

/-- The full signed cylinder in the same vector-space model as the interior. -/
def cylinderDiffeomorph {a : ℝ} : Diffeomorph CP (𝓡 2) (Cylinder M a) (cylCopy M a) ∞ := by
  let d : Diffeomorph CP CM (Cylinder M a) (Cylinder M a) ∞ :=
    cylinderLinearEquiv.toTransContinuousLinearEquiv (I := CP) (M := Cylinder M a)
  exact d.trans (TauCeti.BoundarylessModel.diffeomorph CM (M := Cylinder M a) ∞)

end PLaplaceGenus.SurfaceExtension
