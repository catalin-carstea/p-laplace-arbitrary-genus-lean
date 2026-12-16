import SurfaceCapSmoothGluing
import BoundaryCapAnnulusConnected
import TauCeti.Geometry.Manifold.Orientation.OpenSubset

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Function Metric TauCeti Topology
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "H₂" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "I" => (𝓡 2)
local notation "IC" => 𝓘(ℝ,ℂ)

variable {M : Type} [TopologicalSpace M] 
  [ChartedSpace H₂ M] [IsManifold HS ∞ M]

local instance : IsManifold (𝓡 1) ∞ (Boundary M) := isManifold_boundary M

variable (d : Data M) (e : (ConnectedComponents (Boundary M)) → C(Circle,Boundary M))

/-- The actual annular overlap of one enlarged disk with the original interior. -/
def cappedAnnularOverlap : TopologicalSpace.Opens E :=
  ⟨{z : E | 1 < ‖capComplexCoordinates z‖} ∩
    {z : E | ‖capComplexCoordinates z‖ < 1+d.a/2},
    (isOpen_lt (f := fun _ : E => (1 : ℝ)) continuous_const
      capComplexCoordinates.continuous.norm).inter
      (isOpen_lt (g := fun _ : E => 1+d.a/2) capComplexCoordinates.continuous.norm
        continuous_const)⟩

theorem cappedAnnularOverlap_le : cappedAnnularOverlap d ≤ capModelDisk d :=
  by
    intro z hz
    change capComplexCoordinates z ∈ ball (0 : ℂ) (1+d.a/2)
    exact mem_ball_zero_iff.mpr hz.2

theorem connectedSpace_cappedAnnularOverlap : ConnectedSpace (cappedAnnularOverlap d) := by
  apply isConnected_iff_connectedSpace.mp
  have h := (isConnected_capAnnulus (R := 1+d.a/2) (by linarith [d.width_pos])).image
    capComplexCoordinates.symm capComplexCoordinates.symm.continuous.continuousOn
  convert h using 1
  ext x
  simp only [SetLike.mem_coe, cappedAnnularOverlap, TopologicalSpace.Opens.mem_mk,
    mem_image, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro hx
    exact ⟨capComplexCoordinates x,hx,capComplexCoordinates.symm_apply_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy

/-- The mixed overlap enters the original surface via the selected smooth
boundary parametrization and its actual inward collar. -/
def cappedAnnularToBase (i : (ConnectedComponents (Boundary M))) (z : cappedAnnularOverlap d) : M :=
  capCollarPoint d e i (capComplexCoordinates (z : E))

theorem isLocalDiffeomorph_cappedAnnularToBase (i : (ConnectedComponents (Boundary M)))
    (hl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) :
    IsLocalDiffeomorph I HS ∞ (cappedAnnularToBase d e i) := by
  intro z
  exact (isLocalDiffeomorph_subtype_val z).comp
    (hg := (capComplexCoordinates.toDiffeomorph.isLocalDiffeomorph (z : E)).comp
      (hg := isLocalDiffeomorphAt_capCollarPoint d e i hl z.property.1 z.property.2))

private theorem capOrientation_card : Fintype.card (Fin 2) = Module.finrank ℝ E := by simp

/-- Choose the disk orientation whose sign agrees with the original
orientation on the connected annular overlap. -/
theorem exists_capDiskOrientation_match_base (i : (ConnectedComponents (Boundary M)))
    (hl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (o : Manifold.Orientation HS M (Fin 2)) :
    ∃ v : Manifold.Orientation I E (Fin 2), ∀ z : cappedAnnularOverlap d,
      Manifold.Orientation.IsOrientationPreservingAt (v.restrict (cappedAnnularOverlap d)) o
        (cappedAnnularToBase d e i) z := by
  let d₀ := isLocalDiffeomorph_cappedAnnularToBase d e i hl
  let h₁ := d₀.contMDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  let hD (z : cappedAnnularOverlap d) := (d₀ z).isInvertible_mfderiv (by simp)
  let w := o.pullback h₁ hD capOrientation_card
  let v : Manifold.Orientation I E (Fin 2) :=
    Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation capOrientation_card
  have := connectedSpace_cappedAnnularOverlap d
  obtain h | h := w.eq_or_eq_neg (v.restrict (cappedAnnularOverlap d))
  · refine ⟨v,fun z => ?_⟩
    rw [← h]
    exact Manifold.Orientation.isOrientationPreservingAt_pullback o h₁ hD capOrientation_card z
  · refine ⟨-v,fun z => ?_⟩
    rw [Manifold.Orientation.restrict_neg,← h]
    exact Manifold.Orientation.isOrientationPreservingAt_pullback o h₁ hD capOrientation_card z

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_capDiskOrientation_match_base
