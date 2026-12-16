import DiskAttachmentEuler
import BoundaryPositiveComponentParametrizations
import SurfaceMorseCriticalSum
import TauCeti.Geometry.Sphere.Circle

noncomputable section

open Set Function Topology TauCeti
open scoped ContDiff Manifold

universe u

namespace PLaplaceGenus

/-- The round boundary of a two-disk with the standard complex coordinate. -/
def capDiskBoundaryCircle : TopCat.diskBoundary.{u} 2 ≃ₜ Circle :=
  sphereOneHomeomorphCircle.trans Homeomorph.ulift

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B]

/-- Attach the indexed disk by the actual parametrized circle in the
base. The disk-boundary identification is the usual complex unit circle. -/
def boundaryCapMaps (incl : C(B,X)) (e : ConnectedComponents B → C(Circle,B))
    (i : ConnectedComponents B) : C(TopCat.diskBoundary.{u} 2, X) :=
  incl.comp ((e i).comp (capDiskBoundaryCircle : C(TopCat.diskBoundary.{u} 2, Circle)))

def BoundaryCappedSpace (incl : C(B,X)) (e : ConnectedComponents B → C(Circle,B)) :=
  (AttachDisks (boundaryCapMaps incl e) : Type u)

instance (incl : C(B,X)) (e : ConnectedComponents B → C(Circle,B)) :
    TopologicalSpace (BoundaryCappedSpace incl e) :=
  inferInstanceAs (TopologicalSpace (AttachDisks (boundaryCapMaps incl e)))

/-- The pushout glues the actual point of each disk boundary to the
point given by its selected circle parametrization. -/
theorem boundaryCapMaps_glue (incl : C(B,X)) (e : ConnectedComponents B → C(Circle,B))
    (i : ConnectedComponents B) (s : TopCat.diskBoundary.{u} 2) :
    attachDisksDisk (boundaryCapMaps incl e) i (TopCat.diskBoundaryInclusion 2 s) =
      attachDisksBase (boundaryCapMaps incl e) (incl (e i (capDiskBoundaryCircle s))) :=
  attachDisksDisk_boundary (boundaryCapMaps incl e) i s

theorem exists_boundaryCappedSpace_eulerChar [FiniteCWType X] [Fintype (ConnectedComponents B)]
    (incl : C(B,X)) (e : ConnectedComponents B → C(Circle,B)) :
    ∃ h : FiniteCWType (BoundaryCappedSpace incl e),
      @eulerChar (BoundaryCappedSpace incl e) _ h =
        eulerChar X + Fintype.card (ConnectedComponents B) :=
  exists_finiteCWType_eulerChar_attachDisks (boundaryCapMaps incl e)

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓘(ℝ, E₁)

/-- Choose actual positive circles on a compact oriented one-manifold.
There is one cap for each connected component; the attached base is the
original space and each attaching map is the exhibited circle map. -/
theorem exists_positive_boundaryCap_eulerChar [T2Space B] [CompactSpace B]
    [ChartedSpace E₁ B] [IsManifold I₁ ∞ B]
    [FiniteCWType X] (o : Manifold.Orientation I₁ B (Fin 1))
    (incl : C(B,X)) :
    ∃ (hB : Fintype (ConnectedComponents B))
      (e : ConnectedComponents B → C(Circle,B))
      (hC : FiniteCWType (BoundaryCappedSpace incl e)),
      (∀ i, Injective (e i)) ∧
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (⋃ i, range (e i)) = univ ∧
      (∀ i, ContMDiff I₁ I₁ 2 (e i)) ∧
      (∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation o
        (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y) ∧
      let _ := hB
      @eulerChar (BoundaryCappedSpace incl e) _ hC =
        eulerChar X + Fintype.card (ConnectedComponents B) := by
  obtain ⟨hB,e,he,hdis,hcover,hs,hp⟩ := exists_positive_boundaryComponentParametrizations o
  let _ := hB
  let E (i : ConnectedComponents B) : C(Circle,B) := ⟨e i,(hs i).continuous⟩
  obtain ⟨hC,hχ⟩ := exists_boundaryCappedSpace_eulerChar incl E
  exact ⟨hB,E,hC,he,hdis,hcover,hs,hp,hχ⟩

namespace SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

private abbrev Bd (M : Type u) [TopologicalSpace M] [ChartedSpace H M] :=
  ↥((𝓡∂ 2).boundary M)

/-- The boundary inclusion from the original bordered surface. -/
def capBoundaryInclusion : C(Bd M,M) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- Attach a two-disk for each actual connected boundary component of
the original surface. The finite CW type of the original surface is
the one obtained from its regular Morse defining band. -/
theorem Data.exists_cappedSurface_eulerChar (d : Data M)
    [Fintype (ConnectedComponents (Bd M))]
    (e : ConnectedComponents (Bd M) → C(Circle,Bd M)) :
    ∃ (hM : FiniteCWType M) (hCap : FiniteCWType (BoundaryCappedSpace capBoundaryInclusion e)),
      @eulerChar (BoundaryCappedSpace capBoundaryInclusion e) _ hCap =
        @eulerChar M _ hM + Fintype.card (ConnectedComponents (Bd M)) := by
  obtain ⟨hM,_⟩ := d.exists_morseEulerCharacteristic
  let _ := hM
  obtain ⟨hCap,hχ⟩ := exists_boundaryCappedSpace_eulerChar capBoundaryInclusion e
  exact ⟨hM,hCap,hχ⟩

end SurfaceExtension

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryCapMaps_glue
#print axioms PLaplaceGenus.exists_positive_boundaryCap_eulerChar

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_cappedSurface_eulerChar
