import SurfacePuncturedDouble
import SurfaceDoubleOriented

noncomputable section

open Set Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [Nonempty (Boundary M)]

def puncturedArea (d : Data M) (b : Boundary M)
    (G : AreaFormOn (𝓡 2) (Space d) univ) : AreaFormOn (𝓡 2) (Punctured d b) univ :=
  G.pullback (f := (Subtype.val : Punctured d b → Space d)) isOpen_univ isOpen_univ
    (contMDiff_subtype_val.contMDiffOn) (mapsTo_univ _ _)
    (fun q _ ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := (𝓡 2)) q).surjective)

omit [Nonempty (Boundary M)] in
theorem puncturedArea_form (d : Data M) (b : Boundary M)
    (G : AreaFormOn (𝓡 2) (Space d) univ) (q : Punctured d b) :
    (puncturedArea d b G).form q =
      pullBilinear (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : Punctured d b → Space d) q)
        (G.form q.val) := rfl

/-- The chosen punctured compact double carries the inherited smooth area
orientation and retains the original smooth embedded half and a signed
collar. The global orientation equals the original ray on the front
and the reversed ray on the back by the local region comparisons. -/
theorem exists_orientedPuncturedDouble [CompactSpace M] [ConnectedSpace M]
    (A : AreaFormOn HS M univ) :
    ∃ (d : Data M) (b : Boundary M) (G : AreaFormOn (𝓡 2) (Space d) univ)
      (Gp : AreaFormOn (𝓡 2) (Punctured d b) univ),
      CompactSpace (Space d) ∧ ConnectedSpace (Space d) ∧ ConnectedSpace (Punctured d b) ∧
      backPoint d b ∈ range (backInterior d) ∧
      (∀ i z, z ∈ orientationRegion d i →
        SameOrientation (G.form z) ((orientationRegionArea d A i).form z)) ∧
      (∀ q : Punctured d b, Gp.form q =
        pullBilinear (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : Punctured d b → Space d) q) (G.form q.val)) ∧
      IsEmbedding (retainedFront d b) ∧ ContMDiff HS (𝓡 2) ∞ (retainedFront d b) ∧
      (∀ x, Injective (mfderiv HS (𝓡 2) (retainedFront d b) x)) ∧
      range (retainedFront d b) = {z | 0 ≤ signedTime d z.val} ∧
      IsOpenEmbedding (retainedCylinder d b) ∧ ContMDiff CP (𝓡 2) ∞ (retainedCylinder d b) ∧
      range (retainedCylinder d b) = {z | |signedTime d z.val| < d.a / 4} ∧
      ∀ q, signedTime d (retainedCylinder d b q).val = q.val.2 := by
  obtain ⟨d, b, hc, hconn, hpconn, hp, hi, hs, hD, heq, hco, hcs, hce, ht⟩ :=
    exists_puncturedDouble (M := M)
  obtain ⟨G, hG⟩ := exists_doubleAreaForm d A
  exact ⟨d, b, G, puncturedArea d b G, hc, hconn, hpconn, hp, hG, puncturedArea_form d b G,
    hi, hs, hD, heq, hco, hcs, hce, ht⟩

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.exists_orientedPuncturedDouble
