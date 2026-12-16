import WolffCarrierDevelopingNeighborhoods
import SurfaceDevelopingOrientedAtlas

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)]

/-- Choose the finite reference atlas on the actual enlarged carrier,
with each chart contained in a patch of injectivity of the immersion. -/
theorem Data.exists_enlargedSublevel_wolffReferenceAtlas
    (d : Data M) {δ : ℝ} (hδ : 0 < δ) (hδa : δ < d.a)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hC : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ x, Injective (mfderiv IA IA κ x)) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
    letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    let κS := κ ∘ j
    ∃ (s : Finset S) (c : s → RelativelyCompactSurfaceChart S)
      (ρ : SmoothPartitionOfUnity s HS S univ),
      (∀ i, (c i).chart ∈ atlas H S) ∧
      (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
          ((c i).coordinateChange (c j)).source q).det) ∧
      (⋃ i, (c i).innerSource) = univ ∧ ρ.IsSubordinate (fun i => (c i).source) ∧
      (∀ i q, q ∈ (c i).domain →
        0 < (euclideanJacobian (fderiv ℝ (κS ∘ (c i).coordinates.symm) q)).det) ∧
      ∀ i, InjOn κS (c i).source := by
  classical
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  have hMan := (d.enlargedSublevel_geometry hδ).1
  let : IsManifold HS ∞ S := hMan
  let : CompactSpace S := isCompact_iff_compactSpace.mp hC
  obtain ⟨_,hκS,hImmS⟩ := d.enlargedSublevel_restrict_immersion hδ U hU κ hκ hImm
  obtain ⟨anchor,hanchor⟩ := d.enlargedSublevel_exists_boundary hδ hδa
  choose W hW hxW hInjective using d.exists_enlargedSublevel_injective_neighborhoods U hU κ hκ hImm
  have hAtlas := exists_surfaceDeveloping_orientedAtlas_subordinate _ hκS hImmS W hW hxW hanchor
  dsimp only
  obtain ⟨s,c,hc,horient,hcover,_,⟨ρ,hρ⟩,hdet,hsub⟩ := hAtlas
  exact ⟨s,c,ρ,hc,horient,hcover,hρ,hdet,fun i => (hInjective i.val).mono (hsub i)⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_enlargedSublevel_wolffReferenceAtlas
