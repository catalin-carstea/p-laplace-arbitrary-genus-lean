import SurfaceBoundaryFixingCurrent
import SurfaceMaximalCharts
import SurfacePulledChartMaximal

open Set TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

section

variable {M ι : Type*} [tm : TopologicalSpace M]
  [T2Space M] [CompactSpace M]
  [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι]

open RelativelyCompactSurfaceChart

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Boundary-fixing isometries preserve the weak (p)-Laplace current
after saturating the chosen atlas. The determinant hypothesis expresses
the compatibility of the orientations of the original and pulled-back charts. -/
theorem boundaryCurrent_iff_of_boundaryFixingIsometry_maximalAtlas
    (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (horient :
      let d := Sum.elim c (fun j => (c j).pullbackChart e.toHomeomorph)
      ∀ i j, ∀ q ∈ ((d i).coordinateChange (d j)).source,
        0 < (fderivWithin ℝ ((d i).coordinateChange (d j))
          ((d i).coordinateChange (d j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hfix : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → e x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g₁ g₂ : IntrinsicMetric M)
    (hiso : PreservesIntrinsicMetric e.toHomeomorph g₁ g₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let G := g₁.surfaceMaximal
    let H := g₂.surfaceMaximal
    let η := ρ.surfaceMaximal
    let hη := ρ.surfaceMaximal_isSubordinate hρ
    letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
    letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
    let hl (i j : ι) := horient (Sum.inl i) (Sum.inl j)
    let T := intrinsicTraceFunction c hc hl hpTop hp
    ∀ (f : BoundaryTraceSpace (p := p) c hc) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ),
      IntrinsicCurrentGraph T (intrinsicAtlasFlux c hc hl hpTop G η hη) f Λ ↔
      IntrinsicCurrentGraph T (intrinsicAtlasFlux c hc hl hpTop H η hη) f Λ :=
  let Φ := e.surfaceMaximal
  let G := g₁.surfaceMaximal
  let H := g₂.surfaceMaximal
  let η := ρ.surfaceMaximal
  let hη := ρ.surfaceMaximal_isSubordinate hρ
  let hG := hiso.surfaceMaximal
  let hc' := fun i => (c i).pullbackChart_mem_maximalAtlas e (hc i)
  letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
  letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
  fun f Λ => by
    let C : ι ⊕ ι → RelativelyCompactSurfaceChart M :=
      Sum.elim c (fun i => (c i).pullbackChart Φ.toHomeomorph)
    have hC (i : ι ⊕ ι) : (C i).chart ∈ atlas (EuclideanHalfSpace 2) M := by
      cases i with
      | inl i => exact hc i
      | inr i => exact hc' i
    exact boundaryCurrent_iff_of_boundaryFixingIsometry Φ C hC horient hp hpTop rfl
      hfix hcover G H hG η hη f Λ

end

#print axioms boundaryCurrent_iff_of_boundaryFixingIsometry_maximalAtlas

end PLaplaceGenus
