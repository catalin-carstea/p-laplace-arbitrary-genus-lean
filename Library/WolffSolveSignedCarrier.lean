import WolffPreparedDevelopedFamilySolver
import WolffConformalNeighborhood
import WolffSignedPreparedAtlasWithWavelengths
import WolffCarrierForcingDomains
import WolffSignedProtectedWindow

noncomputable section

set_option maxHeartbeats 12000000
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)] [ConnectedSpace M]

/-- Solve the developed weighted equation on a signed carrier inside the
domain of the supplied developing immersion. -/
theorem Data.exists_solveSignedCarrier_of_preparedSolver
    (d : Data M) (solve : PreparedDevelopedFamilySolver) {p : ℝ} (hp : 1 < p)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (γ : U → ℝ) (hγ : ContMDiff IA IR ∞ γ) (hγpos : ∀ y, 0 < γ y) :
    d.SignedCarrierSolution p U κ γ := by
  obtain ⟨δ,hδ,hδa,hS,hSConn,hSU,_,hOpen₁,hOpen₂,_,hD₁₂,_,hD₂Int,_,_⟩ :=
    d.exists_wolff_carrierDomains U.isOpen hU
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  let hBase : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
  let : IsManifold HS ∞ S := hBase
  obtain ⟨j,hj₀,_,hjI₀,hjVal,hjD⟩ := d.exists_original_in_enlargedSublevel hδ
  let csMax := surfaceDevelopingMaximalChartedSpace S
  have hMax : let : ChartedSpace H S := csMax
      IsManifold HS ∞ S := @surfaceMaximalChartedSpace_isManifold S inferInstance cs hBase
  have hj : letI : ChartedSpace H S := csMax
      ContMDiff HS HS ∞ j := by
    intro x
    have hx := hj₀ x
    simp only [ContMDiffAt, ContMDiffWithinAt, ChartedSpace.liftPropWithinAt_iff'] at hx ⊢
    exact hx
  have hjI (x : M) : letI : ChartedSpace H S := csMax
      Injective (mfderiv HS HS j x) := by
    have hm := @mfderiv_targetSurfaceMaximalChartedSpace S inferInstance cs hBase M
      inferInstance inferInstance j x
    dsimp only at hm ⊢
    rw [hm]
    exact hjI₀ x
  let : ChartedSpace H S := csMax
  let : IsManifold HS ∞ S := hMax
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : Nonempty S := nonempty_subtype.mpr hSConn.nonempty
  let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
  let D₁ : Opens S := ⟨{x | f x < δ/3},hOpen₁⟩
  let D₂ : Opens S := ⟨{x | f x < 2*δ/3},hOpen₂⟩
  obtain ⟨G,n,a₀,J,b,θ,V,s,c,ρ,e,R₁,R₂,Q,hκS,hκI,hγS,hγSpos,_,hJ,_,_,_,_,
    hc,ho,hCover,hρ,_,he,hGi,_,hu,ε,margin,A,C,d₀,D₀,T,L,B,Φ,F,g,hε,hOne,hMargin,hA,hC,hd,hD,
    hT,hL,hB,hΦ,hTotal,hSheet⟩ :=
    d.exists_signedPreparedAtlasWithWavelengths hδ hδa hp U hSU hS hSConn κ hκ hImm γ hγ hγpos 4
  let W (i : s) := R₁.Vdev i ⊔ R₂.Vdev i
  let K (i : s) := R₁.L₁ i ∪ R₂.L₁ i
  have hK (i : s) : IsCompact (K i) :=
    (R₁.developing_buffers i).2.1.union (R₂.developing_buffers i).2.1
  have hKT (i : s) : K i ⊆ (e i).target :=
    union_subset (R₁.developing_buffers i).2.2.2.2.2 (R₂.developing_buffers i).2.2.2.2.2
  have hWK (i : s) : (W i : Set E) ⊆ K i :=
    union_subset_union (R₁.developing_buffers i).2.2.2.2.1 (R₂.developing_buffers i).2.2.2.2.1
  have hWide (i : s) : (R₁.Vdev i : Set E) ⊆ W i := subset_union_left
  have hCover₂ : (D₂ : Set S) ⊆ ⋃ i, (e i).symm '' (W i : Set E) := by
    change {x | (d.signedDefiningFunction ∘ Subtype.val) x < 2 * δ / 3} ⊆ _
    rw [R₂.cover]
    exact iUnion_mono fun i => image_mono <|
      ((R₂.developing_buffers i).2.2.1.trans (R₂.developing_buffers i).2.2.2.1).trans subset_union_right
  have heSrc (i : s) : (e i).source ⊆ (c i).source ∩ (HS).interior S := by
    rw [(he i).1]
    exact inter_subset_inter_right _ (subset_closure.trans hGi)
  have hD₁ : Nonempty D₁ := ⟨⟨j (Classical.choice inferInstance),hjD _⟩⟩
  have hDᵢ : (D₂ : Set S) ⊆ (HS).interior S := subset_closure.trans hD₂Int
  have hPhase h hh := hSheet h hh
  have hWindow h hh i := (hPhase h hh).2.2.2.2.2.2.2 i
  have hSrc (h : ℝ) (hh : h ∈ Ioc 0 ε) (i : s) : (g h i).source ⊆ (HS).interior S := by
    rw [(hWindow h hh i).2.1]
    exact (image_mono ((hWK i).trans (hKT i))).trans
      ((e i).symm.mapsTo.image_subset.trans ((heSrc i).trans inter_subset_right))
  let jU (x : S) : U := ⟨x.val,hSU x.property⟩
  have solvePrepared := solve (M := ↥S) (M₀ := M) (ι := ↥s) (P := EuclideanSpace ℝ (Fin n))
    hp c hc ho hCover ρ hρ (D := D₁) (G := D₂) hD₁ hD₁₂ hDᵢ
    (κ ∘ jU) hκS hκI (a := a₀ ∘ Subtype.val) (γ ∘ jU) hγS hγSpos
    (Jraw := J) (b := b) (θ := θ) (V := V)
    e (fun i => (he i).2) heSrc R₁ K W hWK hWide hK hKT hCover₂ Q
  have solveMoving := solvePrepared F g Φ hΦ (ε := ε) (A₀ := A) (T := T) (margin := margin)
    (C₁ := B) (C₂ := L⁻¹) (C_f := C) (d_f := d₀) (D_f := D₀)
    hε hOne hA hT hMargin hB.le (inv_nonneg.mpr hL.le) hC hd hD hJ
  have solveLocal := solveMoving
    (fun h hh i => (hWindow h hh i).1) (fun h _ => hu h)
    (fun h hh x => hL.trans_le ((hPhase h hh).2.2.1 x)) (fun h _ => hΦ h)
    (fun h hh => (hPhase h hh).2.1) (fun h hh => (hPhase h hh).1)
    (fun h hh => (hPhase h hh).2.2.2.2.1) (fun h hh x _ => (hPhase h hh).2.2.2.1 x)
    hSrc (fun h hh i => (hWindow h hh i).2.2.1) (fun h hh i => (hWindow h hh i).2.2.2.2.2.1)
    (fun h hh i x hx => ((hWindow h hh i).2.2.2.2.2.2.2.1 x hx).2)
  have solveMaps := solveLocal hTotal (fun h hh => (hPhase h hh).2.2.2.2.2.1) (fun h hh => (hPhase h hh).2.2.2.2.2.2.1)
    (fun h hh i => (hWindow h hh i).2.2.2.1) (fun h hh i => (hWindow h hh i).2.2.2.2.1)
    (fun h hh i q hq =>
      let hBounds := (hWindow h hh i).2.2.2.2.2.2.1 q hq
      ⟨hBounds.1,hBounds.2.2⟩)
    (fun h hh i x hx => ((hWindow h hh i).2.2.2.2.2.2.2.1 x hx).1)
    (fun h hh i => (hWindow h hh i).2.2.2.2.2.2.2.2.1)
  obtain ⟨sol,hReg⟩ := solveMaps j (hj.of_le (by simp)) hjI hjD
  refine ⟨δ,hδ,hSU,s,c,sol,hS,hc,hCover,hκS,hκI,hγS,hγSpos,?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨j x,hReg x,hjVal x⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_solveSignedCarrier_of_preparedSolver
