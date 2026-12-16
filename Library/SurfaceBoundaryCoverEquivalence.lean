import SurfaceAtlasCoverEquivalence
import SurfaceZeroTrace
import SurfaceSmoothSections
import TraceEquivalence
import SurfaceGlobalBoundaryLift

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

section

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι] [Fintype κ]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (k : κ → ι)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "d" => (fun j => c (k j))
local notation "hd" => (fun j => hc (k j))
local notation "hdir" => (fun i j => horient (k i) (k j))
local notation "a" => toSobolevChartFamily c hc horient
local notation "b" => toSobolevChartFamily d hd hdir
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "S" => surfaceBoundaryTraceL d hd hdir hp hpTop

include hp hpTop

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem subcover_trace_eq_zero_iff
    (hcover : (⋃ j, (c (k j)).innerSource) = univ)
    (hcoverFull : (⋃ i, (c i).innerSource) = univ)
    (E : (a).compatibleSubmodule hpTop ≃L[ℝ] (b).compatibleSubmodule hpTop)
    (hE : ∀ u j, (E u).1 j = u.1 (k j))
    (u : (a).compatibleSubmodule hpTop) :
    S (E u) = 0 ↔ T u = 0 := by
  have pre : E ⁻¹' {w | IsSmoothInteriorSection d hd hdir hpTop w} =
      {w | IsSmoothInteriorSection c hc horient hpTop w} := by
    ext z
    change IsSmoothInteriorSection d hd hdir hpTop (E z) ↔
      IsSmoothInteriorSection c hc horient hpTop z
    constructor
    · rintro ⟨f, hf, hfc, hfI, hval⟩
      obtain ⟨v, hv, _⟩ := existsUnique_smoothAtlasSection c hc horient hpTop hf
      have heq : E v = E z := by
        apply Subtype.ext
        funext j
        apply W1p.ext_value
        apply Lp.ext
        have hv' := hv (k j)
        rw [← hE v j] at hv'
        exact hv'.trans (hval j).symm
      rw [← E.injective heq]
      exact ⟨f, hf, hfc, hfI, hv⟩
    · rintro ⟨f, hf, hfc, hfI, hval⟩
      refine ⟨f, hf, hfc, hfI, fun j => ?_⟩
      rw [hE]
      exact hval (k j)
  change E u ∈ ((S).ker : Set _) ↔ u ∈ ((T).ker : Set _)
  rw [ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection d hd hdir hcover hp hpTop,
    ker_surfaceBoundaryTraceL_eq_closure_smoothInteriorSection c hc horient hcoverFull hp hpTop]
  change u ∈ E ⁻¹' closure {w | IsSmoothInteriorSection d hd hdir hpTop w} ↔ _
  rw [E.preimage_closure, pre]

set_option maxHeartbeats 2100000 in
/-- Restriction to a subfamily whose inner sources still cover the surface
identifies the Sobolev and trace spaces, and commutes with the boundary trace. -/
theorem exists_atlasSubcoverTraceEquiv
    (hcover : (⋃ j, (c (k j)).innerSource) = univ) :
    ∃ (E : (a).compatibleSubmodule hpTop ≃L[ℝ] (b).compatibleSubmodule hpTop)
      (D : BoundaryTraceSpace (p := p) c hc ≃L[ℝ] BoundaryTraceSpace (p := p) d hd),
      (∀ u j, (E u).1 j = u.1 (k j)) ∧ ∀ u, D (T u) = S (E u) := by
  have hcoverFull : (⋃ i, (c i).innerSource) = univ := by
    apply Subset.antisymm (subset_univ _)
    intro x hx
    have hx' : x ∈ ⋃ j, (c (k j)).innerSource := hcover ▸ hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨k j, hj⟩
  have houter : (⋃ j, (c (k j)).source) = univ := by
    apply Subset.antisymm (subset_univ _)
    intro x hx
    have hx' : x ∈ ⋃ j, (c (k j)).innerSource := hcover ▸ hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact mem_iUnion.2 ⟨j, (c (k j)).innerSource_subset_source hj⟩
  obtain ⟨E, hE⟩ := exists_atlasSectionRestrictionEquiv c hc horient k hpTop houter
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hcoverFull
  obtain ⟨Q, hQ⟩ := exists_surfaceBoundaryTrace_rightInverseL d hd hdir hp hpTop hcover
  let V := (a).compatibleSubmodule hpTop
  let W := (b).compatibleSubmodule hpTop
  obtain ⟨D, hD⟩ :=
    @exists_traceEquiv_of_kernel ↥V ↥W (BoundaryTraceSpace (p := p) c hc)
      (BoundaryTraceSpace (p := p) d hd)
      V.addCommGroup V.module inferInstance W.addCommGroup W.module inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance E T S R Q hR hQ
      (subcover_trace_eq_zero_iff c hc horient k hp hpTop hcover hcoverFull E hE)
  exact ⟨E, D, hE, hD⟩

end

section

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι] [Fintype κ]
  (c : ι ⊕ κ → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "cl" => (fun i => c (Sum.inl i))
local notation "cr" => (fun j => c (Sum.inr j))
local notation "hcl" => (fun i => hc (Sum.inl i))
local notation "hcr" => (fun j => hc (Sum.inr j))
local notation "hl" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "hr" => (fun i j => horient (Sum.inr i) (Sum.inr j))
local notation "a" => toSobolevChartFamily c hc horient
local notation "al" => toSobolevChartFamily cl hcl hl
local notation "ar" => toSobolevChartFamily cr hcr hr
local notation "Tl" => surfaceBoundaryTraceL cl hcl hl hp hpTop
local notation "Tr" => surfaceBoundaryTraceL cr hcr hr hp hpTop

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two finite covers from a common oriented atlas give equivalent bulk
and boundary spaces. The equivalences identify the two restrictions
of each compatible section of their union. -/
theorem exists_atlasCoverTraceEquiv
    (hcoverL : (⋃ i, (c (Sum.inl i)).innerSource) = univ)
    (hcoverR : (⋃ j, (c (Sum.inr j)).innerSource) = univ) :
    ∃ (E : (al).compatibleSubmodule hpTop ≃L[ℝ] (ar).compatibleSubmodule hpTop)
      (D : BoundaryTraceSpace (p := p) cl hcl ≃L[ℝ] BoundaryTraceSpace (p := p) cr hcr),
      (∀ u, D (Tl u) = Tr (E u)) ∧
      (∀ u : (al).compatibleSubmodule hpTop, ∃ v : (a).compatibleSubmodule hpTop,
        (∀ i, v.1 (Sum.inl i) = u.1 i) ∧ (∀ j, v.1 (Sum.inr j) = (E u).1 j)) := by
  obtain ⟨L, DL, hL, hDL⟩ := exists_atlasSubcoverTraceEquiv c hc horient Sum.inl hp hpTop hcoverL
  obtain ⟨R, DR, hR, hDR⟩ := exists_atlasSubcoverTraceEquiv c hc horient Sum.inr hp hpTop hcoverR
  refine ⟨L.symm.trans R, DL.symm.trans DR, fun u => ?_, fun u => ?_⟩
  · have h := hDL (L.symm u)
    rw [L.apply_symm_apply] at h
    change DR (DL.symm (Tl u)) = Tr (R (L.symm u))
    rw [← h, DL.symm_apply_apply, hDR]
  · refine ⟨L.symm u, fun i => ?_, fun j => (hR (L.symm u) j).symm⟩
    exact (hL (L.symm u) i).symm.trans
      (congrArg (fun v : (al).compatibleSubmodule hpTop => v.1 i) (L.apply_symm_apply u))

end

#print axioms exists_atlasSubcoverTraceEquiv
#print axioms exists_atlasCoverTraceEquiv

end PLaplaceGenus.RelativelyCompactSurfaceChart
