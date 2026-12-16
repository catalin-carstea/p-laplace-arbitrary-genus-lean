import SurfaceBoundaryFluxUniqueness
import SurfaceRectangleGlobalTrace
import SurfaceIntrinsicSmoothDatumTrace

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

-- Unified-env adaptation: the rec-layer SurfaceBoundaryFluxUniqueness keeps this lemma private
-- (the paper tree's copy is public); local copy, statement and proof unchanged.
section RectangleBridge
open MeasureTheory Metric TopologicalSpace TauCeti RelativelyCompactSurfaceChart
open scoped ENNReal

private theorem exists_rectangle_boundary_test {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {c : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle c) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ r.face) :
    ∃ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ r.ambient ∧ ∀ y, φ (0, y) = ψ y := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨r.R / 4, r.R / 2, by have h := r.R_pos; positivity, by linarith [r.R_pos]⟩
  let φ : (ℝ × ℝ) → ℝ := fun z => b z.1 * ψ z.2
  refine ⟨φ, (b.contDiff.comp contDiff_fst).mul (hψ.comp contDiff_snd), ?_, ?_⟩
  · have hsub : tsupport φ ⊆ (tsupport b) ×ˢ (tsupport ψ) := by
      apply closure_minimal _ ((isClosed_tsupport b).prod (isClosed_tsupport ψ))
      intro z hz
      refine ⟨?_, ?_⟩
      · by_contra hn
        exact hz (by simp [φ, image_eq_zero_of_notMem_tsupport hn])
      · by_contra hn
        exact hz (by simp [φ, image_eq_zero_of_notMem_tsupport hn])
    intro z hz
    have hb := (hsub hz).1
    rw [b.tsupport_eq, mem_closedBall, Real.dist_eq, sub_zero] at hb
    have h : |z.1| ≤ r.R / 2 := hb
    rw [abs_le] at h
    exact ⟨⟨by linarith [h.1, r.R_pos], by linarith [h.2, r.R_pos]⟩, hψs (hsub hz).2⟩
  · intro y
    have hb : b 0 = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_self]
      exact (div_pos r.R_pos (by norm_num)).le)
    simp [φ, hb]

end RectangleBridge

set_option maxHeartbeats 5000000 in
/-- A smooth test compactly supported in the actual face window is the
boundary restriction of a smooth ambient rectangle test. -/
theorem exists_surfaceRectangleTest_of_intrinsic_face
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Bd M)]
    {c : ι → RelativelyCompactSurfaceChart M} {j : ι}
    (hc : ∀ i, (c i).chart ∈ atlas H M) (r : SurfaceBoundaryRectangle (c j))
    {U : Set (Bd M)} (read : ℝ → Bd M) (inv : Bd M → ℝ)
    (hRead : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ read r.face)
    (hInv : ContinuousOn inv U) (hMaps : MapsTo inv U r.face)
    (hLeft : LeftInvOn inv read r.face) (hRight : LeftInvOn read inv U)
    (hSource : ∀ y ∈ r.face, (read y).val ∈ (c j).source)
    (hCoord : ∀ y ∈ r.face, chartProductCoordinates ((c j).coordinates (read y).val) = (0,y))
    (k : C^∞⟮𝓡 1, Bd M; 𝓘(ℝ), ℝ⟯) (hk : tsupport k ⊆ U) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ r.ambient ∧
      (∀ x : Bd M, surfaceRectangleTest (c := c) j φ x.val = k x) ∧
      (∀ y ∈ r.face, φ (0,y) = k (read y)) := by
  let : CompactSpace (Bd M) :=
    isCompact_iff_compactSpace.mp (((HS).isClosed_boundary (n := ∞) (by simp)).isCompact)
  let ψ : ℝ → ℝ := r.face.indicator (k ∘ read)
  have hK : IsCompact (inv '' tsupport k) :=
    (isClosed_tsupport k).isCompact.image_of_continuousOn (hInv.mono hk)
  have hψK : tsupport ψ ⊆ inv '' tsupport k := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    have hyF : y ∈ r.face := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hyK : read y ∈ tsupport k := subset_closure (by
      simpa only [Function.mem_support, ψ, indicator_of_mem hyF, Function.comp_apply] using hy)
    exact ⟨read y, hyK, hLeft hyF⟩
  have hψs : tsupport ψ ⊆ r.face := hψK.trans (by
    rintro _ ⟨x, hx, rfl⟩
    exact hMaps (hk hx))
  have hopen : IsOpen r.face := isOpen_Ioo
  have hψ : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ r.face
    · have hs := ((ContMDiffMap.contMDiff k).comp_contMDiffOn hRead)
      have hOn : ContDiffOn ℝ ∞ (k ∘ read) r.face :=
        contMDiffOn_iff_contDiffOn.mp hs
      apply ((hOn y hy).contDiffAt (hopen.mem_nhds hy)).congr_of_eventuallyEq
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact indicator_of_mem hz _
    · have he : ψ =ᶠ[𝓝 y] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hψs h))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he
  obtain ⟨φ, hφ, hφs, hφeq⟩ := exists_rectangle_boundary_test r ψ hψ hψs
  refine ⟨φ, hφ, hφs, ?_, fun y hy => (hφeq y).trans (indicator_of_mem hy _)⟩
  intro x
  rw [surfaceRectangleTest_eq_traceProfile_on_boundary hc j φ ψ hφeq x.property]
  by_cases hx : x.val ∈ (c j).source
  · rw [surfaceRectangleTraceProfile, indicator_of_mem hx]
    let y := (chartProductCoordinates ((c j).coordinates x.val)).2
    change ψ y = k x
    by_cases hy : y ∈ r.face
    · have h0 : (chartProductCoordinates ((c j).coordinates x.val)).1 = 0 :=
        (surfaceBoundaryPoint_iff_chart_zero (hc j) ((c j).source_subset hx)).1 x.property
      have he : read y = x := by
        apply Subtype.ext
        have hS : (c j).source ⊆ (c j).coordinates.source := by
          simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
            using (c j).source_subset
        apply (c j).coordinates.injOn (hS (hSource y hy)) (hS hx)
        apply chartProductCoordinates.injective
        exact (hCoord y hy).trans (Prod.ext h0.symm rfl)
      simp [ψ, indicator_of_mem hy, he]
    · change r.face.indicator (k ∘ read) y = k x
      rw [indicator_of_notMem hy]
      by_contra hn
      have hKx : x ∈ tsupport k := subset_closure (by simpa [eq_comm] using hn)
      have hU := hk hKx
      have hEq : inv x = y := by
        have h := congrArg Prod.snd (hCoord (inv x) (hMaps hU))
        rw [hRight hU] at h
        exact h.symm
      exact hy (hEq ▸ hMaps hU)
  · rw [surfaceRectangleTraceProfile, indicator_of_notMem hx]
    by_contra hn
    have hKx : x ∈ tsupport k := subset_closure (by simpa [eq_comm] using hn)
    have hU := hk hKx
    exact hx (hRight hU ▸ hSource (inv x) (hMaps hU))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceRectangleTest_of_intrinsic_face
