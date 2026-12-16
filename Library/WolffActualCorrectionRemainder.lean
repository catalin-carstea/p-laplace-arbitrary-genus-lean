import WolffPreparedFullDiscRemainder
import WolffFullDiscRemainderOnGraph
import WolffPreparedCorrectionWindows

noncomputable section

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open Filter Function Matrix MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "Mat" => (Fin 2 × Fin 2)

private def FullDiscRemainderChartData.congr_reads
    {U : Opens E} {h A H : ℝ} {N : ℕ} {β : Type*} [Fintype β]
    {a a' : E → E} {c c' P P' W W' : Mat → E → ℝ} {q q' : E → ℝ}
    (D : FullDiscRemainderChartData (U := U) (h := h) H A N β a c P W q)
    (ha : EqOn a a' U) (hc : ∀ k, EqOn (c k) (c' k) U) (hP : ∀ k, EqOn (P k) (P' k) U)
    (hW : ∀ k, EqOn (W k) (W' k) U) (hq : EqOn q q' U) :
    FullDiscRemainderChartData (U := U) (h := h) H A N β a' c' P' W' q' := by
  have hMem := ae_restrict_mem (μ := (volume : Measure E)) U.isOpen.measurableSet
  exact ⟨D.cover,D.shape,D.overlap_le,D.background,D.frame,D.transpose,D.weight,D.normalize,D.jets,D.radial,
    D.background_read.trans (hMem.mono ha),fun k => (D.frame_read k).trans (hMem.mono (hc k)),
    fun k => (D.transpose_read k).trans (hMem.mono (hP k)),
    fun k => (D.weight_read k).trans (hMem.mono (hW k)),D.normalize_read.trans (hMem.mono hq)⟩

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [Fintype ι]

/-- Apply the wavelength-independent full-disc radius and constant to the
actual correction atlas, preserving the intrinsic coefficient reads. -/
theorem PreparedCorrectionWindows.actualRemainderPair
    {μ : Measure M} {D G : Opens M} {Ω W : ι → Opens E} {g : ι → OpenPartialHomeomorph M E}
    {B : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω} {δ h : ℝ} {N : ℕ}
    (windows : PreparedCorrectionWindows μ D G Ω W g B δ h N)
    {p A₀ H₀ radius K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hEstimate : FullDiscSharedEstimate p A₀ H₀ N radius K₀) (hh : 0 < h)
    (a : M → E) (P Wgt : Mat → M → ℝ) (q : M → ℝ)
    (hData : ∀ i, ∀ R : WolffAffineRemainderCover (windows.V i) h (↥(↑(windows.centers i) : Set E)),
      (∀ j, R.rescaled j = discHalfDiscModel 0 2 false) → R.overlap ≤ N →
      Nonempty (FullDiscRemainderChartData (U := windows.V i) (h := h) H₀ A₀ N
        (↥(↑(windows.centers i) : Set E)) (a ∘ (g i).symm) adaptedCoordinateFrame
        (fun k => P k ∘ (g i).symm) (fun k => Wgt k ∘ (g i).symm) (q ∘ (g i).symm)))
    (r s : ChartSobolevGraph windows.V 4 (developingAtlasChartReadL windows.atlas))
    (hr : normalizedSurfaceGraphNorm h r ≤ radius) (hs : normalizedSurfaceGraphNorm h s ≤ radius) :
    ∃ rem : ChartSobolevGraph windows.V 2 (developingAtlasChartReadL windows.atlas),
      DevelopingRemainderRead windows.atlas p h (fun x : windows.U => a x)
        (fun k _ => adaptedCoordinateFrame k 0) (fun k (x : windows.U) => P k x)
        (fun k (x : windows.U) => Wgt k x) (fun x : windows.U => q x) r s rem ∧
      normalizedSurfaceGraphNorm h rem ≤ (Real.sqrt 2 * K₀) *
        (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) * normalizedSurfaceGraphNorm h (r-s) :=

  let β (i : ι) := ↥(↑(windows.centers i) : Set E)
  let L := developingAtlasChartReadL windows.atlas
  let a' (x : windows.U) := a x
  let c' (k : Mat) (_ : windows.U) := adaptedCoordinateFrame k 0
  let P' (k : Mat) (x : windows.U) := P k x
  let W' (k : Mat) (x : windows.U) := Wgt k x
  let q' (x : windows.U) := q x
  let data : ∀ i, FullDiscRemainderChartData (U := windows.V i) (h := h) H₀ A₀ N
      (β i) (a' ∘ windows.atlas.read i) (fun k => c' k ∘ windows.atlas.read i)
      (fun k => P' k ∘ windows.atlas.read i) (fun k => W' k ∘ windows.atlas.read i)
      (q' ∘ windows.atlas.read i) := fun i => Classical.choice (by
        let R := (windows.discs i).choose
        let hCover := (windows.discs i).choose_spec
        let model := (hData i R hCover.2.1 hCover.2.2).some
        refine ⟨model.congr_reads (fun x hx => ?_) (fun _ _ _ => rfl) (fun k x hx => ?_)
          (fun k x hx => ?_) (fun x hx => ?_)⟩
        · exact congrArg a (windows.inverse i x hx).symm
        · exact congrArg (P k) (windows.inverse i x hx).symm
        · exact congrArg (Wgt k) (windows.inverse i x hx).symm
        · exact congrArg q (windows.inverse i x hx).symm)
  let hPair := fullDisc_developingRemainderPair windows.atlas L
    (fun f i => developingAtlasChartReadL_ae windows.atlas f i)
    hK₀ hEstimate hh β a' c' P' W' q' data r s hr hs
  ⟨_, hPair⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.actualRemainderPair
