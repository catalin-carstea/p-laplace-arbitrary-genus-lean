import WolffPreparedCorrectionWindows
import WolffProtectedClosedH4Jet
import WolffSurfaceRemainderGraphBound

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Topology TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

/-- The protected first-jet bound depends on the overlap constant. -/
def protectedCorrectionJetConstant (N : ℕ) : ℝ :=
  (exists_protected_closedH4Jet_of_fullDisc_cover.{0} N).choose

theorem protectedCorrectionJetConstant_nonneg (N : ℕ) :
    0 ≤ protectedCorrectionJetConstant N :=
  (exists_protected_closedH4Jet_of_fullDisc_cover.{0} N).choose_spec.1

private theorem closedJet_bound_of_eq
    {Ω : Opens E} {h B : ℝ} {u v : ChartH Ω 4} (he : u = v)
    (J : PhysicalClosedH4Jet Ω h v) (hJ : ∀ x, ‖J.scaledDisplacement x‖ ≤ B) :
    ∃ J' : PhysicalClosedH4Jet Ω h u, ∀ x, ‖J'.scaledDisplacement x‖ ≤ B := by
  cases he
  exact ⟨J,hJ⟩

private theorem protectedCorrectionJet_on_cover
    {Ω V : Opens E} {h : ℝ} {ι : Type} [Fintype ι]
    {N : ℕ} (hh : 0 < h) (hΩ : Ω ≤ V) (hInner : closure (Ω : Set E) ⊆ V)
    (Q : WolffAffineRemainderCover V h ι)
    (hShape : ∀ j, Q.rescaled j = discHalfDiscModel 0 2 false) (hN : Q.overlap ≤ N)
    (u : ChartH V 4) :
    ∃ J : PhysicalClosedH4Jet Ω h (Wkp.restrictL hΩ 4 u),
      ∀ x, ‖J.scaledDisplacement x‖ ≤ protectedCorrectionJetConstant N * normalizedChartNorm h 4 u :=
  (exists_protected_closedH4Jet_of_fullDisc_cover.{0} N).choose_spec.2 hh hΩ hInner Q hShape hN u

/-- Read a closed jet of the restricted correction on the original
forcing window. The bound uses the larger graph norm. -/
theorem PreparedCorrectionWindows.exists_protected_jet
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
    {μ : Measure M} {D G : Opens M} {Ω W : ι → Opens E}
    {g : ι → OpenPartialHomeomorph M E}
    {A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω}
    {δ h : ℝ} {N : ℕ} (hh : 0 < h)
    (Q : PreparedCorrectionWindows μ D G Ω W g A δ h N)
    {K : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ Q.U) →L[ℝ] ChartValue (Q.V i)}
    {L : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i)}
    (r : ChartSobolevGraph Q.V 4 K) (s : ChartSobolevGraph Ω 4 L)
    (i : ι) (hΩ : Ω i ≤ Q.V i) (hRestrict : s.val.2 i = Wkp.restrictL hΩ 4 (r.val.2 i)) :
    ∃ J : PhysicalClosedH4Jet (Ω i) h (s.val.2 i),
      ∀ x, ‖J.scaledDisplacement x‖ ≤ protectedCorrectionJetConstant N * normalizedSurfaceGraphNorm h r := by
  let cover := (Q.discs i).choose
  let hCover := (Q.discs i).choose_spec
  let hLocal := protectedCorrectionJet_on_cover hh hΩ (Q.inner i) cover
    hCover.2.1 hCover.2.2 (r.val.2 i)
  let J := hLocal.choose
  have hJ : ∀ x, ‖J.scaledDisplacement x‖ ≤
      protectedCorrectionJetConstant N * normalizedChartNorm h 4 (r.val.2 i) := hLocal.choose_spec
  have hNorm : normalizedChartNorm h 4 (r.val.2 i) ≤ normalizedSurfaceGraphNorm h r :=
    chartNorm_le_normalizedSurfaceGraphNorm hh r i
  have hBound (x : closure (Ω i : Set E)) :
      ‖J.scaledDisplacement x‖ ≤ protectedCorrectionJetConstant N * normalizedSurfaceGraphNorm h r :=
    (hJ x).trans (mul_le_mul_of_nonneg_left hNorm (protectedCorrectionJetConstant_nonneg N))
  exact closedJet_bound_of_eq hRestrict J hBound

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedCorrectionWindows.exists_protected_jet
