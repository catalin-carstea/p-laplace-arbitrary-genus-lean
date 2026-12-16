import WolffPreparedForcingAtlas
import WolffPreparedCorrectionWindows
import WolffActualReferenceMovingTransitions

noncomputable section

set_option maxHeartbeats 950000

open Function Filter MeasureTheory Metric Set Topology TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [Nonempty M] [Fintype ι]

/-- The forcing and full-disc correction atlases at one wavelength use
the same inverse sheets, graph reads and physical subdomain. -/
theorem exists_preparedDomainFamily
    {D G : Opens M} (hD : Nonempty D)
    {c : ι → RelativelyCompactSurfaceChart M} {e : ι → OpenPartialHomeomorph M E}
    (R : ReferenceDevelopingWindows c e D G)
    (μ : ℝ → Measure M) (Φ : ℝ → M → E) (hΦ : ∀ h, Measurable (Φ h))
    (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    (hInv : ∀ h i, ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hg : ∀ h i, EqOn (g h i) (Φ h) (g h i).source)
    (hArea : ∀ h i, Measure.map (g h i).symm ((volume : Measure E).restrict (g h i).target) =
      (μ h).restrict (g h i).source)
    (hTarget : ∀ h i, F h i '' (R.Vdev i : Set E) ⊆ (g h i).target)
    {ε δ : ℝ} (hδ : 0 < δ)
    (hMargin : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ R.L₀ i →
      closedBall (F h i q) δ ⊆ F h i '' (R.Vdev i : Set E)) :
    let Ω (h : ℝ) (i : ι) := modulatedDevelopingWindow (F h i) (R.Ωdev i)
    let W (h : ℝ) (i : ι) := modulatedDevelopingWindow (F h i) (R.Vdev i)
    let g' (h : ℝ) (i : ι) := developingWindowBranch (g h i) (Ω h i)
    ∀ (J : ∀ h i, Lp ℝ 2 ((μ h).restrict D) →L[ℝ] ChartValue (Ω h i)),
    (∀ h i f, (J h i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω h i)]
      (f : M → ℝ) ∘ (g h i).symm) →
    ∃ N : ℕ, ∀ h ∈ Ioc (0 : ℝ) ε, 2*h ≤ δ/4 →
      (∀ i, EqOn (g' h i) (Φ h) (g' h i).source) ∧ (∀ i, (g' h i).source ⊆ D) ∧
      (Ω h = fun i => developingBranchDomain ((g' h i).subtypeRestr hD)) ∧
      ∃ A : DevelopingScalarAtlas (developingSubdomainMeasure (μ h) D) (Ω h),
        (∀ i q, q ∈ Ω h i → (A.read i q : M) = (g h i).symm q) ∧
        (∀ i, A.patch i = Subtype.val ⁻¹' (g' h i).source) ∧
        (∀ i j, (A.overlap i j : Set E) = Φ h '' (Subtype.val '' (A.patch i ∩ A.patch j))) ∧
        J h = developingAmbientChartReadL (μ h) D A ∧
        Nonempty (PreparedCorrectionWindows (μ h) D G (Ω h) (W h) (g h) A δ h N) := by
  intro Ω W g' J hJ
  obtain ⟨N,hCorr⟩ := exists_preparedCorrectionWindows (M := M) (ι := ι)
  refine ⟨N,?_⟩
  intro h hh hDisc
  have hCore (i : ι) : (R.Ωdev i : Set E) ⊆ R.L₀ i := (R.developing_buffers i).2.2.1
  have hWide (i : ι) : R.L₀ i ⊆ R.Vdev i := (R.developing_buffers i).2.2.2.1
  have hPhys (i : ι) : (e i).symm '' (R.Vdev i : Set E) ⊆ G := by
    rw [R.Vdev_image i]
    exact (image_mono (R.buffers i).2.2.2.2.1).trans (R.buffers i).2.2.2.2.2.2
  have hTargetΩ (i : ι) : (Ω h i : Set E) ⊆ (g h i).target :=
    (image_mono ((hCore i).trans (hWide i))).trans (hTarget h i)
  obtain ⟨hEq,hSrc,hDom,A,hRead,hPatch,hOverlap,hCanonical⟩ :=
    exists_preparedForcingAtlas (μ h) D hD (Φ h) (hΦ h) e (g h) (F h) (hInv h) (hg h) (hArea h)
      R.Ωdev (Ω h) R.cover (fun _ => rfl) hTargetΩ (J h) (hJ h)
  have hQ := hCorr hD e (g h) (F h) (μ h) (Φ h) (hΦ h) (hg h) (hArea h) (hInv h)
    (Ω h) (W h) R.Ωdev R.Vdev R.L₀ (fun _ => rfl) (fun _ => rfl) (hTarget h) hPhys R.cover
    (fun i => (R.developing_buffers i).1) hCore hδ hh.1 hDisc (hMargin h hh) A hRead
  exact ⟨hEq,hSrc,hDom,A,hRead,hPatch,hOverlap,hCanonical,hQ⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedDomainFamily
