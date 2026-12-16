import WolffBufferedFullDiscAtlas
import WolffMovingWindowGeometry
import WolffNestedInverseSheetLpRead

noncomputable section

open Function MeasureTheory Metric Set Topology TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]

/-- The full-disc correction atlas and its ambient L² reads. The outer
reads and the correction reads act on the same measure on the larger
inverse region. -/
structure PreparedCorrectionWindows
    (μ : Measure M) (D G : Opens M) (Ω W : ι → Opens E)
    (g : ι → OpenPartialHomeomorph M E)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (δ h : ℝ) (N : ℕ) where
  K : ι → Set E
  centers : ι → Finset E
  V : ι → Opens E
  U : Opens M
  subset : D ≤ U
  outer : U ≤ G
  union_eq : (U : Set M) = ⋃ i, (g i).symm '' (V i : Set E)
  compact : ∀ i, IsCompact (K i)
  core : ∀ i, (V i : Set E) ⊆ K i
  inner : ∀ i, closure (Ω i : Set E) ⊆ V i
  wide : ∀ i, V i ≤ W i
  margin : ∀ i q, q ∈ K i → closedBall q (δ / 2) ⊆ W i
  discs : ∀ i, ∃ Q : WolffAffineRemainderCover (V i) h (↥(↑(centers i) : Set E)),
    Q.center = Subtype.val ∧ (∀ j, Q.rescaled j = discHalfDiscModel 0 2 false) ∧ Q.overlap ≤ N
  atlas : DevelopingScalarAtlas (developingSubdomainMeasure μ U) V
  inverse : ∀ i q, q ∈ V i → (atlas.read i q : M) = (g i).symm q
  nested : ∀ i q, q ∈ Ω i → atlas.read i q = ⟨(A.read i q : M), subset (A.read i q).property⟩
  read : ∀ i, Lp ℝ 2 (μ.restrict G) →L[ℝ] ChartValue (V i)
  wideRead : ∀ i, Lp ℝ 2 (μ.restrict G) →L[ℝ] ChartValue (W i)
  read_exact : ∀ i f, (read i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (V i)]
    (f : M → ℝ) ∘ (g i).symm
  wide_exact : ∀ i f, (wideRead i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (W i)]
    (f : M → ℝ) ∘ (g i).symm
  wide_contract : ∀ i f, ‖wideRead i f‖ ≤ ‖f‖
  read_agree : ∀ i f, (read i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (V i)]
    (wideRead i f : E → ℝ)
  wide_target : ∀ i, (W i : Set E) ⊆ (g i).target
  wide_physical : ∀ i, (g i).symm '' (W i : Set E) ⊆ G

variable [Nonempty M]

/-- Move the fixed reference cores and windows by the same prepared
homeomorphism. Select the protected correction region and both exact
ambient reads with overlap bound independent of the wavelength. -/
theorem exists_preparedCorrectionWindows :
    ∃ N : ℕ, ∀ {D G : Opens M} (_hD : Nonempty D)
      (e g : ι → OpenPartialHomeomorph M E) (F : ι → E ≃ₜ E)
      (μ : Measure M) (Φ : M → E) (_hΦ : Measurable Φ)
      (_hg : ∀ i, EqOn (g i) Φ (g i).source)
      (_hArea : ∀ i, Measure.map (g i).symm ((volume : Measure E).restrict (g i).target) =
        μ.restrict (g i).source)
      (_hInv : ∀ i, ((g i).symm : E → M) = (e i).symm ∘ (F i).symm)
      (Ω W : ι → Opens E) (Ω₀ W₀ : ι → Opens E) (K₀ : ι → Set E)
      (_hΩ : ∀ i, (Ω i : Set E) = F i '' (Ω₀ i : Set E))
      (_hW : ∀ i, (W i : Set E) = F i '' (W₀ i : Set E))
      (_hTarget : ∀ i, (W i : Set E) ⊆ (g i).target)
      (_hWide : ∀ i, (e i).symm '' (W₀ i : Set E) ⊆ G)
      (_hCover : (D : Set M) = ⋃ i, (e i).symm '' (Ω₀ i : Set E))
      (_hK₀ : ∀ i, IsCompact (K₀ i)) (_hΩK : ∀ i, (Ω₀ i : Set E) ⊆ K₀ i)
      {δ h : ℝ} (_hδ : 0 < δ) (_hh : 0 < h) (_hDisc : 2 * h ≤ δ / 4)
      (_hMargin : ∀ i q, q ∈ K₀ i → closedBall (F i q) δ ⊆ W i)
      (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
      (_hA : ∀ i q, q ∈ Ω i → (A.read i q : M) = (g i).symm q),
      Nonempty (PreparedCorrectionWindows μ D G Ω W g A δ h N) := by
  classical
  obtain ⟨N, hAtlas⟩ := exists_buffered_fullDisc_atlas
  refine ⟨N, ?_⟩
  intro D G hD e g F μ Φ hΦ hg hArea hInv Ω W Ω₀ W₀ K₀ hΩ hW hTarget hWide
    hCover hK₀ hΩK δ h hδ hh hDisc hMargin A hA
  let K (i : ι) := F i '' K₀ i
  have hK (i : ι) : IsCompact (K i) := (hK₀ i).image (F i).continuous
  have hInK (i : ι) : (Ω i : Set E) ⊆ K i := by
    rw [hΩ i]
    exact image_mono (hΩK i)
  have hBuf (i : ι) (q : E) (hq : q ∈ K i) : closedBall q δ ⊆ W i := by
    obtain ⟨z,hz,rfl⟩ := hq
    exact hMargin i z hz
  have hG (i : ι) : (g i).symm '' (W i : Set E) ⊆ G := by
    rw [hW i,movingWindow_inverse_image _ _ _ (hInv i)]
    exact hWide i
  have hD' : (D : Set M) = ⋃ i, (g i).symm '' (Ω i : Set E) := by
    rw [hCover]
    exact iUnion_congr fun i => by rw [hΩ i,movingWindow_inverse_image _ _ _ (hInv i)]
  obtain ⟨K',S,V,U,hDU,hUG,hUnion,hData,hDiscs,B,hB,hNest⟩ :=
    hAtlas hδ hh hDisc μ Φ hΦ g hg hArea D G hD Ω W K hK hInK hBuf hTarget hG hD' A hA
  have hReads (i : ι) := exists_nestedInverseSheet_chartReadL_of_window μ (g i)
    (hArea i) (hData i).2.2.2.2.1 (hTarget i) (hG i)
  choose J Jwide _hContract hJwide hJ hExact hAgree using hReads
  exact ⟨{
    K := K'
    centers := S
    V := V
    U := U
    subset := hDU
    outer := hUG
    union_eq := hUnion
    compact := fun i => (hData i).1
    core := fun i => (hData i).2.1
    inner := fun i => (hData i).2.2.2.1
    wide := fun i => (hData i).2.2.2.2.1
    margin := fun i => (hData i).2.2.2.2.2
    discs := hDiscs
    atlas := B
    inverse := hB
    nested := hNest
    read := J
    wideRead := Jwide
    read_exact := hJ
    wide_exact := hExact
    wide_contract := hJwide
    read_agree := hAgree
    wide_target := hTarget
    wide_physical := hG
  }⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedCorrectionWindows
