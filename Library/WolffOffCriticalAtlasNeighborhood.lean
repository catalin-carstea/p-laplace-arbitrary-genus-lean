import WolffOffCriticalSurfaceNeighborhood

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti Matrix
open scoped ContDiff Manifold Distributions Topology Gradient ENNReal Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- The actual developed chart reads are valid on the exact physical
inverse sheets, so planar regularity transfers on a neighborhood of the
original compact trace. -/
theorem exists_offCriticalNeighborhood_of_developingAtlas_reads
    {n : ℕ∞ω} (hn : n ≤ (∞ : ℕ∞ω)) {D : Opens M} (hD : Nonempty D) {ν : Measure D}
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ) (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    {u : M → ℝ} (g : ι → E → ℝ)
    (hChart : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u (A.read i x) = g i x)
    (hOne : ∀ i, ContDiffOn ℝ 1 (g i) ((e i).subtypeRestr hD).target)
    (hReg : ∀ i, ContDiffOn ℝ n (g i) (((e i).subtypeRestr hD).target ∩ {x | ∇ (g i) x ≠ 0}))
    (j : N → M) (hj : ContMDiff I I 1 j) (hjD : ∀ x, j x ∈ D)
    (hNZ : ∀ x, Dₘ (u ∘ j) x ≠ 0) :
    ∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) n u V ∧
      (∀ x ∈ V, Dₘ u x ≠ 0) := by
  let U (i : ι) : Opens M := ⟨(e i).source ∩ D, (e i).open_source.inter D.isOpen⟩
  let Ω (i : ι) := developingBranchDomain ((e i).subtypeRestr hD)
  have hCover : (D : Set M) ⊆ ⋃ i, (U i : Set M) := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (A.covers (mem_univ (⟨y, hy⟩ : D)))
    rw [hPatch] at hi
    exact mem_iUnion_of_mem i ⟨hi, hy⟩
  have hMaps (i : ι) : MapsTo κ (U i) (Ω i) := by
    intro y hy
    have hyD : (⟨y, hy.2⟩ : D) ∈ ((e i).subtypeRestr hD).source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hy.1
    have h := ((e i).subtypeRestr hD).map_source hyD
    change e i y ∈ Ω i at h
    rwa [he i hy.1] at h
  have hEq (i : ι) : EqOn u (g i ∘ κ) (U i) := by
    intro y hy
    have hT := hMaps i hy
    change κ y ∈ ((e i).subtypeRestr hD).target at hT
    have hP : (A.read i (κ y) : M) = y :=
      (hRead i (κ y) hT).trans ((congrArg (e i).symm (he i hy.1).symm).trans ((e i).left_inv hy.1))
    have hC := hChart i (κ y) hT
    rw [hP] at hC
    exact hC
  exact exists_offCriticalNeighborhood_of_local_reads hn hκ hImm U Ω hCover
    (fun _ => inter_subset_right) hMaps g hEq hOne hReg j hj hjD hNZ

/-- Checked C³ neighborhood of the original physical surface for the
literal corrected scalar and its actual weighted weak read on every
developing sheet. -/
theorem exists_C3_offCriticalNeighborhood_of_developingAtlas_tests
    {D : Opens M} (hD : Nonempty D) {ν : Measure D}
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ) (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    {u : M → ℝ} (g : ι → E → ℝ)
    (hChart : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u (A.read i x) = g i x)
    (hOne : ∀ i, ContDiffOn ℝ 1 (g i) ((e i).subtypeRestr hD).target)
    {p : ℝ} (hp : 1 < p) (B : ι → E → Mat₂)
    (hB : ∀ i, ContDiffOn ℝ 3 (B i) ((e i).subtypeRestr hD).target)
    (hPos : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (B i x).PosDef)
    (hWeak : ∀ i (φ : 𝓓(developingBranchDomain ((e i).subtypeRestr hD), ℝ)),
      (∫ x in ((e i).subtypeRestr hD).target, fderiv ℝ (φ : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (B i x) (WithLp.ofLp (∇ (g i) x))))) = 0)
    (j : N → M) (hj : ContMDiff I I 1 j) (hjD : ∀ x, j x ∈ D)
    (hNZ : ∀ x, Dₘ (u ∘ j) x ≠ 0) :
    ∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) 3 u V ∧
      (∀ x ∈ V, Dₘ u x ≠ 0) := by
  refine exists_offCriticalNeighborhood_of_developingAtlas_reads (by simp) hD κ hκ hImm e he A hPatch
    hRead g hChart hOne ?_ j hj hjD hNZ
  intro i
  exact contDiffOn_three_offCritical_of_weightedChartTests hp (hB i) (hPos i) (hOne i) (fun φ => hWeak i φ)

/-- A smooth neighborhood of the original physical surface follows from
the finite-order off-critical bootstrap for the same weighted flux. -/
theorem exists_smooth_offCriticalNeighborhood_of_developingAtlas_tests
    {D : Opens M} (hD : Nonempty D) {ν : Measure D}
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ) (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    {u : M → ℝ} (g : ι → E → ℝ)
    (hChart : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u (A.read i x) = g i x)
    (hOne : ∀ i, ContDiffOn ℝ 1 (g i) ((e i).subtypeRestr hD).target)
    {p : ℝ} (hp : 1 < p) (step : WeightedChartOffCriticalStep p) (B : ι → E → Mat₂)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) ((e i).subtypeRestr hD).target)
    (hPos : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (B i x).PosDef)
    (hWeak : ∀ i (φ : 𝓓(developingBranchDomain ((e i).subtypeRestr hD), ℝ)),
      (∫ x in ((e i).subtypeRestr hD).target, fderiv ℝ (φ : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (B i x) (WithLp.ofLp (∇ (g i) x))))) = 0)
    (j : N → M) (hj : ContMDiff I I 1 j) (hjD : ∀ x, j x ∈ D)
    (hNZ : ∀ x, Dₘ (u ∘ j) x ≠ 0) :
    ∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u V ∧
      (∀ x ∈ V, Dₘ u x ≠ 0) := by
  refine exists_offCriticalNeighborhood_of_developingAtlas_reads le_rfl hD κ hκ hImm e he A hPatch
    hRead g hChart hOne ?_ j hj hjD hNZ
  intro i
  exact contDiffOn_infty_offCritical_of_weightedChartTests hp step (hB i) (hPos i) (hOne i)
    (fun φ => hWeak i φ)

#print axioms exists_C3_offCriticalNeighborhood_of_developingAtlas_tests
#print axioms exists_smooth_offCriticalNeighborhood_of_developingAtlas_tests
end PLaplaceGenus.Wolff
