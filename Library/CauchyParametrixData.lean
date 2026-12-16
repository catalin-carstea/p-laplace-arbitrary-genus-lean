import CauchyParametrixPush

/-!
# Localized partition coefficients and cutoffs for the Cauchy parametrix

For a finite holomorphic chart family `F` covering a compact `X` and a partition of unity `ρ`
subordinate to the open sets `coreSet i`:

* `HolChartFamily.partitionChartSupport ρ i = chart i '' tsupport (ρ i)` is compact and lies in
  `interior (core i)` (`isCompact_partitionChartSupport`, `partitionChartSupport_subset`).
* `HolChartFamily.localPartition ρ i` : the chart-`i` coefficient of `ρ i`, extended by zero off the
  chart target. It is `C^∞` on `ℂ` with compact support in `partitionChartSupport ρ i`.
* `exists_cutoff` : smooth cutoffs equal to one near a compact set, compactly supported in an open
  set.
* `HolChartFamily.ParametrixData F X` : the partition together with cutoffs `χ i`, `C^∞`,
  compactly supported in `interior (core i)` and equal to one on an open neighbourhood of
  `partitionChartSupport ρ i`; `HolChartFamily.exists_parametrixData` constructs it.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- **Smooth cutoffs.** A smooth function equal to one on an open neighbourhood of a compact set
`C` with compact support inside an open set `V ⊇ C`. -/
theorem exists_cutoff {C V : Set ℂ} (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      ∃ U, IsOpen U ∧ C ⊆ U ∧ EqOn χ 1 U := by
  obtain ⟨L, hL, hCL, hLV⟩ := exists_compact_between hC hV hCV
  obtain ⟨f, h1, h0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := (⊤ : ℕ∞)) hC.isClosed hCL
  obtain ⟨U, hU, hCU, hUf⟩ := mem_nhdsSet_iff_exists.1 h1
  have hsupp : tsupport (fun z => (f z : ℂ)) ⊆ L := by
    refine closure_minimal (fun z hz => ?_) hL.isClosed
    by_contra hzL
    exact hz (by simp [h0 z hzL])
  refine ⟨fun z => (f z : ℂ), ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.1 f.contMDiff),
    hL.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hLV, U, hU, hCU,
    fun z hz => ?_⟩
  have : f z = 1 := hUf hz
  simp [this]

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

theorem isCompact_symm_image_core (i : ι) : IsCompact ((F.chart i).symm '' F.core i) :=
  (F.isCompact_core i).image_of_continuousOn
    ((F.chart i).continuousOn_symm.mono (F.core_subset_target i))

/-- The part of the core of chart `i` lying over `X` is compact. -/
theorem isCompact_coreSlice [T2Space Y] {X : Set Y} (hX : IsCompact X) (i : ι) :
    IsCompact (F.coreSlice X i) :=
  (F.isCompact_core i).of_isClosed_subset
    (((F.chart i).continuousOn_symm.mono (F.core_subset_target i)).preimage_isClosed_of_isClosed
      (F.isCompact_core i).isClosed hX.isClosed) inter_subset_left

theorem coreSlice_subset_target (X : Set Y) (i : ι) : F.coreSlice X i ⊆ (F.chart i).target :=
  inter_subset_left.trans (F.core_subset_target i)

/-- The open part of the chart target lying over `interior X`. -/
def interiorSlice (X : Set Y) (i : ι) : Set ℂ :=
  (F.chart i).target ∩ (F.chart i).symm ⁻¹' interior X

theorem isOpen_interiorSlice (X : Set Y) (i : ι) : IsOpen (F.interiorSlice X i) :=
  (F.chart i).continuousOn_symm.isOpen_inter_preimage (F.chart i).open_target isOpen_interior

theorem transition_mem_interiorSlice {X : Set Y} {i j : ι} {z : ℂ} (hz : z ∈ F.overlap j i)
    (hzX : (F.chart j).symm z ∈ interior X) : F.transition j i z ∈ F.interiorSlice X i := by
  refine ⟨F.transition_mem_target hz, ?_⟩
  rw [Set.mem_preimage, F.symm_transition hz]
  exact hzX

variable {K : Set Y} (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y K)

/-- The support of `ρ i` read in the coordinates of chart `i`. -/
def partitionChartSupport (i : ι) : Set ℂ := F.chart i '' tsupport (ρ i)

variable {F ρ}

theorem isCompact_tsupport_partition [T2Space Y] (hρ : ρ.IsSubordinate F.coreSet) (i : ι) :
    IsCompact (tsupport (ρ i)) :=
  (F.isCompact_symm_image_core i).of_isClosed_subset (isClosed_tsupport _)
    ((hρ i).trans (image_mono interior_subset))

theorem isCompact_partitionChartSupport [T2Space Y] (hρ : ρ.IsSubordinate F.coreSet) (i : ι) :
    IsCompact (F.partitionChartSupport ρ i) :=
  (isCompact_tsupport_partition hρ i).image_of_continuousOn
    ((F.chart i).continuousOn.mono ((hρ i).trans (F.coreSet_subset_source i)))

/-- **Item (a)**: the support of `ρ i`, in the coordinates of chart `i`, lies in the interior of
the core. -/
theorem partitionChartSupport_subset (hρ : ρ.IsSubordinate F.coreSet) (i : ι) :
    F.partitionChartSupport ρ i ⊆ interior (F.core i) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hρ i hy
  rw [(F.chart i).right_inv (F.core_subset_target i (interior_subset hw))]
  exact hw

theorem partitionChartSupport_subset_target (hρ : ρ.IsSubordinate F.coreSet) (i : ι) :
    F.partitionChartSupport ρ i ⊆ (F.chart i).target :=
  (partitionChartSupport_subset hρ i).trans (interior_subset.trans (F.core_subset_target i))

variable (F ρ) in
/-- The chart-`i` coefficient of `ρ i`, extended by zero off the target of chart `i`. -/
def localPartition (i : ι) : ℂ → ℂ :=
  (F.chart i).target.indicator (F.partitionCoeff ρ i i)

theorem localPartition_of_mem {i : ι} {z : ℂ} (hz : z ∈ (F.chart i).target) :
    F.localPartition ρ i z = (ρ i ((F.chart i).symm z) : ℂ) :=
  indicator_of_mem hz _

theorem support_localPartition_subset (i : ι) :
    support (F.localPartition ρ i) ⊆ F.partitionChartSupport ρ i := by
  intro z hz
  by_cases hzt : z ∈ (F.chart i).target
  · rw [mem_support, localPartition_of_mem hzt] at hz
    refine ⟨(F.chart i).symm z, subset_tsupport _ ?_, (F.chart i).right_inv hzt⟩
    intro h
    exact hz (by simp [h])
  · exact absurd (indicator_of_notMem hzt _) hz

theorem tsupport_localPartition_subset [T2Space Y] (hρ : ρ.IsSubordinate F.coreSet) (i : ι) :
    tsupport (F.localPartition ρ i) ⊆ F.partitionChartSupport ρ i :=
  closure_minimal (support_localPartition_subset i)
    (isCompact_partitionChartSupport hρ i).isClosed

theorem hasCompactSupport_localPartition [T2Space Y] (hρ : ρ.IsSubordinate F.coreSet) (i : ι) :
    HasCompactSupport (F.localPartition ρ i) :=
  (isCompact_partitionChartSupport hρ i).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_localPartition_subset hρ i)

/-- The localized partition coefficients are `C^∞` on the whole plane. -/
theorem contDiff_localPartition [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]
    (hρ : ρ.IsSubordinate F.coreSet) (i : ι) : ContDiff ℝ ∞ (F.localPartition ρ i) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (F.chart i).target
  · have h := ((F.partitionCoeff_mem ρ i).2 i).contDiffAt
      ((F.chart i).open_target.mem_nhds hz)
    exact h.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((F.chart i).open_target.mem_nhds hz) fun w hw => indicator_of_mem hw _)
  · have hC : z ∉ F.partitionChartSupport ρ i := fun h =>
      hz (partitionChartSupport_subset_target hρ i h)
    exact (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        ((isCompact_partitionChartSupport hρ i).isClosed.isOpen_compl.mem_nhds hC)
        fun w hw => notMem_support.1 fun h => hw (support_localPartition_subset i h))

/-- Off the target of chart `j`, `ρ i ∘ (chart j).symm` vanishes outside `overlap j i`. -/
theorem partition_eq_zero_of_notMem_overlap (hρ : ρ.IsSubordinate F.coreSet) {i j : ι}
    {z : ℂ} (hzi : z ∉ F.overlap j i) (hz : z ∈ (F.chart j).target) :
    ρ i ((F.chart j).symm z) = 0 :=
  F.partition_eq_zero_of_notMem hρ fun h => hzi ⟨hz, F.coreSet_subset_source i h⟩

variable (F) in
/-- **Data for the patched Cauchy operator**: a smooth partition of unity near `X` subordinate to
the chart cores, and cutoffs `χ i` (compactly supported in the interior of the core, equal to one
on an open neighbourhood of the support of `ρ i` read in chart `i`). -/
structure ParametrixData (X : Set Y) where
  /-- A compact neighbourhood of `X` on which the partition sums to one. -/
  nbhd : Set Y
  /-- The partition of unity. -/
  ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y nbhd
  isCompact_nbhd : IsCompact nbhd
  subset_interior_nbhd : X ⊆ interior nbhd
  subordinate : ρ.IsSubordinate F.coreSet
  /-- The cutoffs, in chart coordinates. -/
  χ : ι → ℂ → ℂ
  contDiff_χ : ∀ i, ContDiff ℝ ∞ (χ i)
  hasCompactSupport_χ : ∀ i, HasCompactSupport (χ i)
  tsupport_χ : ∀ i, tsupport (χ i) ⊆ interior (F.core i)
  /-- An open neighbourhood of the chart support of `ρ i` on which `χ i = 1`. -/
  U : ι → Set ℂ
  isOpen_U : ∀ i, IsOpen (U i)
  partitionChartSupport_subset_U : ∀ i, F.partitionChartSupport ρ i ⊆ U i
  χ_eq_one : ∀ i, EqOn (χ i) 1 (U i)

/-- **Existence of parametrix data** for a compact set covered by a finite chart family. -/
theorem exists_parametrixData [T2Space Y] [SigmaCompactSpace Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]
    {X : Set Y} (hX : IsCompact X) (hF : F.covers X) : Nonempty (F.ParametrixData X) := by
  obtain ⟨K, ρ, hK, hXK, hρ⟩ := F.exists_partition hX hF
  have hχ : ∀ i, ∃ χ : ℂ → ℂ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ interior (F.core i) ∧
      ∃ U, IsOpen U ∧ F.partitionChartSupport ρ i ⊆ U ∧ EqOn χ 1 U := fun i =>
    exists_cutoff (isCompact_partitionChartSupport hρ i) isOpen_interior
      (partitionChartSupport_subset hρ i)
  choose χ hχs hχc hχt U hU hCU hχ1 using hχ
  exact ⟨⟨K, ρ, hK, hXK, hρ, χ, hχs, hχc, hχt, U, hU, hCU, hχ1⟩⟩

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_cutoff
#print axioms PLaplaceGenus.HolChartFamily.isCompact_coreSlice
#print axioms PLaplaceGenus.HolChartFamily.partitionChartSupport_subset
#print axioms PLaplaceGenus.HolChartFamily.isCompact_partitionChartSupport
#print axioms PLaplaceGenus.HolChartFamily.contDiff_localPartition
#print axioms PLaplaceGenus.HolChartFamily.hasCompactSupport_localPartition
#print axioms PLaplaceGenus.HolChartFamily.exists_parametrixData
