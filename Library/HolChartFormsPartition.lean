import HolChartForms
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Partitions of unity and sup norms for chart-coefficient forms

* `isManifold_real_of_complex` : a complex manifold of class `C^∞` over `𝓘(ℂ, ℂ)` is a smooth
  real manifold over `𝓘(ℝ, ℂ)` (so Mathlib's smooth partitions of unity apply).
* `HolChartFamily.exists_partition` : for a compact `X` covered by a finite holomorphic chart
  family, a compact neighbourhood `K` of `X` and a smooth partition of unity on `K`
  subordinate to the open sets `coreSet i = (chart i).symm '' interior (core i)`.
* `HolChartFamily.partitionCoeff` : the chart coefficients of the partition functions, smooth
  `(0,0)`-forms.
* `HolChartFamily.supNormOn` : the `ℝ≥0∞`-valued sup norm over `X` of a coefficient family,
  with triangle inequality, homogeneity, submultiplicativity and finiteness for continuous
  coefficients.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

/-- A `C^∞` complex manifold is a `C^∞` real manifold for the same atlas. -/
theorem isManifold_real_of_complex (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ∞ Y] : IsManifold 𝓘(ℝ, ℂ) ∞ Y := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := ((contDiffGroupoid ∞ 𝓘(ℂ, ℂ)).compatible he he').1
  have h1 : ContDiffOn ℂ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using h
  simpa using h1.restrict_scalars ℝ

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### Partition of unity -/

section Partition

/-- A smooth partition of unity adapted to a finite holomorphic chart family: it sums to one
on a compact neighbourhood `K` of `X`, and `tsupport (ρ i) ⊆ coreSet i`. -/
theorem exists_partition [T2Space Y] [SigmaCompactSpace Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} (hX : IsCompact X) (hF : F.covers X) :
    ∃ (K : Set Y) (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y K),
      IsCompact K ∧ X ⊆ interior K ∧ ρ.IsSubordinate F.coreSet := by
  have := isManifold_real_of_complex Y
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace ℂ Y
  obtain ⟨K, hK, hXK, hKU⟩ := exists_compact_between hX (isOpen_iUnion F.isOpen_coreSet) hF
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hK.isClosed F.coreSet
    F.isOpen_coreSet hKU
  exact ⟨K, ρ, hK, hXK, hρ⟩

theorem _root_.SmoothPartitionOfUnity.sum_eq_one_of_fintype [Fintype ι] {K : Set Y}
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y K) {x : Y} (hx : x ∈ K) :
    ∑ i, ρ i x = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact ρ.sum_eq_one hx

/-- The chart coefficients of the partition functions: in chart `j`, the function
`ρ i ∘ (chart j).symm`. -/
def partitionCoeff {K : Set Y} (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y K) (i : ι) :
    ι → ℂ → ℂ :=
  F.ofFun fun y => (ρ i y : ℂ)

theorem contDiffOn_ofFun_of_contMDiff [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {f : Y → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f) (j : ι) :
    ContDiffOn ℝ ∞ (F.ofFun (fun y => (f y : ℂ)) j) (F.chart j).target := by
  have := isManifold_real_of_complex Y
  have hsymm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F.chart j).symm (F.chart j).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (F.chart_mem_atlas j))
  have h := contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hsymm)
  exact ofRealCLM.contDiff.comp_contDiffOn h

/-- The partition functions are smooth `(0,0)`-forms. -/
theorem partitionCoeff_mem [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {K : Set Y} (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y K) (i : ι) :
    F.partitionCoeff ρ i ∈ F.smoothFormSpace 0 0 :=
  ⟨F.ofFun_mem _, fun j => F.contDiffOn_ofFun_of_contMDiff (ρ i).contMDiff j⟩

theorem partitionCoeff_sum [Fintype ι] {K : Set Y} (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y K)
    {j : ι} {z : ℂ} (hz : (F.chart j).symm z ∈ K) :
    ∑ i, F.partitionCoeff ρ i j z = 1 := by
  simp only [partitionCoeff, ofFun]
  rw [← ofReal_sum, ρ.sum_eq_one_of_fintype hz, ofReal_one]

/-- Off `coreSet i`, the partition function `ρ i` vanishes. -/
theorem partition_eq_zero_of_notMem {K : Set Y} {ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, ℂ) Y K}
    (hρ : ρ.IsSubordinate F.coreSet) {i : ι} {y : Y} (hy : y ∉ F.coreSet i) : ρ i y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (hρ i h)

end Partition

/-! ### Sup norm over `X` -/

/-- The part of the core of chart `i` lying over `X`. -/
def coreSlice (X : Set Y) (i : ι) : Set ℂ := F.core i ∩ (F.chart i).symm ⁻¹' X

/-- The sup norm over `X` of a coefficient family, measured on the cores. -/
def supNormOn (X : Set Y) (a : ι → ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ i, ⨆ z ∈ F.coreSlice X i, ‖a i z‖ₑ

variable {F} {X : Set Y}

theorem enorm_le_supNormOn (a : ι → ℂ → ℂ) {i : ι} {z : ℂ} (hz : z ∈ F.coreSlice X i) :
    ‖a i z‖ₑ ≤ F.supNormOn X a :=
  le_iSup_of_le i (le_iSup₂_of_le z hz le_rfl)

theorem supNormOn_le_iff {a : ι → ℂ → ℂ} {C : ℝ≥0∞} :
    F.supNormOn X a ≤ C ↔ ∀ i, ∀ z ∈ F.coreSlice X i, ‖a i z‖ₑ ≤ C := by
  simp only [supNormOn, iSup_le_iff]

theorem supNormOn_le_ofReal {a : ι → ℂ → ℂ} {C : ℝ}
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, ‖a i z‖ ≤ C) : F.supNormOn X a ≤ ENNReal.ofReal C :=
  supNormOn_le_iff.2 fun i z hz => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (h i z hz)

theorem norm_le_toReal_supNormOn (a : ι → ℂ → ℂ) (ha : F.supNormOn X a ≠ ⊤) {i : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X i) : ‖a i z‖ ≤ (F.supNormOn X a).toReal := by
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono ha (enorm_le_supNormOn a hz)

@[simp]
theorem supNormOn_zero : F.supNormOn X 0 = 0 := by
  simp [supNormOn]

theorem supNormOn_add_le (a b : ι → ℂ → ℂ) :
    F.supNormOn X (a + b) ≤ F.supNormOn X a + F.supNormOn X b :=
  supNormOn_le_iff.2 fun _ _ hz =>
    (eNorm_add_le _ _).trans (add_le_add (enorm_le_supNormOn a hz) (enorm_le_supNormOn b hz))

theorem supNormOn_smul (c : ℂ) (a : ι → ℂ → ℂ) :
    F.supNormOn X (c • a) = ‖c‖ₑ * F.supNormOn X a := by
  simp only [supNormOn, Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]

theorem supNormOn_neg (a : ι → ℂ → ℂ) : F.supNormOn X (-a) = F.supNormOn X a := by
  simp [supNormOn]

theorem supNormOn_sub_le (a b : ι → ℂ → ℂ) :
    F.supNormOn X (a - b) ≤ F.supNormOn X a + F.supNormOn X b := by
  rw [sub_eq_add_neg, ← supNormOn_neg (F := F) (X := X) b]
  exact supNormOn_add_le a (-b)

theorem supNormOn_mul_le (a b : ι → ℂ → ℂ) :
    F.supNormOn X (a * b) ≤ F.supNormOn X a * F.supNormOn X b :=
  supNormOn_le_iff.2 fun _ _ hz => by
    rw [Pi.mul_apply, Pi.mul_apply, eNorm_mul]
    exact mul_le_mul' (enorm_le_supNormOn a hz) (enorm_le_supNormOn b hz)

theorem supNormOn_mono_set {X' : Set Y} (hXX' : X ⊆ X') (a : ι → ℂ → ℂ) :
    F.supNormOn X a ≤ F.supNormOn X' a :=
  supNormOn_le_iff.2 fun _ _ hz => enorm_le_supNormOn a ⟨hz.1, hXX' hz.2⟩

/-- Families with the same coefficients over `X` have the same sup norm over `X`. -/
theorem supNormOn_congr {a b : ι → ℂ → ℂ}
    (h : ∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ X → a i z = b i z) :
    F.supNormOn X a = F.supNormOn X b := by
  apply le_antisymm <;> refine supNormOn_le_iff.2 fun i z hz => ?_
  · rw [h i z hz.1 hz.2]; exact enorm_le_supNormOn b hz
  · rw [← h i z hz.1 hz.2]; exact enorm_le_supNormOn a hz

/-- A family with continuous coefficients on the (compact) cores has finite sup norm. -/
theorem supNormOn_lt_top [Fintype ι] {a : ι → ℂ → ℂ} (ha : ∀ i, ContinuousOn (a i) (F.core i)) :
    F.supNormOn X a < ⊤ := by
  have hC : ∀ i, ∃ C, ∀ z ∈ F.core i, ‖a i z‖ ≤ C := fun i =>
    (F.isCompact_core i).exists_bound_of_continuousOn (ha i)
  choose C hC using hC
  refine lt_of_le_of_lt (b := ∑ i, ENNReal.ofReal (C i)) ?_
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)
  refine supNormOn_le_iff.2 fun i z hz => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (C j))
    (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC i z hz.1)

/-- Smooth forms have finite sup norm. -/
theorem supNormOn_lt_top_of_smooth [Fintype ι] {p q : ℕ} {a : ι → ℂ → ℂ}
    (ha : a ∈ F.smoothFormSpace p q) : F.supNormOn X a < ⊤ :=
  supNormOn_lt_top fun i => ((ha.2 i).continuousOn).mono (F.core_subset_target i)

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.isManifold_real_of_complex
#print axioms PLaplaceGenus.HolChartFamily.exists_partition
#print axioms PLaplaceGenus.HolChartFamily.partitionCoeff_mem
#print axioms PLaplaceGenus.HolChartFamily.partitionCoeff_sum
#print axioms PLaplaceGenus.HolChartFamily.supNormOn_add_le
#print axioms PLaplaceGenus.HolChartFamily.supNormOn_smul
#print axioms PLaplaceGenus.HolChartFamily.supNormOn_congr
#print axioms PLaplaceGenus.HolChartFamily.supNormOn_lt_top_of_smooth
