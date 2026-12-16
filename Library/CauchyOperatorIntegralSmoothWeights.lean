import CauchyOperatorIntegralLeftDel
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A finite-rank correction with smooth weights, and the left estimate for `T`

The construction of `exists_finiteRankCorrectionDel`, redone with a **smooth** partition of unity
on the support of `ρ̃_i` subordinate to small balls inside the interior of the core: the kernel
`kernelConj i j z ζ` carries the factor `ρ̃_i(ζ)`, so the weights only need to sum to one on the
support of `ρ̃_i`.

* `ParametrixData.exists_finiteRankCorrectionDel_smoothWeights` : under `DelDenseOn F X` there is
  a finite-rank correction `R` with `R.SmoothWeights`.
* `ParametrixData.exists_left_estimate` : **the left estimate** of Lemma 3: under `DelDenseOn F X`
  there are a finite-rank correction `R` (so `T = R.S` is a right inverse of `∂` over
  `interior X`) and `C < ∞` with `‖T ∂ b‖_{3/2} ≤ C (‖b‖_{3/2} + ‖b‖_1)` for every family `b`
  smooth on the chart targets and vanishing near chart points over the complement of `X`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (D : F.ParametrixData X)

omit [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] in
theorem kernelConj_eq_zero_of_loc {i j : ι} (z : ℂ) {ζ : ℂ} (h : D.loc i ζ = 0) :
    D.kernelConj i j z ζ = 0 := by
  simp [kernelConj, sepKernelConj, h, push]

/-- **Existence of a finite-rank correction with smooth weights** supported in the interiors of
the cores, from the density hypothesis. -/
theorem exists_finiteRankCorrectionDel_smoothWeights (hX : IsCompact X) (hdense : F.DelDenseOn X) :
    ∃ R : D.FiniteRankCorrectionDel, R.SmoothWeights := by
  set A : ℝ≥0∞ := ∑ i, volume (F.coreSlice X i) with hAdef
  have hA : A ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (F.isCompact_coreSlice hX i).measure_ne_top
  set δ : ℝ := 1 / (4 * (A.toReal + 1)) with hδdef
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by positivity
  have hsmall : ENNReal.ofReal (2 * δ) * A ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity)]
    have h : 2 * δ * A.toReal ≤ 1 / 2 := by
      have h4 : δ * (4 * (A.toReal + 1)) = 1 := by rw [hδdef]; field_simp
      nlinarith
    calc ENNReal.ofReal (2 * δ * A.toReal) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  obtain ⟨r, hr, hk⟩ := D.exists_radius_kernelConj hδ
  have hKc : ∀ i, IsCompact (tsupport (D.loc i)) := fun i =>
    hasCompactSupport_localPartition D.subordinate i
  have hcov : ∀ i, ∃ T : Finset ℂ, (↑T : Set ℂ) ⊆ tsupport (D.loc i) ∧
      tsupport (D.loc i) ⊆ ⋃ t ∈ T, Metric.ball t r := by
    intro i
    obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (hKc i) hr
    exact ⟨htf.toFinset, by simpa using hts, by simpa using hcov⟩
  choose T hTs hTcov using hcov
  have hpart : ∀ i, ∃ ρ : SmoothPartitionOfUnity (T i) 𝓘(ℝ, ℂ) ℂ (tsupport (D.loc i)),
      ρ.IsSubordinate fun t => Metric.ball (t : ℂ) r ∩ interior (F.core i) := by
    intro i
    refine SmoothPartitionOfUnity.exists_isSubordinate _ (isClosed_tsupport _) _
      (fun _ => Metric.isOpen_ball.inter isOpen_interior) ?_
    intro ζ hζ
    obtain ⟨t, ht, hζt⟩ := mem_iUnion₂.1 (hTcov i hζ)
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hζt, D.tsupport_loc_subset_interior i hζ⟩
  choose φ hφ using hpart
  have hφs : ∀ i (t : T i), ContDiff ℝ ∞ (φ i t) := fun i t =>
    contMDiff_iff_contDiff.1 (φ i t).contMDiff
  have hcol : ∀ i (t : T i), ∃ v : F.smoothFormSpace 0 1,
      F.supNormOn X (((F.del v : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) -
        fun j z => D.kernelConj i j z t) < ENNReal.ofReal δ := by
    intro i t
    refine hdense _ ?_ ?_ _ (ENNReal.ofReal_pos.2 hδ)
    · have h : (fun j z => D.kernelConj i j z t) =
          (Real.pi : ℂ)⁻¹ • F.push 1 1 i (fun w => D.sepKernelConj i (w, t)) := by
        funext j z; simp [kernelConj]
      rw [h]
      exact (F.formSpace 1 1).smul_mem _ (F.push_mem 1 1 i _)
    · intro j
      exact (D.continuousOn_kernelConj i j).comp (f := fun z : ℂ => (z, (t : ℂ)))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun z hz => ⟨F.coreSlice_subset_target X j hz, mem_univ _⟩)
  choose v hv using hcol
  let R : D.FiniteRankCorrectionDel := {
    T := T
    φ := fun i t => φ i t
    continuous_φ := fun i t => (hφs i t).continuous
    v := v
    M := 2 * δ
    bound := ?_
    small := hsmall }
  · refine ⟨R, fun i t => ⟨hφs i t, fun ζ hζ => (hφ i t hζ).2⟩⟩
  intro i j z hz ζ hζ
  set d : T i → ℂ := fun t => ((F.del (v i t) : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) j z
    with hd
  set k : ℂ := D.kernelConj i j z ζ
  have hsumle : ∑ t, φ i t ζ ≤ 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact (φ i).sum_le_one ζ
  have hzero : (1 - ∑ t, (φ i t ζ : ℂ)) * k = 0 := by
    by_cases hK : ζ ∈ tsupport (D.loc i)
    · have h1 : ∑ t, φ i t ζ = 1 := by
        rw [← finsum_eq_sum_of_fintype, (φ i).sum_eq_one hK]
      rw [← ofReal_sum, h1, ofReal_one, sub_self, zero_mul]
    · rw [show k = 0 from D.kernelConj_eq_zero_of_loc z (image_eq_zero_of_notMem_tsupport hK),
        mul_zero]
  have hrw : k - ∑ t, (φ i t ζ : ℂ) * d t =
      ∑ t, (φ i t ζ : ℂ) * (k - d t) + (1 - ∑ t, (φ i t ζ : ℂ)) * k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  show ‖k - ∑ t, (φ i t ζ : ℂ) * d t‖ ≤ 2 * δ
  rw [hrw, hzero, add_zero]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t, ‖(φ i t ζ : ℂ) * (k - d t)‖ ≤ ∑ t, φ i t ζ * (2 * δ) :=
        Finset.sum_le_sum fun t _ => ?_
    _ = (∑ t, φ i t ζ) * (2 * δ) := by rw [Finset.sum_mul]
    _ ≤ 1 * (2 * δ) := by gcongr
    _ = 2 * δ := one_mul _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((φ i).nonneg t ζ)]
  by_cases h0 : φ i t ζ = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left (le_of_lt ?_) ((φ i).nonneg t ζ)
    have hball : ζ ∈ Metric.ball (t : ℂ) r := (hφ i t (subset_tsupport _ h0)).1
    have ht : (t : ℂ) ∈ F.core i :=
      interior_subset (D.tsupport_loc_subset_interior i (hTs i t.2))
    have h1 := hk i j z hz.1 ζ hζ.1 t ht (Metric.mem_ball.1 hball)
    have h2 : ‖d t - D.kernelConj i j z t‖ < δ := by
      have h := (enorm_le_supNormOn _ hz).trans_lt (hv i t)
      simp only [Pi.sub_apply] at h
      rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hδ] at h
    calc ‖k - d t‖
        ≤ ‖k - D.kernelConj i j z t‖ + ‖D.kernelConj i j z t - d t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ + δ := add_lt_add h1 (by rwa [norm_sub_rev])
      _ = 2 * δ := by ring

/-- **The left estimate (Lemma 3, part 3)**: under the density hypothesis there are a
finite-rank correction `R` (whose `T = R.S` is a right inverse of `∂` over `interior X`) and a
constant `C < ∞` with `‖T ∂ b‖_{3/2} ≤ C (‖b‖_{3/2} + ‖b‖_1)` for all families `b` smooth on the
chart targets and vanishing near chart points over the complement of `X`. -/
theorem exists_left_estimate (hX : IsCompact X) (hdense : F.DelDenseOn X) :
    ∃ R : D.FiniteRankCorrectionDel, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ b : ι → ℂ → ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target) →
        (∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) →
          F.lpNormOn X (3 / 2) (R.S hX fun i => dz (b i)) ≤
            C * (F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b) := by
  obtain ⟨R, hR⟩ := D.exists_finiteRankCorrectionDel_smoothWeights hX hdense
  obtain ⟨C, hC, h⟩ := R.exists_lpNormOn_S_dz_le hX hR
  exact ⟨R, C, hC, h⟩

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_finiteRankCorrectionDel_smoothWeights
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_left_estimate
