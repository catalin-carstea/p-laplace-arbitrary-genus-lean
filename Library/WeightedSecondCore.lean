import WeightedGradientBoundSurface

/-!
# Lemma 7 with hypotheses only over the chart cores

`weighted_gradient_bound` asks for the chart data (`A`, the bound `‖∂̄A - α A‖ ≤ η`, the readings
`m`, `h`, `ρ'` and their Laplacian bounds) on the whole slice `F.openSlice (interior M) i`, which
need not be relatively compact in the chart. Its proof only uses them on
`interior (F.core i) ∩ F.openSlice (interior M) i`. This file restates the twist removal and
Lemma 7 with the hypotheses restricted to these core pieces, so that the constants `CA`, `K`,
`δ` can be obtained by compactness of the cores.

* `coreOpenSlice` : `interior (F.core i) ∩ F.openSlice V i`.
* `twist_differentiableOn_core` : the twist removal with core-local hypotheses.
* `weighted_gradient_bound_core` : **Lemma 7 (chart form), core-local hypotheses.**
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}

/-- The part of the interior of the core of chart `i` lying over `V`. -/
def coreOpenSlice (F : HolChartFamily Y ι) (V : Set Y) (i : ι) : Set ℂ :=
  interior (F.core i) ∩ F.openSlice V i

theorem isOpen_coreOpenSlice {F : HolChartFamily Y ι} {V : Set Y} (hV : IsOpen V) (i : ι) :
    IsOpen (F.coreOpenSlice V i) :=
  isOpen_interior.inter (isOpen_openSlice hV i)

theorem coreOpenSlice_subset_coreSlice {F : HolChartFamily Y ι} {V X : Set Y} (hVX : V ⊆ X)
    (i : ι) : F.coreOpenSlice V i ⊆ F.coreSlice X i :=
  fun _ hz => ⟨interior_subset hz.1, hVX hz.2.2⟩

namespace ParametrixData

namespace FiniteRankCorrection

variable [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {F : HolChartFamily Y ι} {X : Set Y}
  {D : F.ParametrixData X} (R : D.FiniteRankCorrection)

/-- **Twist removal with core-local hypotheses.** As `twist_differentiableOn_of_tendsto`, with
`A`, its bound and `‖∂̄A - α n A‖ ≤ δ n` only required over `interior (F.core i) ∩ openSlice V i`. -/
theorem twist_differentiableOn_core (hX : IsCompact X) {α : ℕ → ι → ℂ → ℂ}
    (hαm : ∀ n, α n ∈ F.formSpace 0 1)
    (hαc : ∀ n i, ContinuousOn (α n i) (F.coreSlice X i))
    (hαs : ∀ n i, ContDiffOn ℝ 1 (α n i) (F.interiorSlice X i))
    {c : ℝ} (hc : 0 ≤ c) (hαb : ∀ n i, ∀ z ∈ F.coreSlice X i, ‖α n i z‖ ≤ c)
    {V : Set Y} (hV : IsOpen V) (hVX : V ⊆ interior X) {A : ι → ℂ → ℂ}
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) (F.coreOpenSlice V i)) {CA : ℝ}
    (hAb : ∀ i, ∀ z ∈ F.coreOpenSlice V i, ‖A i z‖ ≤ CA)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hαA : ∀ n i, ∀ z ∈ F.coreOpenSlice V i, ‖dzbar (A i) z - α n i z * A i z‖ ≤ δ n)
    {b : F.SliceSpace X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hb : ‖b‖ ≤ ‖R.Sop hX‖ * c)
    (hconv : ∀ i, TendstoUniformlyOn (fun n => R.S hX (α (φ n)) i) (sliceExt b i) atTop
      (F.coreSlice X i)) (i : ι) :
    DifferentiableOn ℂ (fun z => cexp (-sliceExt b i z) * A i z) (F.coreOpenSlice V i) := by
  set β := ‖R.Sop hX‖ * c
  set W := F.coreOpenSlice V i
  have hWo : IsOpen W := isOpen_coreOpenSlice hV i
  have hWO : W ⊆ F.openSlice V i := inter_subset_right
  have hWC : W ⊆ F.coreSlice X i := fun z hz =>
    ⟨interior_subset hz.1, show (F.chart i).symm z ∈ X from interior_subset (hVX hz.2.2)⟩
  have hWI : W ⊆ F.interiorSlice X i := hWO.trans (openSlice_subset_interiorSlice hVX i)
  set Sn : ℕ → ℂ → ℂ := fun n => R.S hX (α (φ n)) i with hSn
  have hSb : ∀ n, ∀ z ∈ W, ‖Sn n z‖ ≤ β := fun n z hz =>
    R.twist_norm_S_le hX (hαc _) hc (hαb _) (hWC hz)
  have hSs : ∀ n, ContDiffOn ℝ 1 (Sn n) W := fun n =>
    (R.contDiffOn_S_interiorSlice hX (hαc _) (hαs _) i).mono hWI
  have hAd : ∀ z ∈ W, DifferentiableAt ℝ (A i) z := fun z hz =>
    ((hA i).differentiableOn one_ne_zero z hz).differentiableAt (hWo.mem_nhds hz)
  have hSd : ∀ n, ∀ z ∈ W, DifferentiableAt ℝ (Sn n) z := fun n z hz =>
    ((hSs n).differentiableOn one_ne_zero z hz).differentiableAt (hWo.mem_nhds hz)
  have hbb : ∀ z, ‖sliceExt b i z‖ ≤ β := fun z => (norm_sliceExt_le b i z).trans hb
  refine differentiableOn_of_tendstoUniformlyOn_dzbar (g := fun n z => cexp (-Sn n z) * A i z)
    hWo (fun n => ((hSs n).neg.cexp).mul (hA i)) ?_ ?_
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set K : ℝ := 2 * Real.exp β * (|CA| + 1)
    have hK : 0 < K := by positivity
    have hconvW := (hconv i).mono hWC
    rw [Metric.tendstoUniformlyOn_iff] at hconvW
    filter_upwards [hconvW (min 1 (ε / K)) (by positivity)] with n hn z hz
    have hd := hn z hz
    rw [dist_eq_norm] at hd ⊢
    have hd1 : ‖Sn n z - sliceExt b i z‖ ≤ 1 := by
      rw [norm_sub_rev]; exact hd.le.trans (min_le_left _ _)
    have hd2 : ‖sliceExt b i z - Sn n z‖ < ε / K := hd.trans_le (min_le_right _ _)
    have hA' : ‖A i z‖ ≤ |CA| + 1 := (hAb i z hz).trans (by linarith [le_abs_self CA])
    have hexp := norm_cexp_neg_sub_cexp_neg_le (hbb z) hd1
    calc ‖cexp (-sliceExt b i z) * A i z - cexp (-Sn n z) * A i z‖
        = ‖cexp (-Sn n z) - cexp (-sliceExt b i z)‖ * ‖A i z‖ := by
          rw [← sub_mul, norm_mul, norm_sub_rev]
      _ ≤ (2 * Real.exp β * ‖Sn n z - sliceExt b i z‖) * (|CA| + 1) :=
          mul_le_mul hexp hA' (norm_nonneg _) (by positivity)
      _ = K * ‖sliceExt b i z - Sn n z‖ := by rw [norm_sub_rev]; ring
      _ < K * (ε / K) := by gcongr
      _ = ε := by field_simp
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hδφ : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
    filter_upwards [(tendsto_order.1 hδφ).2 (ε / Real.exp β) (by positivity)] with n hn z hz
    have hzI := hWI hz
    rw [dist_comm, dist_zero_right]
    have hdz : dzbar (fun z => cexp (-Sn n z) * A i z) z =
        cexp (-Sn n z) * (dzbar (A i) z - α (φ n) i z * A i z) := by
      rw [dzbar_cexp_neg_mul (hAd z hz) (hSd n z hz), hSn,
        R.dzbar_S_apply hX (hαm _) (hαc _) (hαs _) hzI.1 hzI.2]
    rw [hdz, norm_mul]
    calc ‖cexp (-Sn n z)‖ * ‖dzbar (A i) z - α (φ n) i z * A i z‖
        ≤ Real.exp β * δ (φ n) :=
          mul_le_mul (norm_cexp_neg_le (hSb n z hz)) (hαA _ i z hz) (norm_nonneg _)
            (Real.exp_pos _).le
      _ < Real.exp β * (ε / Real.exp β) := by gcongr
      _ = ε := by field_simp

/-- **Lemma 7 (weighted gradient bound), chart form with core-local hypotheses.**

As `weighted_gradient_bound`, but every hypothesis on the chart data (`A`, `CA`, `η`, `m`, `h`,
`ρ'`, `K`, `δ`, the readings of `Φ` and `ρ`) is only required on
`F.coreOpenSlice (interior M) i = interior (F.core i) ∩ F.openSlice (interior M) i`. -/
theorem weighted_gradient_bound_core (hX : IsCompact X) (hF : F.covers X)
    {M : Set Y} (hM : IsCompact M) (hMne : M.Nonempty) (hfr : (frontier M).Nonempty)
    (hMX : M ⊆ X)
    {α : ℕ → ι → ℂ → ℂ} (hαm : ∀ n, α n ∈ F.formSpace 0 1)
    (hαc : ∀ n i, ContinuousOn (α n i) (F.coreSlice X i))
    (hαs : ∀ n i, ContDiffOn ℝ 1 (α n i) (F.interiorSlice X i))
    {c : ℝ} (hc : 0 ≤ c) (hαb : ∀ n i, ∀ z ∈ F.coreSlice X i, ‖α n i z‖ ≤ c)
    {A : ι → ℂ → ℂ} (hA : ∀ i, ContDiffOn ℝ 1 (A i) (F.coreOpenSlice (interior M) i)) {CA : ℝ}
    (hAb : ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i, ‖A i z‖ ≤ CA)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hαA : ∀ n i, ∀ z ∈ F.coreOpenSlice (interior M) i,
      ‖dzbar (A i) z - α n i z * A i z‖ ≤ η n)
    {Φ : Y → ℝ} (hΦc : ContinuousOn Φ M) (hΦ0 : ∀ p, 0 ≤ Φ p)
    {ρ : Y → ℝ} (hρc : ContinuousOn ρ M) {P : ℝ} (hρ0 : ∀ p ∈ M, 0 ≤ ρ p)
    (hρP : ∀ p ∈ M, ρ p ≤ P)
    {m h ρ' : ι → ℂ → ℝ} {K δ L τ : ℝ}
    (hm : ∀ i, ContDiffOn ℝ 2 (m i) (F.coreOpenSlice (interior M) i))
    (hh : ∀ i, ContDiffOn ℝ 2 (h i) (F.coreOpenSlice (interior M) i))
    (hρ' : ∀ i, ContDiffOn ℝ 2 (ρ' i) (F.coreOpenSlice (interior M) i))
    (hΔh : ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i, Δ (h i) z = 0)
    (hΔm : ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i, -K ≤ Δ (m i) z)
    (hΔρ : ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i, δ ≤ Δ (ρ' i) z)
    (hL0 : 0 ≤ L) (hL : K < L * δ)
    (hΦA : ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i,
      Φ ((F.chart i).symm z) = ‖A i z‖ * Real.exp (m i z - τ * h i z))
    (hρρ' : ∀ i, ∀ z ∈ F.coreOpenSlice (interior M) i, ρ ((F.chart i).symm z) = ρ' i z)
    {S : ℝ} (hS : ∀ q ∈ frontier M, Φ q ≤ S) :
    ∀ p ∈ M, Φ p ≤ Real.exp (2 * (‖R.Sop hX‖ * c) + L * P) * S := by
  have hVX : interior M ⊆ interior X := interior_mono hMX
  obtain ⟨b, φ, hφ, hb, hconv⟩ := R.twist_exists_subseq hX hαc hc hαb
  have hcompat : ∀ p i j, p ∈ (F.chart i).source → p ∈ (F.chart j).source →
      F.chart i p ∈ F.coreSlice X i → F.chart j p ∈ F.coreSlice X j →
      sliceExt b i (F.chart i p) = sliceExt b j (F.chart j p) :=
    fun p i j h1 h2 h3 h4 => R.twist_limit_compat hX hconv h1 h2 h3 h4
  have hhol : ∀ i, DifferentiableOn ℂ (fun z => cexp (-sliceExt b i z) * A i z)
      (F.coreOpenSlice (interior M) i) :=
    R.twist_differentiableOn_core hX hαm hαc hαs hc hαb isOpen_interior hVX hA hAb hη hαA
      hφ hb hconv
  have hbYc : ContinuousOn (weightedTwistGlobal F X b) M :=
    continuousOn_weightedTwistGlobal hcompat hF hMX
  have hβ : ∀ p ∈ M, |(weightedTwistGlobal F X b p).re| ≤ ‖R.Sop hX‖ * c := fun p _ =>
    (Complex.abs_re_le_norm _).trans ((norm_weightedTwistGlobal_le b p).trans hb)
  refine weighted_gradient_bound_of_local hM hMne hfr hΦc hΦ0 hbYc hρc hβ hρ0 hρP hL0 hL
    (τ := τ) ?_ hS
  intro p hp
  obtain ⟨i, hpi⟩ := mem_iUnion.1 (hF (hMX (interior_subset hp)))
  obtain ⟨z0, hz0, hz0p⟩ := hpi
  have hz0t : z0 ∈ (F.chart i).target := F.core_subset_target i (interior_subset hz0)
  have hps : p ∈ (F.chart i).source := F.coreSet_subset_source i ⟨z0, hz0, hz0p⟩
  have hep : F.chart i p = z0 := by rw [← hz0p, (F.chart i).right_inv hz0t]
  set U := F.coreOpenSlice (interior M) i
  have hU : IsOpen U := isOpen_coreOpenSlice isOpen_interior i
  have hUO : U ⊆ F.openSlice (interior M) i := inter_subset_right
  refine ⟨F.chart i, hps, U, hU, ⟨hep ▸ hz0, (F.chart i).map_source hps, ?_⟩,
    fun z hz => (hUO hz).1, fun z => cexp (-sliceExt b i z) * A i z, hhol i,
    m i, h i, ρ' i, hm i, hh i, hρ' i, hΔh i, hΔm i, hΔρ i, fun z hz => ?_⟩
  · show (F.chart i).symm (F.chart i p) ∈ interior M
    rw [(F.chart i).left_inv hps]; exact hp
  · have hzO := hUO hz
    have hzs : (F.chart i).symm z ∈ (F.chart i).source := (F.chart i).map_target hzO.1
    have hzc : F.chart i ((F.chart i).symm z) = z := (F.chart i).right_inv hzO.1
    have hzslice : F.chart i ((F.chart i).symm z) ∈ F.coreSlice X i := by
      rw [hzc]
      exact ⟨interior_subset hz.1, show (F.chart i).symm z ∈ X from
        interior_subset (hVX hzO.2)⟩
    have hbz : weightedTwistGlobal F X b ((F.chart i).symm z) = sliceExt b i z := by
      rw [weightedTwistGlobal_eq hcompat hzs hzslice, hzc]
    rw [hbz, hΦA i z hz, hρρ' i z hz, norm_mul, Complex.norm_exp, Complex.neg_re]
    rw [show m i z - τ * h i z + L * ρ' i z = (m i z - τ * h i z) + L * ρ' i z by ring,
      Real.exp_add, Real.exp_add]
    ring

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.twist_differentiableOn_core
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.weighted_gradient_bound_core
