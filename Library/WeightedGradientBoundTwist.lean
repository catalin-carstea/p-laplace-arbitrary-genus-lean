import WeightedGradientBoundPlanar
import CauchyOperatorCompactSmooth

/-!
# Lemma 7 (weighted gradient bound): removing the twist on the surface

Let `S` be the right inverse of `∂̄` of Lemma 3 (`FiniteRankCorrection.S`, extended to continuous
data by the compact operator `Sop`). For `(0,1)`-forms `α n` on `X`, continuous on the core slices,
`C¹` over `interior X` and uniformly bounded by `c`, and a coefficient family `A` (a `(1,0)`-form,
`C¹` over an open `V ⊆ interior X`) with `‖∂̄A - α n A‖ ≤ δ n → 0` over `V`:

* `twist_exists_subseq` : a subsequence of `b n = S (α n)` converges uniformly on the core slices
  to some `b` with `‖b‖ ≤ ‖Sop‖ c` (compactness of `Sop`);
* `twist_differentiableOn` : `B = e^{-b} A` is holomorphic in every chart over `V` (inside the
  interiors of the cores).

In Lemma 7, `α n = α_{ε_n}` is the regularized quotient `∂̄A · conj A / (|A|² + ε_n² G)`
(`regularizedQuotient`, with the bounds of `WeightedGradientBoundPlanar`), extended to `X`.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- `‖e^{-y}‖ ≤ e^β` for `‖y‖ ≤ β`. -/
theorem norm_cexp_neg_le {y : ℂ} {β : ℝ} (hy : ‖y‖ ≤ β) : ‖cexp (-y)‖ ≤ Real.exp β := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 (le_trans ?_ hy)
  rw [Complex.neg_re]
  exact (neg_le_abs _).trans (Complex.abs_re_le_norm y)

/-- Local Lipschitz bound for `e^{-·}`. -/
theorem norm_cexp_neg_sub_cexp_neg_le {x y : ℂ} {β : ℝ} (hy : ‖y‖ ≤ β) (hxy : ‖x - y‖ ≤ 1) :
    ‖cexp (-x) - cexp (-y)‖ ≤ 2 * Real.exp β * ‖x - y‖ := by
  have he : cexp (-x) - cexp (-y) = cexp (-y) * (cexp (y - x) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; ring_nf
  have h1 : ‖y - x‖ ≤ 1 := by rwa [norm_sub_rev]
  rw [he, norm_mul]
  calc ‖cexp (-y)‖ * ‖cexp (y - x) - 1‖ ≤ Real.exp β * (2 * ‖y - x‖) :=
        mul_le_mul (norm_cexp_neg_le hy) (Complex.norm_exp_sub_one_le h1) (norm_nonneg _)
          (Real.exp_pos _).le
    _ = 2 * Real.exp β * ‖x - y‖ := by rw [norm_sub_rev]; ring

namespace HolChartFamily

namespace ParametrixData

namespace FiniteRankCorrection

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {F : HolChartFamily Y ι} {X : Set Y}
  {D : F.ParametrixData X} (R : D.FiniteRankCorrection)

/-- `‖S f‖ ≤ ‖Sop‖ c` on the core slices when `‖f‖ ≤ c` there. -/
theorem twist_norm_S_le (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hfc : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {c : ℝ} (hc : 0 ≤ c)
    (hfb : ∀ i, ∀ z ∈ F.coreSlice X i, ‖f i z‖ ≤ c) {i : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X i) : ‖R.S hX f i z‖ ≤ ‖R.Sop hX‖ * c := by
  have hval : R.Sop hX (sliceRestr hX f hfc) i ⟨z, hz⟩ = R.S hX f i z := by
    rw [R.Sop_sliceRestr hX hfc]; rfl
  rw [← hval]
  calc ‖R.Sop hX (sliceRestr hX f hfc) i ⟨z, hz⟩‖ ≤ ‖R.Sop hX (sliceRestr hX f hfc) i‖ :=
        BoundedContinuousFunction.norm_coe_le_norm _ _
    _ ≤ ‖R.Sop hX (sliceRestr hX f hfc)‖ := norm_le_pi_norm _ i
    _ ≤ ‖R.Sop hX‖ * c := (R.Sop hX).le_opNorm_of_le (norm_sliceRestr_le hX hfc hc hfb)

/-- **Compactness step of the `b_ε` argument.** For uniformly bounded continuous data `α n`,
a subsequence of `S (α n)` converges uniformly on the core slices, to a limit of norm at most
`‖Sop‖ c`. -/
theorem twist_exists_subseq (hX : IsCompact X) {α : ℕ → ι → ℂ → ℂ}
    (hαc : ∀ n i, ContinuousOn (α n i) (F.coreSlice X i)) {c : ℝ} (hc : 0 ≤ c)
    (hαb : ∀ n i, ∀ z ∈ F.coreSlice X i, ‖α n i z‖ ≤ c) :
    ∃ (b : F.SliceSpace X) (φ : ℕ → ℕ), StrictMono φ ∧ ‖b‖ ≤ ‖R.Sop hX‖ * c ∧
      ∀ i, TendstoUniformlyOn (fun n => R.S hX (α (φ n)) i) (sliceExt b i) atTop
        (F.coreSlice X i) := by
  set u : ℕ → F.SliceSpace X := fun n => sliceRestr hX (α n) (hαc n) with hudef
  have hu : ∀ n, ‖u n‖ ≤ c := fun n => norm_sliceRestr_le hX (hαc n) hc (hαb n)
  have hK := (R.isCompactOperator_Sop hX).isCompact_closure_image_closedBall c
  have hmem : ∀ n, R.Sop hX (u n) ∈ closure (R.Sop hX '' Metric.closedBall 0 c) := fun n =>
    subset_closure ⟨u n, by simpa using hu n, rfl⟩
  obtain ⟨b, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨b, φ, hφ, ?_, ?_⟩
  · have hn : ∀ n, ‖((fun n => R.Sop hX (u n)) ∘ φ) n‖ ≤ ‖R.Sop hX‖ * c := fun n =>
      (R.Sop hX).le_opNorm_of_le (hu _)
    exact le_of_tendsto' ((continuous_norm.tendsto b).comp hlim) hn
  · intro i
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
    refine eventually_atTop.2 ⟨N, fun n hn z hz => ?_⟩
    have h1 : dist (R.Sop hX (u (φ n))) b < ε := hN n hn
    have hval : R.Sop hX (u (φ n)) i ⟨z, hz⟩ = R.S hX (α (φ n)) i z := by
      rw [hudef, R.Sop_sliceRestr hX (hαc _)]; rfl
    rw [sliceExt_of_mem b hz, ← hval, dist_comm]
    calc dist (R.Sop hX (u (φ n)) i ⟨z, hz⟩) (b i ⟨z, hz⟩) ≤
          dist (R.Sop hX (u (φ n)) i) (b i) := BoundedContinuousFunction.dist_coe_le_dist _
      _ ≤ dist (R.Sop hX (u (φ n))) b := dist_le_pi_dist _ _ i
      _ < ε := h1

/-- **Removing the twist along a convergent subsequence.** If `S (α (φ n)) → b` uniformly on
the core slices with `‖b‖ ≤ ‖Sop‖ c` (as produced by `twist_exists_subseq`), then `e^{-b} A` is
holomorphic in every chart over `V`, inside the interior of the core. -/
theorem twist_differentiableOn_of_tendsto (hX : IsCompact X) {α : ℕ → ι → ℂ → ℂ}
    (hαm : ∀ n, α n ∈ F.formSpace 0 1)
    (hαc : ∀ n i, ContinuousOn (α n i) (F.coreSlice X i))
    (hαs : ∀ n i, ContDiffOn ℝ 1 (α n i) (F.interiorSlice X i))
    {c : ℝ} (hc : 0 ≤ c) (hαb : ∀ n i, ∀ z ∈ F.coreSlice X i, ‖α n i z‖ ≤ c)
    {V : Set Y} (hV : IsOpen V) (hVX : V ⊆ interior X) {A : ι → ℂ → ℂ}
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) (F.openSlice V i)) {CA : ℝ}
    (hAb : ∀ i, ∀ z ∈ F.openSlice V i, ‖A i z‖ ≤ CA)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hαA : ∀ n i, ∀ z ∈ F.openSlice V i, ‖dzbar (A i) z - α n i z * A i z‖ ≤ δ n)
    {b : F.SliceSpace X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hb : ‖b‖ ≤ ‖R.Sop hX‖ * c)
    (hconv : ∀ i, TendstoUniformlyOn (fun n => R.S hX (α (φ n)) i) (sliceExt b i) atTop
      (F.coreSlice X i)) (i : ι) :
    DifferentiableOn ℂ (fun z => cexp (-sliceExt b i z) * A i z)
      (interior (F.core i) ∩ F.openSlice V i) := by
  set β := ‖R.Sop hX‖ * c
  set W := interior (F.core i) ∩ F.openSlice V i
  have hWo : IsOpen W := isOpen_interior.inter (isOpen_openSlice hV i)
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
    ((hA i).differentiableOn one_ne_zero z (hWO hz)).differentiableAt
      ((isOpen_openSlice hV i).mem_nhds (hWO hz))
  have hSd : ∀ n, ∀ z ∈ W, DifferentiableAt ℝ (Sn n) z := fun n z hz =>
    ((hSs n).differentiableOn one_ne_zero z hz).differentiableAt (hWo.mem_nhds hz)
  have hbb : ∀ z, ‖sliceExt b i z‖ ≤ β := fun z => (norm_sliceExt_le b i z).trans hb
  refine differentiableOn_of_tendstoUniformlyOn_dzbar (g := fun n z => cexp (-Sn n z) * A i z)
    hWo (fun n => ((hSs n).neg.cexp).mul ((hA i).mono hWO)) ?_ ?_
  · -- uniform convergence of `e^{-S α} A`
    rw [Metric.tendstoUniformlyOn_iff]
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
    have hA' : ‖A i z‖ ≤ |CA| + 1 := (hAb i z (hWO hz)).trans (by linarith [le_abs_self CA])
    have hexp := norm_cexp_neg_sub_cexp_neg_le (hbb z) hd1
    calc ‖cexp (-sliceExt b i z) * A i z - cexp (-Sn n z) * A i z‖
        = ‖cexp (-Sn n z) - cexp (-sliceExt b i z)‖ * ‖A i z‖ := by
          rw [← sub_mul, norm_mul, norm_sub_rev]
      _ ≤ (2 * Real.exp β * ‖Sn n z - sliceExt b i z‖) * (|CA| + 1) :=
          mul_le_mul hexp hA' (norm_nonneg _) (by positivity)
      _ = K * ‖sliceExt b i z - Sn n z‖ := by rw [norm_sub_rev]; ring
      _ < K * (ε / K) := by gcongr
      _ = ε := by field_simp
  · -- `∂̄ (e^{-S α} A) = e^{-S α} (∂̄A - α A) → 0`
    rw [Metric.tendstoUniformlyOn_iff]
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
          mul_le_mul (norm_cexp_neg_le (hSb n z hz)) (hαA _ i z (hWO hz)) (norm_nonneg _)
            (Real.exp_pos _).le
      _ < Real.exp β * (ε / Real.exp β) := by gcongr
      _ = ε := by field_simp

/-- **Removing the twist (Lemma 7, `b_ε` argument).** Let `α n` be `(0,1)`-forms on `X`,
continuous on the core slices, `C¹` over `interior X`, bounded by `c`, and let `A` be `C¹` and
bounded by `CA` over an open `V ⊆ interior X` with `‖∂̄A - α n A‖ ≤ δ n → 0` there. Then there is a
continuous family `b` on the core slices with `‖b‖ ≤ ‖Sop‖ c` such that `e^{-b} A` is holomorphic
in every chart over `V`, inside the interior of the core. (`b` is a uniform limit of a
subsequence of `S (α n)`, `twist_exists_subseq`.) -/
theorem twist_differentiableOn (hX : IsCompact X) {α : ℕ → ι → ℂ → ℂ}
    (hαm : ∀ n, α n ∈ F.formSpace 0 1)
    (hαc : ∀ n i, ContinuousOn (α n i) (F.coreSlice X i))
    (hαs : ∀ n i, ContDiffOn ℝ 1 (α n i) (F.interiorSlice X i))
    {c : ℝ} (hc : 0 ≤ c) (hαb : ∀ n i, ∀ z ∈ F.coreSlice X i, ‖α n i z‖ ≤ c)
    {V : Set Y} (hV : IsOpen V) (hVX : V ⊆ interior X) {A : ι → ℂ → ℂ}
    (hA : ∀ i, ContDiffOn ℝ 1 (A i) (F.openSlice V i)) {CA : ℝ}
    (hAb : ∀ i, ∀ z ∈ F.openSlice V i, ‖A i z‖ ≤ CA)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hαA : ∀ n i, ∀ z ∈ F.openSlice V i, ‖dzbar (A i) z - α n i z * A i z‖ ≤ δ n) :
    ∃ b : F.SliceSpace X, ‖b‖ ≤ ‖R.Sop hX‖ * c ∧
      ∀ i, DifferentiableOn ℂ (fun z => cexp (-sliceExt b i z) * A i z)
        (interior (F.core i) ∩ F.openSlice V i) := by
  obtain ⟨b, φ, hφ, hb, hconv⟩ := R.twist_exists_subseq hX hαc hc hαb
  exact ⟨b, hb, R.twist_differentiableOn_of_tendsto hX hαm hαc hαs hc hαb hV hVX hA hAb hδ hαA
    hφ hb hconv⟩

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.twist_exists_subseq
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.twist_differentiableOn_of_tendsto
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.twist_differentiableOn
