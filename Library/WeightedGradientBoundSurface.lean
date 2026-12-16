import WeightedGradientBoundTwist
import WeightedGradientBoundMax

/-!
# Lemma 7 (weighted gradient bound) on the surface

Assembly of the twist removal (`WeightedGradientBoundTwist`) and the maximum principle
(`WeightedGradientBoundMax`).

* `twist_limit_compat`, `weightedTwistGlobal`, `weightedTwistGlobal_eq`,
  `continuousOn_weightedTwistGlobal` : the limit `b` of the twist removal is a well-defined
  continuous function on `X` (it is a limit of the `(0,0)`-forms `S (α n)`).
* `weighted_gradient_bound` : **Lemma 7 (weightineq)**, for data given in the charts of a finite
  holomorphic chart family covering `X`:
  `sup_M Φ ≤ exp (2 ‖Sop‖ c + L P) · sup_{∂M} Φ`, where in each chart over `interior M`,
  `Φ = ‖A‖ e^{m - τ h}` (`Φ = e^{-τh} |s dv|_g`, `A = s v_z`, `m = log |dz|_g`), with `A`
  satisfying `‖∂̄A - α n A‖ ≤ η n → 0` for `(0,1)`-forms `α n` on `X` bounded by `c`. The constant
  does not depend on `h`, `τ` or `A`.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

namespace ParametrixData

namespace FiniteRankCorrection

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {F : HolChartFamily Y ι} {X : Set Y}
  {D : F.ParametrixData X} (R : D.FiniteRankCorrection)

/-- The limit of a subsequence of `S (α n)` is compatible across charts. -/
theorem twist_limit_compat (hX : IsCompact X) {α : ℕ → ι → ℂ → ℂ} {φ : ℕ → ℕ}
    {b : F.SliceSpace X}
    (hconv : ∀ i, TendstoUniformlyOn (fun n => R.S hX (α (φ n)) i) (sliceExt b i) atTop
      (F.coreSlice X i))
    {p : Y} {i j : ι} (hpi : p ∈ (F.chart i).source) (hpj : p ∈ (F.chart j).source)
    (hi : F.chart i p ∈ F.coreSlice X i) (hj : F.chart j p ∈ F.coreSlice X j) :
    sliceExt b i (F.chart i p) = sliceExt b j (F.chart j p) := by
  have hti := (hconv i).tendsto_at hi
  have htj := (hconv j).tendsto_at hj
  have hov : F.chart i p ∈ F.overlap i j := by
    refine ⟨(F.chart i).map_source hpi, ?_⟩
    rw [Set.mem_preimage, (F.chart i).left_inv hpi]; exact hpj
  have htr : F.transition i j (F.chart i p) = F.chart j p := by
    simp only [HolChartFamily.transition, (F.chart i).left_inv hpi]
  have heq : (fun n => R.S hX (α (φ n)) i (F.chart i p)) =
      fun n => R.S hX (α (φ n)) j (F.chart j p) := by
    funext n
    have := R.S_mem hX (α (φ n)) i j _ hov
    rw [this, htr]; simp
  rw [heq] at hti
  exact tendsto_nhds_unique hti htj

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

open Classical in
/-- The global function on `Y` defined by a family `b` on the core slices (read in any chart
whose core slice contains the point; `0` elsewhere). -/
def weightedTwistGlobal (F : HolChartFamily Y ι) (X : Set Y) (b : F.SliceSpace X) : Y → ℂ :=
  fun p => if h : ∃ i, p ∈ (F.chart i).source ∧ F.chart i p ∈ F.coreSlice X i then
    HolChartFamily.sliceExt b h.choose (F.chart h.choose p) else 0

theorem weightedTwistGlobal_eq {b : F.SliceSpace X}
    (hcompat : ∀ p i j, p ∈ (F.chart i).source → p ∈ (F.chart j).source →
      F.chart i p ∈ F.coreSlice X i → F.chart j p ∈ F.coreSlice X j →
      HolChartFamily.sliceExt b i (F.chart i p) = HolChartFamily.sliceExt b j (F.chart j p))
    {p : Y} {i : ι} (hpi : p ∈ (F.chart i).source) (hi : F.chart i p ∈ F.coreSlice X i) :
    weightedTwistGlobal F X b p = HolChartFamily.sliceExt b i (F.chart i p) := by
  have hex : ∃ i, p ∈ (F.chart i).source ∧ F.chart i p ∈ F.coreSlice X i := ⟨i, hpi, hi⟩
  rw [weightedTwistGlobal]
  split_ifs
  exact hcompat p _ i hex.choose_spec.1 hpi hex.choose_spec.2 hi

theorem norm_weightedTwistGlobal_le (b : F.SliceSpace X) (p : Y) :
    ‖weightedTwistGlobal F X b p‖ ≤ ‖b‖ := by
  rw [weightedTwistGlobal]
  split_ifs
  · exact HolChartFamily.norm_sliceExt_le b _ _
  · rw [norm_zero]; exact norm_nonneg _

theorem continuousOn_weightedTwistGlobal {b : F.SliceSpace X}
    (hcompat : ∀ p i j, p ∈ (F.chart i).source → p ∈ (F.chart j).source →
      F.chart i p ∈ F.coreSlice X i → F.chart j p ∈ F.coreSlice X j →
      HolChartFamily.sliceExt b i (F.chart i p) = HolChartFamily.sliceExt b j (F.chart j p))
    (hF : F.covers X) {M : Set Y} (hMX : M ⊆ X) :
    ContinuousOn (weightedTwistGlobal F X b) M := by
  intro p hp
  obtain ⟨i, hpi⟩ := mem_iUnion.1 (hF (hMX hp))
  set O := F.coreSet i
  have hO : IsOpen O := F.isOpen_coreSet i
  have hOs : O ⊆ (F.chart i).source := F.coreSet_subset_source i
  have hOcore : ∀ q ∈ O, F.chart i q ∈ F.core i := by
    rintro q ⟨z, hz, rfl⟩
    rw [(F.chart i).right_inv (F.core_subset_target i (interior_subset hz))]
    exact interior_subset hz
  have hslice : ∀ q ∈ M ∩ O, F.chart i q ∈ F.coreSlice X i := fun q hq =>
    ⟨hOcore q hq.2, by
      show (F.chart i).symm (F.chart i q) ∈ X
      rw [(F.chart i).left_inv (hOs hq.2)]; exact hMX hq.1⟩
  have hc : ContinuousOn (fun q => HolChartFamily.sliceExt b i (F.chart i q)) (M ∩ O) :=
    (HolChartFamily.continuousOn_sliceExt b i).comp
      ((F.chart i).continuousOn.mono (inter_subset_right.trans hOs)) hslice
  have hc' : ContinuousOn (weightedTwistGlobal F X b) (M ∩ O) :=
    hc.congr fun q hq => weightedTwistGlobal_eq hcompat (hOs hq.2) (hslice q hq)
  exact (continuousWithinAt_inter (hO.mem_nhds hpi)).1 (hc' p ⟨hp, hpi⟩)

namespace HolChartFamily

namespace ParametrixData

namespace FiniteRankCorrection

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D : F.ParametrixData X}
  (R : D.FiniteRankCorrection)

/-- **Lemma 7 (weighted gradient bound), chart form.**

Data: a finite holomorphic chart family `F` covering the compact `X ⊆ Y`, the right inverse `S`
of `∂̄` (`R`, Lemma 3), a compact `M ⊆ X` with nonempty frontier (`∂M`).

* `(0,1)`-forms `α n` on `X`, continuous on the core slices, `C¹` over `interior X`, bounded by
  `c`; a coefficient family `A` (`A = s v_z`), `C¹` and bounded over `interior M`, with
  `‖∂̄A - α n A‖ ≤ η n → 0` there (for `α n` the regularized quotients, see
  `norm_regularizedQuotient_le`, `norm_sub_regularizedQuotient_mul_le`,
  `norm_dzbar_conductivityField_le`);
* `Φ ≥ 0` continuous on `M`, reading `‖A i‖ e^{m i - τ h i}` in chart `i` over `interior M`,
  with `h i` harmonic and `Δ (m i) ≥ -K` (`m = log |dz|_g`);
* `ρ` continuous on `M` with `0 ≤ ρ ≤ P`, reading `ρ' i` with `Δ (ρ' i) ≥ δ`; `0 ≤ L`, `K < L δ`.

Then `Φ ≤ exp (2 ‖Sop‖ c + L P) · S` on `M` whenever `Φ ≤ S` on the frontier of `M`. -/
theorem weighted_gradient_bound (hX : IsCompact X) (hF : F.covers X)
    {M : Set Y} (hM : IsCompact M) (hMne : M.Nonempty) (hfr : (frontier M).Nonempty)
    (hMX : M ⊆ X)
    {α : ℕ → ι → ℂ → ℂ} (hαm : ∀ n, α n ∈ F.formSpace 0 1)
    (hαc : ∀ n i, ContinuousOn (α n i) (F.coreSlice X i))
    (hαs : ∀ n i, ContDiffOn ℝ 1 (α n i) (F.interiorSlice X i))
    {c : ℝ} (hc : 0 ≤ c) (hαb : ∀ n i, ∀ z ∈ F.coreSlice X i, ‖α n i z‖ ≤ c)
    {A : ι → ℂ → ℂ} (hA : ∀ i, ContDiffOn ℝ 1 (A i) (F.openSlice (interior M) i)) {CA : ℝ}
    (hAb : ∀ i, ∀ z ∈ F.openSlice (interior M) i, ‖A i z‖ ≤ CA)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hαA : ∀ n i, ∀ z ∈ F.openSlice (interior M) i,
      ‖dzbar (A i) z - α n i z * A i z‖ ≤ η n)
    {Φ : Y → ℝ} (hΦc : ContinuousOn Φ M) (hΦ0 : ∀ p, 0 ≤ Φ p)
    {ρ : Y → ℝ} (hρc : ContinuousOn ρ M) {P : ℝ} (hρ0 : ∀ p ∈ M, 0 ≤ ρ p)
    (hρP : ∀ p ∈ M, ρ p ≤ P)
    {m h ρ' : ι → ℂ → ℝ} {K δ L τ : ℝ}
    (hm : ∀ i, ContDiffOn ℝ 2 (m i) (F.openSlice (interior M) i))
    (hh : ∀ i, ContDiffOn ℝ 2 (h i) (F.openSlice (interior M) i))
    (hρ' : ∀ i, ContDiffOn ℝ 2 (ρ' i) (F.openSlice (interior M) i))
    (hΔh : ∀ i, ∀ z ∈ F.openSlice (interior M) i, Δ (h i) z = 0)
    (hΔm : ∀ i, ∀ z ∈ F.openSlice (interior M) i, -K ≤ Δ (m i) z)
    (hΔρ : ∀ i, ∀ z ∈ F.openSlice (interior M) i, δ ≤ Δ (ρ' i) z)
    (hL0 : 0 ≤ L) (hL : K < L * δ)
    (hΦA : ∀ i, ∀ z ∈ F.openSlice (interior M) i,
      Φ ((F.chart i).symm z) = ‖A i z‖ * Real.exp (m i z - τ * h i z))
    (hρρ' : ∀ i, ∀ z ∈ F.openSlice (interior M) i, ρ ((F.chart i).symm z) = ρ' i z)
    {S : ℝ} (hS : ∀ q ∈ frontier M, Φ q ≤ S) :
    ∀ p ∈ M, Φ p ≤ Real.exp (2 * (‖R.Sop hX‖ * c) + L * P) * S := by
  have hVX : interior M ⊆ interior X := interior_mono hMX
  -- the twist `b`
  obtain ⟨b, φ, hφ, hb, hconv⟩ := R.twist_exists_subseq hX hαc hc hαb
  have hcompat : ∀ p i j, p ∈ (F.chart i).source → p ∈ (F.chart j).source →
      F.chart i p ∈ F.coreSlice X i → F.chart j p ∈ F.coreSlice X j →
      sliceExt b i (F.chart i p) = sliceExt b j (F.chart j p) :=
    fun p i j h1 h2 h3 h4 => R.twist_limit_compat hX hconv h1 h2 h3 h4
  -- holomorphy of `e^{-b} A` along the same subsequence
  have hhol : ∀ i, DifferentiableOn ℂ (fun z => cexp (-sliceExt b i z) * A i z)
      (interior (F.core i) ∩ F.openSlice (interior M) i) :=
    R.twist_differentiableOn_of_tendsto hX hαm hαc hαs hc hαb isOpen_interior hVX hA hAb hη hαA
      hφ hb hconv
  -- the maximum principle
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
  set U := interior (F.core i) ∩ F.openSlice (interior M) i
  have hU : IsOpen U := isOpen_interior.inter (isOpen_openSlice isOpen_interior i)
  have hUO : U ⊆ F.openSlice (interior M) i := inter_subset_right
  refine ⟨F.chart i, hps, U, hU, ⟨hep ▸ hz0, (F.chart i).map_source hps, ?_⟩,
    fun z hz => (hUO hz).1, fun z => cexp (-sliceExt b i z) * A i z, hhol i,
    m i, h i, ρ' i, (hm i).mono hUO, (hh i).mono hUO, (hρ' i).mono hUO,
    fun z hz => hΔh i z (hUO hz), fun z hz => hΔm i z (hUO hz), fun z hz => hΔρ i z (hUO hz),
    fun z hz => ?_⟩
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
    rw [hbz, hΦA i z hzO, hρρ' i z hzO, norm_mul, Complex.norm_exp, Complex.neg_re]
    rw [show m i z - τ * h i z + L * ρ' i z = (m i z - τ * h i z) + L * ρ' i z by ring,
      Real.exp_add, Real.exp_add]
    ring

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.twist_limit_compat
#print axioms PLaplaceGenus.continuousOn_weightedTwistGlobal
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.weighted_gradient_bound
