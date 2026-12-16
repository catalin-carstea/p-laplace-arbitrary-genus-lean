import CauchyOperatorDensityLocal
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Global density of `∂̄` (Lemma 3, paragraph "Density")

Let `Y` be a connected Riemann surface, `X ⊆ Y` compact with `Y \ X ≠ ∅`, and `F` a finite
holomorphic chart family covering `X`. For every `(0,1)`-form `g` whose coefficients are
continuous on the core slices over `X` and every `ε > 0` there is a smooth compactly supported
function `v` on `Y` with `‖∂̄ v - g‖_X < ε` (`HolChartFamily.exists_dbar_approx`).

Proof. Decompose `g|_X = Σ_i (push_i φ_i)|_X` with a partition of unity and Tietze extensions
(`HolChartFamily.exists_decomposition`). If `g|_X` were not in the closure of
`{(∂̄ v)|_X}`, Hahn–Banach would give a bounded functional `ℓ` on the slice space annihilating all
`(∂̄ v)|_X` with `ℓ(g|_X) ≠ 0`. By `Cutoffs.exists_density` and `Cutoffs.eqOn_zero_density`,
`ℓ (push_i φ) = 0` for every continuous `φ` with compact support in `U i`, a contradiction.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate BoundedContinuousFunction ENNReal

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

theorem isClosed_coreSlice [T2Space Y] {X : Set Y} (hX : IsCompact X) (i : ι) :
    IsClosed (F.coreSlice X i) :=
  ((F.chart i).continuousOn_symm.mono (F.core_subset_target i)).preimage_isClosed_of_isClosed
    (F.isCompact_core i).isClosed hX.isClosed

/-- **Decomposition.** A `(p,q)`-form with coefficients continuous on the core slices is, on the
core slices, a finite sum of pushforwards of continuous functions with compact support in the
interiors of the cores. -/
theorem exists_decomposition [T2Space Y] [SigmaCompactSpace Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]
    [Fintype ι] {p q : ℕ} {X : Set Y} (hX : IsCompact X) (hF : F.covers X) {g : ι → ℂ → ℂ}
    (hg : g ∈ F.formSpace p q) (hgc : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) :
    ∃ φ : ι → ℂ → ℂ, (∀ i, Continuous (φ i)) ∧ (∀ i, HasCompactSupport (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ interior (F.core i)) ∧
      ∀ j, ∀ z ∈ F.coreSlice X j, ∑ i, F.push p q i (φ i) j z = g j z := by
  obtain ⟨K, ρ, -, hXK, hρ⟩ := F.exists_partition hX hF
  -- Tietze extensions of the coefficients
  have hG : ∀ i, ∃ G : C(ℂ, ℂ), ∀ z ∈ F.coreSlice X i, G z = g i z := by
    intro i
    obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq (isClosed_coreSlice hX i)
      ⟨(F.coreSlice X i).domRestrict (g i), (hgc i).domRestrict⟩
    exact ⟨G, fun z hz => DFunLike.congr_fun hG ⟨z, hz⟩⟩
  choose G hG using hG
  -- the partition functions in chart coordinates
  set ρt : ι → ℂ → ℂ := fun i =>
    (F.chart i).target.indicator fun w => ((ρ i ((F.chart i).symm w) : ℝ) : ℂ) with hρt
  set T : ι → Set ℂ := fun i => F.chart i '' tsupport (ρ i) with hT
  have htsρ : ∀ i, tsupport (ρ i) ⊆ (F.chart i).source := fun i =>
    (hρ i).trans (F.coreSet_subset_source i)
  have hTc : ∀ i, IsCompact (T i) := fun i =>
    (IsCompact.of_isClosed_subset
      (F.isCompact_symm_image (F.isCompact_core i) (F.core_subset_target i))
      (isClosed_tsupport _) ((hρ i).trans (image_mono interior_subset))).image_of_continuousOn
      ((F.chart i).continuousOn.mono (htsρ i))
  have hTint : ∀ i, T i ⊆ interior (F.core i) := by
    rintro i _ ⟨x, hx, rfl⟩
    obtain ⟨z₀, hz₀, rfl⟩ := hρ i hx
    rw [(F.chart i).right_inv (F.core_subset_target i (interior_subset hz₀))]
    exact hz₀
  have hTt : ∀ i, T i ⊆ (F.chart i).target := fun i =>
    (hTint i).trans (interior_subset.trans (F.core_subset_target i))
  have hρts : ∀ i, tsupport (ρt i) ⊆ T i := by
    intro i
    refine closure_minimal (fun w hw => ?_) (hTc i).isClosed
    have hwt : w ∈ (F.chart i).target := by
      by_contra h; exact hw (indicator_of_notMem h _)
    have hne : ρ i ((F.chart i).symm w) ≠ 0 := by
      intro h0; apply hw; simp [hρt, indicator_of_mem hwt, h0]
    exact ⟨_, subset_tsupport _ hne, (F.chart i).right_inv hwt⟩
  have hρc : ∀ i, Continuous (ρt i) := by
    intro i
    refine ContinuousOn.continuous_of_tsupport_subset ?_ (F.chart i).open_target
      ((hρts i).trans (hTt i))
    refine ContinuousOn.congr ((continuous_ofReal.comp (ρ i).contMDiff.continuous).comp_continuousOn
      (F.chart i).continuousOn_symm) fun w hw => ?_
    simp [hρt, indicator_of_mem hw]
  refine ⟨fun i => fun w => ρt i w * G i w, fun i => (hρc i).mul (G i).continuous,
    fun i => (show HasCompactSupport (ρt i) from IsCompact.of_isClosed_subset (hTc i)
      (isClosed_tsupport _) (hρts i)).mul_right,
    fun i => (tsupport_mul_subset_left).trans ((hρts i).trans (hTint i)), fun j z hz => ?_⟩
  set y := (F.chart j).symm z with hy
  have hyK : y ∈ K := interior_subset (hXK hz.2)
  have hzt : z ∈ (F.chart j).target := F.core_subset_target j hz.1
  have hterm : ∀ i, F.push p q i (fun w => ρt i w * G i w) j z = (ρ i y : ℂ) * g j z := by
    intro i
    by_cases hzi : z ∈ F.overlap j i
    · have hτ := F.transition_mem_target hzi
      have hsy : (F.chart i).symm (F.transition j i z) = y := F.symm_transition hzi
      rw [F.push_of_mem p q _ hzi]
      simp only [hρt, indicator_of_mem hτ, hsy]
      by_cases h0 : ρ i y = 0
      · simp [h0]
      · have hyc : y ∈ F.coreSet i := hρ i (subset_tsupport _ h0)
        obtain ⟨z₀, hz₀, hyz₀⟩ := hyc
        have hτz : F.transition j i z = z₀ := by
          show F.chart i y = z₀
          rw [← hyz₀]; exact (F.chart i).right_inv (F.core_subset_target i (interior_subset hz₀))
        have hsl : F.transition j i z ∈ F.coreSlice X i :=
          ⟨hτz ▸ interior_subset hz₀, by simp only [mem_preimage, hsy]; exact hz.2⟩
        rw [hG i _ hsl, hg j i z hzi]
        ring
    · rw [F.push_of_notMem p q _ hzi]
      have h0 : ρ i y = 0 := by
        by_contra h0
        exact hzi ⟨hzt, F.coreSet_subset_source i (hρ i (subset_tsupport _ h0))⟩
      simp [h0]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← ofReal_sum,
    ρ.sum_eq_one_of_fintype hyK, ofReal_one, one_mul]

/-- **Global density of `∂̄`.** Let `Y` be a connected Riemann surface, `X ⊆ Y` compact with
`Y \ X` nonempty, and `F` a finite holomorphic chart family covering `X`. Every `(0,1)`-form `g`
with coefficients continuous on the core slices over `X` is a uniform limit on `X` of `∂̄ v`,
`v` smooth with compact support in `Y`. -/
theorem exists_dbar_approx [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    [ConnectedSpace Y] [Fintype ι] (F : HolChartFamily Y ι) {X : Set Y} (hX : IsCompact X)
    (hXc : (Xᶜ).Nonempty) (hF : F.covers X) {g : ι → ℂ → ℂ} (hg : g ∈ F.formSpace 0 1)
    (hgc : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v : Y → ℂ) (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ v ∧ HasCompactSupport v),
      F.supNormOn X (((F.dbar ⟨F.ofFun v, F.ofFun_mem_smooth hv.1⟩ : F.smoothFormSpace 0 1) :
        ι → ℂ → ℂ) - g) < ENNReal.ofReal ε := by
  obtain ⟨φ, hφc, hφs, hφt, hφg⟩ := exists_decomposition (p := 0) (q := 1) hX hF hg hgc
  obtain ⟨C⟩ := F.nonempty_cutoffs
  have hφU : ∀ i, tsupport (φ i) ⊆ C.U i := fun i =>
    (hφt i).trans (interior_subset.trans (C.core_subset_U i))
  set x : F.DensitySliceSpace X := ∑ i, C.pushL X 0 1 i (annBCF (φ i) (hφc i) (hφs i)) with hxdef
  have hxg : ∀ j (z : F.coreSlice X j), x j z = g j z := by
    intro j z
    rw [hxdef, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply, ← hφg j z z.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact C.pushL_apply_of_tsupport X 0 1 (hφU i) j z
  set M : Submodule ℂ (F.DensitySliceSpace X) := LinearMap.range (F.dbarSlice X) with hMdef
  have hxM : x ∈ closure (M : Set (F.DensitySliceSpace X)) := by
    by_contra hx
    have hn : ‖(Submodule.Quotient.mk x : F.DensitySliceSpace X ⧸ M)‖ ≠ 0 := fun h =>
      hx ((QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure (S := M.toAddSubgroup) (m := x)).1 h)
    obtain ⟨ψ, -, hψx⟩ := exists_dual_vector ℂ _ hn
    set ℓ : StrongDual ℂ (F.DensitySliceSpace X) :=
      (ψ.toLinearMap.comp M.mkQ).mkContinuous ‖ψ‖ fun e => by
        show ‖ψ (Submodule.Quotient.mk e)‖ ≤ ‖ψ‖ * ‖e‖
        exact (ψ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le _ e) (norm_nonneg _))
      with hℓdef
    have hℓ : ∀ v, ℓ (F.dbarSlice X v) = 0 := fun v => by
      show ψ (Submodule.Quotient.mk (F.dbarSlice X v)) = 0
      rw [(Submodule.Quotient.mk_eq_zero M).2 ⟨v, rfl⟩, map_zero]
    have hℓx : ℓ x ≠ 0 := by
      show ψ (Submodule.Quotient.mk x) ≠ 0
      rw [hψx]
      exact ofReal_ne_zero.2 hn
    apply hℓx
    rw [hxdef, map_sum]
    exact Finset.sum_eq_zero fun i _ =>
      C.pushL_eq_zero_of_dbar_annihilates ℓ hℓ hX.isClosed hXc hF _ (hφs i) (hφU i)
  obtain ⟨b, ⟨v, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hxM ε hε
  refine ⟨v, mem_smoothCompact.1 v.2, lt_of_le_of_lt (supNormOn_le_ofReal fun j z hz => ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).2 hb)⟩
  rw [dist_comm, dist_eq_norm, Pi.sub_apply]
  have h := norm_apply_le_norm F (F.dbarSlice X v - x) j ⟨z, hz⟩
  rwa [Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply, hxg] at h

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.exists_density
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.eventuallyEq_zero_of_eventuallyEq_zero
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.eqOn_zero_density
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.pushL_eq_zero_of_dbar_annihilates
#print axioms PLaplaceGenus.HolChartFamily.exists_decomposition
#print axioms PLaplaceGenus.HolChartFamily.exists_dbar_approx
