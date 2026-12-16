import FlatTangentialRestriction
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Continuous
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Kernel

noncomputable section

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000

open Filter Set TopologicalSpace MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff Gradient Topology

namespace PLaplaceGenus

private abbrev P := WithLp 2 (ℝ × ℝ)

/-- A continuous representative of a zero-trace Sobolev function vanishes
on the flat face wherever it agrees almost everywhere with that function. -/
theorem flat_continuous_value_eq_zero_of_localAgreement
    {a : ℝ} {V : Set P} (hV : IsOpen V) {f : P → ℝ}
    (hf : ContinuousOn f ({x : P | a ≤ x.fst} ∩ V))
    (u : W1p0 volume (normalHalfSpace (E := ℝ) a) 2)
    (hu : (W1p.value u.val : P → ℝ) =ᵐ[volume.restrict
      (((normalHalfSpace (E := ℝ) a : Opens P) : Set P) ∩ V)] f)
    {x : P} (hx : x ∈ V) (hxa : x.fst = a) : f x = 0 := by
  let H := normalHalfSpace (E := ℝ) a
  let S : Set P := {w | a ≤ w.fst}
  obtain ⟨χ, hχV, hχc, hχ, _, hχx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hV.mem_nhds hx)
  obtain ⟨B, hB, hχB, hgB⟩ := (hχ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hχc
  let v := W1p.contDiffSMul χ hχ hB (fun y (_ : y ∈ H) => hχB y)
    (fun y (_ : y ∈ H) => hgB y) u.val
  have hv : v ∈ w1p0Submodule volume H 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule hχ hB (fun y _ => hχB y) (fun y _ => hgB y) u.property
  let g : P → ℝ := fun y => χ y * f y
  have hg : ContinuousOn g S := by
    intro y hy
    by_cases hyV : y ∈ V
    · have ht := (hχ.continuous.continuousOn.mul hf) y ⟨hy, hyV⟩
      unfold ContinuousWithinAt at ht ⊢
      rw [inter_comm, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hV.mem_nhds hyV))] at ht
      exact ht
    · have hys := fun h => hyV (hχV h)
      have hzero : g =ᶠ[𝓝[S] y] fun _ => 0 := by
        filter_upwards [nhdsWithin_le_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds hys)]
          with z hz
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _
      exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem hzero hy
  have hmu : ∀ᵐ y ∂volume.restrict H, y ∈ V → W1p.value u.val y = f y := by
    have he := (ae_restrict_iff' (H.isOpen.measurableSet.inter hV.measurableSet)).1 hu
    filter_upwards [ae_restrict_of_ae (s := (H : Set P)) he,
      ae_restrict_mem H.isOpen.measurableSet] with y hy hyH hyV
    exact hy ⟨hyH, hyV⟩
  have hvg : (W1p.value v : P → ℝ) =ᵐ[volume.restrict H] g := by
    have hm := W1p.value_contDiffSMul_ae hχ hB (fun y (_ : y ∈ H) => hχB y)
      (fun y (_ : y ∈ H) => hgB y) u.val
    filter_upwards [hm, hmu] with y hy hyV
    change _ = χ y * f y
    rw [hy, smul_eq_mul]
    by_cases h : y ∈ V
    · rw [hyV h]
    · rw [image_eq_zero_of_notMem_tsupport (fun hs => h (hχV hs)), zero_mul, zero_mul]
  have ht := W1p.halfSpaceTrace_apply_ae_of_continuousOn (E := ℝ) (u := v)
    (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) a hg hvg
  have htrace : W1p.halfSpaceTrace (E := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) a v = 0 :=
    (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero (by norm_num) a v).1 hv
  rw [htrace] at ht
  have hcont : Continuous (fun y : ℝ => g (WithLp.toLp 2 (a, y))) :=
    hg.comp_continuous ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp (continuous_const.prodMk continuous_id))
      (fun y => by change a ≤ (WithLp.toLp 2 (a, y)).fst; simp)
  have hzero : (fun y : ℝ => g (WithLp.toLp 2 (a, y))) =ᵐ[(volume : Measure ℝ)] fun _ => 0 := by
    filter_upwards [ht, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y hy hy₀
    exact hy.symm.trans hy₀
  have heq := (Continuous.ae_eq_iff_eq (volume : Measure ℝ) hcont continuous_const).1 hzero
  have hy := congrFun heq x.snd
  have hto : WithLp.toLp 2 (a, x.snd) = x := by
    rw [← hxa]
    cases x
    rfl
  change g (WithLp.toLp 2 (a, x.snd)) = 0 at hy
  rw [hto] at hy
  simpa only [g, hχx, one_mul] using hy

end PLaplaceGenus

#print axioms PLaplaceGenus.flat_continuous_value_eq_zero_of_localAgreement
