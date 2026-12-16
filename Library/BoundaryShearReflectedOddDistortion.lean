import BoundaryShearReflectedDistortion
import Mathlib.Tactic.Ring

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "H" => normalHalfSpace (E := ℝ) 0
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem boundaryNaturalDistortion_flip {K C a b : ℝ} {A B : F}
    (h : boundaryNaturalDistortion K C a b A B) :
    boundaryNaturalDistortion K C a (-b) (normalLinearReflection ℝ A)
      (-normalLinearReflection ℝ B) := by
  unfold boundaryNaturalDistortion at h ⊢
  simp only [normalLinearReflection_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.neg_fst, WithLp.neg_snd, neg_neg, abs_neg, neg_sq]
  convert h using 1; ring

set_option maxHeartbeats 2500000 in
/-- Even reflection of the normal component and odd reflection of the
zero-trace tangential component preserve the signed distortion law on a
full flat-face ball. -/
theorem exists_boundary_distortion_reflection_odd
    {z : F} (hz : z.fst = 0) {r K C : ℝ}
    (u v : W1p Vol H 2) (hv : W1p.halfSpaceTrace (by simp : (2 : ℝ≥0∞) ≠ ⊤) 0 v = 0)
    (hI : ∀ᵐ x ∂(Vol).restrict (ball z r ∩ (H : Set F)),
      boundaryNaturalDistortion K C (W1p.value u x) (W1p.value v x)
        (W1p.gradient u x) (W1p.gradient v x)) :
    ∃ U V : W1p Vol (⊤ : Opens F) 2,
      (W1p.value U : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] W1p.value u ∧
      (W1p.value V : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] W1p.value v ∧
      (∀ᵐ x ∂Vol, W1p.value V (normalReflection ℝ 0 x) = -W1p.value V x) ∧
      ∀ᵐ x ∂(Vol).restrict (ball z r),
        boundaryNaturalDistortion K C (W1p.value U x) (W1p.value V x)
          (W1p.gradient U x) (W1p.gradient V x) := by
  let U := W1p.extendByReflectionL 0 u
  obtain ⟨V, hVv, hVg⟩ := exists_halfSpace_oddReflection (by simp) v hv
  have hUv := W1p.value_extendByReflectionL_ae 0 u
  have hUg := W1p.gradient_extendByReflectionL_ae 0 u
  let R := normalReflection ℝ 0
  have hR (x : F) : (R x).fst = -x.fst := by simp [R, normalReflection_apply]
  have hpos (x : F) (hx : x ∈ H) : R x ∉ H := by
    change 0 < x.fst at hx
    change ¬ 0 < (R x).fst
    rw [hR]
    linarith
  have hneg (x : F) (hx : x.fst < 0) : R x ∈ H := by
    change 0 < (R x).fst
    rw [hR]
    linarith
  have hI' := ae_imp_of_ae_restrict hI
  have hIR : ∀ᵐ x ∂Vol, R x ∈ ball z r ∩ (H : Set F) →
      boundaryNaturalDistortion K C (W1p.value u (R x)) (W1p.value v (R x))
        (W1p.gradient u (R x)) (W1p.gradient v (R x)) :=
    (measurePreserving_normalReflection (E := ℝ) 0).quasiMeasurePreserving.ae hI'
  have hOdd : ∀ᵐ x ∂Vol, W1p.value V (R x) = -W1p.value V x := by
    have hPull := (measurePreserving_normalReflection (E := ℝ) 0).quasiMeasurePreserving.ae_eq_comp hVv
    filter_upwards [hVv, hPull] with x hx hρ
    let A := (H : Set F).indicator (W1p.value v : F → ℝ)
    change W1p.value V (R x) = A (R x) - A (R (R x)) at hρ
    change W1p.value V x = A x - A (R x) at hx
    rw [hρ, hx, show R (R x) = x from normalReflection_normalReflection 0 x]
    ring
  refine ⟨U, V, ?_, ?_, hOdd, ?_⟩
  · filter_upwards [hUv.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := Vol) (H).isOpen.measurableSet] with x hu hx
    simpa only [indicator_of_mem hx, indicator_of_notMem (show normalReflection ℝ 0 x ∉ H from hpos x hx), add_zero] using hu
  · filter_upwards [hVv.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := Vol) (H).isOpen.measurableSet] with x huv hx
    simpa only [indicator_of_mem hx, indicator_of_notMem (show normalReflection ℝ 0 x ∉ H from hpos x hx), sub_zero] using huv
  have hface : ∀ᵐ x ∂Vol, x.fst ≠ 0 := ae_iff.2 (by
    simpa only [ne_eq, not_not] using Measure.addHaar_setOf_fst_eq (E := ℝ) Vol 0)
  rw [ae_restrict_iff' isOpen_ball.measurableSet]
  filter_upwards [hUv, hUg, hVv, hVg, hI', hIR, hface] with x hu hug hvv hvg hix hir hx hxball
  rcases lt_or_gt_of_ne hx with h | h
  · have hxH : x ∉ H := fun hHx => h.not_gt hHx
    have hRpos := hneg x h
    have hRb := mapsTo_normalReflection_ball hz r hxball
    rw [hu, hug, hvv, hvg, indicator_of_notMem hxH, indicator_of_notMem hxH,
      indicator_of_notMem hxH, indicator_of_notMem hxH,
      indicator_of_mem hRpos, indicator_of_mem hRpos, indicator_of_mem hRpos, indicator_of_mem hRpos,
      zero_add, zero_add, zero_sub, zero_sub]
    exact boundaryNaturalDistortion_flip (hir ⟨hRb, hRpos⟩)
  · have hxH : x ∈ H := h
    have hRneg := hpos x hxH
    rw [hu, hug, hvv, hvg, indicator_of_mem hxH, indicator_of_mem hxH,
      indicator_of_mem hxH, indicator_of_mem hxH,
      indicator_of_notMem hRneg, indicator_of_notMem hRneg, indicator_of_notMem hRneg,
      indicator_of_notMem hRneg, map_zero, add_zero, add_zero, sub_zero, sub_zero]
    exact hix ⟨hxball, hxH⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundary_distortion_reflection_odd
