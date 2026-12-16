import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.Translation
import TauCeti.MeasureTheory.Function.Lp.Translation

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "F" => WithLp 2 (ℝ × E)
local notation "Vol" => (volume : Measure F)
local notation "H" => (normalHalfSpace (E := E) 0)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem halfSpace_normalShift_mapsTo {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (· + (WithLp.toLp 2 (t, 0) : F)) H H := by
  intro x hx
  change 0 < x.fst + t
  exact add_pos_of_pos_of_nonneg hx ht

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem whole_shift_mapsTo (v : F) :
    MapsTo (· + v) (⊤ : Opens F) (⊤ : Opens F) := fun _ _ => trivial

private theorem continuous_w1p_whole_translate
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : W1p Vol (⊤ : Opens F) p) :
    Continuous fun v : F => W1p.translate (whole_shift_mapsTo v) u := by
  let ν := (Vol).restrict ((⊤ : Opens F) : Set F)
  have hν : ν = Vol := Measure.restrict_univ
  let _ : ν.IsAddHaarMeasure := hν.symm ▸ inferInstanceAs (Vol).IsAddHaarMeasure
  let w (v : F) : W1p Vol (⊤ : Opens F) p := W1p.translate (whole_shift_mapsTo v) u
  have hVal (v : F) : W1p.value (w v) = ν.translateLp p v (W1p.value u) := by
    apply Lp.ext
    exact (W1p.value_translate_ae (whole_shift_mapsTo v) u).trans
      (Measure.coeFn_translateLp (mu := ν) v (W1p.value u)).symm
  have hGrad (v : F) : W1p.gradient (w v) = ν.translateLp p v (W1p.gradient u) := by
    apply Lp.ext
    exact (W1p.gradient_translate_ae (whole_shift_mapsTo v) u).trans
      (Measure.coeFn_translateLp (mu := ν) v (W1p.gradient u)).symm
  apply continuous_iff_continuousAt.2
  intro v
  apply W1p.tendsto_iff_value_gradient.2
  change Tendsto (fun t => W1p.value (w t)) (𝓝 v) (𝓝 (W1p.value (w v))) ∧
    Tendsto (fun t => W1p.gradient (w t)) (𝓝 v) (𝓝 (W1p.gradient (w v)))
  simp_rw [hVal, hGrad]
  have hv : ContinuousAt (fun t => ν.translateLp p t (W1p.value u)) v :=
    (Measure.continuous_translateLp (mu := ν) hp (W1p.value u)).continuousAt
  have hg : ContinuousAt (fun t => ν.translateLp p t (W1p.gradient u)) v :=
    (Measure.continuous_translateLp (mu := ν) hp (W1p.gradient u)).continuousAt
  exact ⟨hv, hg⟩

/-- The traces of inward translates converge strongly to the Sobolev trace.
When the bulk representative is continuous on the open half-space, each
strictly inward slice represents the trace of its translate. -/
theorem exists_halfSpaceTrace_strong_normal_slices
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : W1p Vol H p) {f : F → ℝ} (hf : ContinuousOn f H)
    (hfEq : (W1p.value u : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] f) :
    ∃ S : ℝ → Lp ℝ p (volume : Measure E),
      Tendsto S (𝓝[>] (0 : ℝ)) (𝓝 (W1p.halfSpaceTrace hp 0 u)) ∧
      ∀ t > (0 : ℝ), (S t : E → ℝ) =ᵐ[(volume : Measure E)] fun y => f (WithLp.toLp 2 (t, y)) := by
  let w := W1p.extendByReflectionL 0 u
  let tr (v : F) : W1p Vol (⊤ : Opens F) p :=
    W1p.translate (whole_shift_mapsTo v) w
  let R (t : ℝ) := W1p.restrictL (le_top : H ≤ ⊤) (tr (WithLp.toLp 2 (t, 0)))
  have htr₀ : tr 0 = w := by
    apply W1p.ext_value
    apply Lp.ext
    simpa only [tr, add_zero] using W1p.value_translate_ae (whole_shift_mapsTo (0 : F)) w
  have hR₀ : R 0 = u := by
    change W1p.restrictL (le_top : H ≤ ⊤) (tr 0) = u
    rw [htr₀]
    exact W1p.restrictL_extendByReflectionL 0 u
  have hR : Continuous R := (W1p.restrictL (le_top : H ≤ ⊤)).continuous.comp
    ((continuous_w1p_whole_translate hp w).comp (by fun_prop))
  let S (t : ℝ) := W1p.halfSpaceTrace hp 0 (R t)
  refine ⟨S, ?_, ?_⟩
  · have h : ContinuousAt S 0 := ((W1p.halfSpaceTrace hp 0).continuous.comp hR).continuousAt
    rw [show W1p.halfSpaceTrace hp 0 u = S 0 by simp only [S, hR₀]]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  · intro t ht
    let v : F := WithLp.toLp 2 (t, 0)
    have hm : MapsTo (· + v) H H := halfSpace_normalShift_mapsTo ht.le
    have hc : ContinuousOn (fun x => f (x + v)) {x : F | 0 ≤ x.fst} :=
      hf.comp (continuous_add_const v).continuousOn (fun x hx => by
        change 0 < x.fst + t
        exact add_pos_of_nonneg_of_pos hx ht)
    have hEq : (W1p.value (R t) : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] fun x => f (x + v) := by
      have hwEq : (W1p.value w : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] f := by
        have hres := W1p.value_restrictL_ae (le_top : H ≤ ⊤) w
        rw [W1p.restrictL_extendByReflectionL] at hres
        exact hres.symm.trans hfEq
      have hmp := (measurePreserving_add_right Vol v).restrict_preimage (normalHalfSpace (E := E) 0).isOpen.measurableSet
      have hshift := (hmp.quasiMeasurePreserving.ae_eq_comp hwEq).filter_mono
        (ae_mono (Measure.restrict_mono_set Vol hm))
      refine (W1p.value_restrictL_ae (le_top : H ≤ ⊤) (tr v)).trans ?_
      exact ((W1p.value_translate_ae (whole_shift_mapsTo v) w).filter_mono
        (ae_mono (Measure.restrict_mono_set Vol (SetLike.coe_subset_coe.mpr (le_top : H ≤ ⊤))))).trans hshift
    have h := W1p.halfSpaceTrace_apply_ae_of_continuousOn hp 0 hc hEq
    filter_upwards [h] with y hy
    change S t y = f (WithLp.toLp 2 (0, y) + v) at hy
    simpa only [v, ← WithLp.toLp_add, Prod.mk_add_mk, zero_add, add_zero] using hy

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpaceTrace_strong_normal_slices
