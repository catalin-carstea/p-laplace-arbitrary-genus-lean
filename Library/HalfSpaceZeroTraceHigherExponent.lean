import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Kernel

open MeasureTheory TauCeti Set TopologicalSpace InnerProductSpace
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

private abbrev E := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 2200000 in
/-- Higher integrability of the same value and gradient preserves the
homogeneous Dirichlet condition. The lower jet provides the whole-space
distributional equation, so raising its exponent creates no face term. -/
theorem exists_halfSpace_higherExponent_zeroTrace {a : ℝ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (u : W1p Vol (normalHalfSpace (E := ℝ) a) p) (hu : u ∈ w1p0Submodule Vol (normalHalfSpace (E := ℝ) a) p)
    (hv : MemLp (W1p.value u : E → ℝ) q ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)))
    (hg : MemLp (W1p.gradient u : E → E) q ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set E))) :
    ∃ v : W1p Vol (normalHalfSpace (E := ℝ) a) q, v ∈ w1p0Submodule Vol (normalHalfSpace (E := ℝ) a) q ∧
      (W1p.value v : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)] W1p.value u ∧
      (W1p.gradient v : E → E) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)] W1p.gradient u := by
  let H : Opens E := normalHalfSpace (E := ℝ) a
  let hH : H ≤ ⊤ := le_top
  let u₀ : W1p0 Vol H p := ⟨u, hu⟩
  let U : W1p Vol ⊤ p := W1p0.extendByZeroL hH u₀
  have hUv : (W1p.value U : E → ℝ) =ᵐ[Vol] (H : Set E).indicator (W1p.value u) := by
    rw [show W1p.value U = W1p.value (W1p0.extendByZeroL hH u₀ : W1p Vol ⊤ p) from rfl,
      W1p0.value_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ H.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hH) (W1p.value u)
  have hUg : (W1p.gradient U : E → E) =ᵐ[Vol] (H : Set E).indicator (W1p.gradient u) := by
    rw [show W1p.gradient U = W1p.gradient (W1p0.extendByZeroL hH u₀ : W1p Vol ⊤ p) from rfl,
      W1p0.gradient_extendByZeroL]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ H.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hH) (W1p.gradient u)
  have hV : MemLp (W1p.value U : E → ℝ) q ((Vol).restrict (⊤ : Opens E)) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact MemLp.ae_eq hUv.symm ((memLp_indicator_iff_restrict H.isOpen.measurableSet.nullMeasurableSet).2 hv)
  have hG : MemLp (W1p.gradient U : E → E) q ((Vol).restrict (⊤ : Opens E)) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    exact MemLp.ae_eq hUg.symm ((memLp_indicator_iff_restrict H.isOpen.measurableSet.nullMeasurableSet).2 hg)
  obtain ⟨V, hVv, hVg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hV
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hG)
    (W1p.hasWeakFDerivOn U)
  simp only [Opens.coe_top, Measure.restrict_univ] at hVv hVg
  have hVg' : (W1p.gradient V : E → E) =ᵐ[Vol] W1p.gradient U := by
    filter_upwards [hVg] with x hx
    change W1p.gradient V x = (InnerProductSpace.toDual ℝ E).symm
      (InnerProductSpace.toDual ℝ E (W1p.gradient U x)) at hx
    exact hx.trans ((InnerProductSpace.toDual ℝ E).symm_apply_apply _)
  let v := W1p.restrictL hH V
  refine ⟨v, W1p.restrictL_mem_w1p0Submodule_normalHalfSpace hq a V ?_, ?_, ?_⟩
  · filter_upwards [hVv, hUv] with x hx hx' h
    rw [hx, hx', indicator_of_notMem h]
  · filter_upwards [W1p.value_restrictL_ae hH V, ae_restrict_of_ae (hVv.trans hUv),
      ae_restrict_mem (μ := Vol) H.isOpen.measurableSet] with x hx hx' h
    rw [hx, hx', indicator_of_mem h]
  · filter_upwards [W1p.gradient_restrictL_ae hH V, ae_restrict_of_ae (hVg'.trans hUg),
      ae_restrict_mem (μ := Vol) H.isOpen.measurableSet] with x hx hx' h
    rw [hx, hx', indicator_of_mem h]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_higherExponent_zeroTrace
