import ExtensionSobolevData
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Sobolev.Trace.HalfSpace

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus

/-- Fractional boundary data yield a Sobolev half-space section after
smoothing at the height scale and applying a compactly supported height cutoff. -/
theorem exists_halfSpace_boundaryMollify {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ∞)
    {f η : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume)
    (hfin : boundaryDifferenceIntegral p.toReal f < ∞)
    (hη : ContDiff ℝ 1 η) (hcomp : HasCompactSupport η) :
    ∃ u : W1p (volume : Measure (WithLp 2 (ℝ × ℝ))) (normalHalfSpace (E := ℝ) 0) p,
      W1p.value u =ᵐ[(volume : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (normalHalfSpace (E := ℝ) 0)]
        fun x => η x.fst * boundaryMollify f x.fst x.snd := by
  let E := WithLp 2 (ℝ × ℝ)
  let H := normalHalfSpace (E := ℝ) 0
  let e : E ≃L[ℝ] ℝ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  let U : ℝ × ℝ → ℝ := fun z => η z.1 * boundaryMollify f z.1 z.2
  let V : E → ℝ := U ∘ e
  let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  let ν : Measure E := volume.restrict H
  have hpr : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  obtain ⟨hUd, hU, hDU⟩ :=
    boundaryMollify_cutoff_sobolevData hpr hpTop hmf hf hfin hη hcomp
  have hset : (e : E → ℝ × ℝ) ⁻¹' (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) = (H : Set E) := by
    ext x
    exact ⟨fun h => (mem_normalHalfSpace 0 x).2 h.1,
      fun h => ⟨(mem_normalHalfSpace 0 x).1 h, mem_univ _⟩⟩
  have he : MeasurePreserving e ν μ := by
    have h : MeasurePreserving e (volume : Measure E) (volume : Measure (ℝ × ℝ)) :=
      WithLp.volume_preserving_ofLp ℝ ℝ
    have h' := h.restrict_preimage ((measurableSet_Ioi (a := (0 : ℝ))).prod (MeasurableSet.univ (α := ℝ)))
    rw [hset, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h'
    exact h'
  have hVd (x : E) (hx : x ∈ H) :
      HasFDerivAt V ((fderiv ℝ U (e x)).comp e.toContinuousLinearMap) x := by
    have hxpos : 0 < (e x).1 := (mem_normalHalfSpace 0 x).1 hx
    exact (hUd (e x) hxpos).hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt
  have hV : MemLp V p ν := hU.comp_measurePreserving he
  have hDV' : MemLp (fun x : E => (fderiv ℝ U (e x)).comp e.toContinuousLinearMap) p ν := by
    have hD := hDU.comp_measurePreserving he
    refine hD.of_le_mul (c := ‖e.toContinuousLinearMap‖) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hc : Continuous (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D.comp e.toContinuousLinearMap) :=
        continuous_id.clm_comp continuous_const
      exact (hc.measurable.comp ((measurable_fderiv ℝ U).comp he.measurable)).aestronglyMeasurable
    · simpa only [Function.comp_apply, mul_comm ‖e.toContinuousLinearMap‖] using
        (fderiv ℝ U (e x)).opNorm_comp_le e.toContinuousLinearMap
  have hDV : MemLp (fderiv ℝ V) p ν := by
    refine (memLp_congr_ae ?_).1 hDV'
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) H.isOpen.measurableSet] with x hx
    exact (hVd x hx).fderiv.symm
  have hw : HasWeakFDerivOn (volume : Measure E) H V (fderiv ℝ V) :=
    hasWeakFDerivOn_of_differentiableOn (locallyIntegrableOn_of_locallyIntegrable_restrict (hDV.locallyIntegrable Fact.out))
      (fun x hx => (hVd x hx).differentiableAt)
  obtain ⟨u, hu, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hV hDV hw
  exact ⟨u, hu⟩

/-- The height cutoff retains the smoothing operator near the boundary. -/
noncomputable def boundaryLiftCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem boundaryLiftCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) :
    boundaryLiftCutoff t = 1 := by
  apply boundaryLiftCutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, boundaryLiftCutoff] using ht

theorem exists_halfSpace_fractional_lift {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ∞)
    {f : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume)
    (hfin : boundaryDifferenceIntegral p.toReal f < ∞) :
    ∃ u : W1p (volume : Measure (WithLp 2 (ℝ × ℝ))) (normalHalfSpace (E := ℝ) 0) p,
      W1p.value u =ᵐ[(volume : Measure (WithLp 2 (ℝ × ℝ))).restrict
        (normalHalfSpace (E := ℝ) 0)]
        fun x => boundaryLiftCutoff x.fst * boundaryMollify f x.fst x.snd :=
  exists_halfSpace_boundaryMollify hp hpTop hmf hf hfin boundaryLiftCutoff.contDiff
    boundaryLiftCutoff.hasCompactSupport

#print axioms PLaplaceGenus.exists_halfSpace_fractional_lift

end PLaplaceGenus
