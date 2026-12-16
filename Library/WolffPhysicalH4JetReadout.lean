import WolffPhysicalClosedH4Jet
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
set_option maxHeartbeats 900000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem continuousOn_closedJetExtend_closure {Ω : Opens E} {f : closure (Ω : Set E) → ℝ}
    (hf : Continuous f) : ContinuousOn (closedJetExtend f) (closure (Ω : Set E)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert hf using 1
  funext x
  exact closedJetExtend_apply_of_mem f x

/-- The displacement on the closed patch reads the actual scaled weak
field in the open adapted patch. -/
theorem PhysicalClosedH4Jet.scaledDisplacement_ae {Ω V : Opens E} {h : ℝ}
    {u : ChartH Ω 4} (J : PhysicalClosedH4Jet V h u) :
    ∀ᵐ x ∂(volume : Measure E).restrict V, ∀ hx : x ∈ V,
      J.scaledDisplacement ⟨x, subset_closure hx⟩ =
        Wkp.value 4 u x • chartAxis 0 +
          ∑ j, (h * chartDirectionalRead 3 (chartAxis j) u x) • chartAxis j := by
  filter_upwards [J.value_ae, ae_all_iff.mpr J.scaledDerivative_ae] with x hv hd hx
  have hEq (f : closure (V : Set E) → ℝ) : closedJetExtend f x = f ⟨x, subset_closure hx⟩ :=
    closedJetExtend_apply_of_mem f ⟨x, subset_closure hx⟩
  simp only [hEq] at hv hd
  simp only [PhysicalClosedH4Jet.scaledDisplacement, hv, hd]

/-- The unscaled components of the closed jet are the classical
first derivatives in the physical chart's interior. -/
theorem PhysicalClosedH4Jet.hasFDerivAt_value {Ω V : Opens E} {h : ℝ}
    {u : ChartH Ω 4} (J : PhysicalClosedH4Jet V h u) (hV : V ≤ Ω) (hh : h ≠ 0)
    (x : E) (hx : x ∈ V) :
    HasFDerivAt (closedJetExtend J.value)
      (∑ j, (h⁻¹ * J.scaledDerivative j ⟨x, subset_closure hx⟩) • innerSL ℝ (chartAxis j)) x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let d (j : Fin 2) (x : E) := h⁻¹ * closedJetExtend (J.scaledDerivative j) x
  have hD (j : Fin 2) : ContinuousOn (d j) V := continuousOn_const.mul
    ((continuousOn_closedJetExtend_closure (J.continuous_scaledDerivative j)).mono subset_closure)
  have hC : ContinuousOn (closedJetExtend J.value) V :=
    (continuousOn_closedJetExtend_closure J.continuous_value).mono subset_closure
  have hμ := Measure.restrict_mono_set (volume : Measure E) hV
  have hWeak (j : Fin 2) : HasWeakLineDerivOn (volume : Measure E) V
      (closedJetExtend J.value) (d j) (chartAxis j) := by
    have hw := ((sobolevDirectionalL_weak 3 (chartAxis j) u).mono hV).congr_ae J.value_ae
    have hd : chartDirectionalRead 3 (chartAxis j) u =ᵐ[(volume : Measure E).restrict V] d j := by
      filter_upwards [J.scaledDerivative_ae j] with y hy
      change _ = h⁻¹ * closedJetExtend (J.scaledDerivative j) y
      rw [← hy, ← mul_assoc, inv_mul_cancel₀ hh, one_mul]
    exact hw.congr_ae_deriv (Filter.EventuallyEq.trans
      (ae_mono hμ (chartDirectionalL_value_ae 3 (chartAxis j) u)) hd)
  obtain ⟨hDC, hDF⟩ := contDiffOn_sum_innerSL_and_hasWeakFDerivOn
    (b := b) (fun j => contDiffOn_zero.2 (hD j))
    (hWeak 0).locallyIntegrableOn (fun j => hWeak j)
  have h := hDF.hasFDerivAt_of_continuousOn hC hDC.continuousOn hx
  simpa only [chartAxis, b, d,
    closedJetExtend_apply_of_mem _ (⟨x, subset_closure hx⟩ : closure (V : Set E))] using h

private theorem eqOn_closure_inter_of_ae {U V : Opens E}
    {f : closure (U : Set E) → ℝ} {g : closure (V : Set E) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (he : closedJetExtend f =ᵐ[(volume : Measure E).restrict ((U : Set E) ∩ V)] closedJetExtend g) :
    EqOn (closedJetExtend f) (closedJetExtend g) (closure ((U : Set E) ∩ V)) := by
  intro x hx
  have hU : closure ((U : Set E) ∩ V) ⊆ closure (U : Set E) := closure_mono inter_subset_left
  have hV : closure ((U : Set E) ∩ V) ⊆ closure (V : Set E) := closure_mono inter_subset_right
  have hfC := (continuousOn_closedJetExtend_closure hf).mono hU
  have hgC := (continuousOn_closedJetExtend_closure hg).mono hV
  have hInt := Measure.eqOn_open_of_ae_eq he (U.isOpen.inter V.isOpen)
    (hfC.mono subset_closure) (hgC.mono subset_closure)
  let := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hfC x hx).mono subset_closure) ((hgC x hx).mono subset_closure)
    (mem_of_superset self_mem_nhdsWithin hInt)

/-- Two closed patch jets from the same weak graph agree up to every
boundary point approached through their physical open overlap. -/
theorem PhysicalClosedH4Jet.agree_on_closure_overlap {Ω U V : Opens E} {h : ℝ}
    {u : ChartH Ω 4} (J : PhysicalClosedH4Jet U h u) (K : PhysicalClosedH4Jet V h u) :
    EqOn (closedJetExtend J.value) (closedJetExtend K.value) (closure ((U : Set E) ∩ V)) ∧
    ∀ j, EqOn (closedJetExtend (J.scaledDerivative j)) (closedJetExtend (K.scaledDerivative j))
      (closure ((U : Set E) ∩ V)) := by
  have hU := Measure.restrict_mono_set (volume : Measure E) (inter_subset_left :
    ((U : Set E) ∩ V) ⊆ U)
  have hV := Measure.restrict_mono_set (volume : Measure E) (inter_subset_right :
    ((U : Set E) ∩ V) ⊆ V)
  refine ⟨eqOn_closure_inter_of_ae J.continuous_value K.continuous_value ?_, fun j => ?_⟩
  · exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (ae_mono hU J.value_ae))
      (ae_mono hV K.value_ae)
  · exact eqOn_closure_inter_of_ae (J.continuous_scaledDerivative j)
      (K.continuous_scaledDerivative j) (Filter.EventuallyEq.trans
        (Filter.EventuallyEq.symm (ae_mono hU (J.scaledDerivative_ae j)))
        (ae_mono hV (K.scaledDerivative_ae j)))

#print axioms PhysicalClosedH4Jet.scaledDisplacement_ae
#print axioms PhysicalClosedH4Jet.hasFDerivAt_value
#print axioms PhysicalClosedH4Jet.agree_on_closure_overlap
end PLaplaceGenus.Wolff
