import TauCeti.Analysis.Sobolev.Wkp.Classical
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Gradient
namespace PLaplaceGenus
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- Build the canonical second-order Sobolev graph from a smooth value, a smooth
classical gradient, and an Lᵖ Hessian field, requiring no boundary behavior. -/
theorem exists_H2_graph_of_smooth_fields {f : E → ℝ} {g : E → E} {H : E → E →L[ℝ] E}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hfg : ∀ x ∈ Omega, gradient f x = g x)
    (hgH : ∀ x ∈ Omega, fderiv ℝ g x = H x)
    (hfm : MemLp f p (mu.restrict Omega)) (hgm : MemLp g p (mu.restrict Omega))
    (hHm : MemLp H p (mu.restrict Omega)) :
    ∃ u : Wkp mu Omega p 2, Wkp.value 2 u =ᵐ[mu.restrict Omega] f ∧
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) =ᵐ[mu.restrict Omega] g ∧
      Wkp.iteratedGradient 1 u =ᵐ[mu.restrict Omega] H := by
  have hgrad : MemLp (gradient f) p (mu.restrict Omega) :=
    hgm.ae_eq (ae_restrict_mem Omega.isOpen.measurableSet |>.mono fun x hx => (hfg x hx).symm)
  obtain ⟨v, hv, hvg⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (hf.of_le (by simp)).contDiffOn hfm hgrad
  let v1 : Wkp mu Omega p 1 := v
  have hvgrad : Wkp.iteratedGradient 0 v1 =ᵐ[mu.restrict Omega] g :=
    hvg.trans (ae_restrict_mem Omega.isOpen.measurableSet |>.mono fun x hx => hfg x hx)
  have hweak := (hg.of_le (by simp) : ContDiff ℝ 1 g).contDiffOn.hasWeakFDerivOn_fderiv
    (μ := mu) (Ω := Omega)
  have hd : (fderiv ℝ g) =ᵐ[mu.restrict Omega] H :=
    ae_restrict_mem Omega.isOpen.measurableSet |>.mono fun x hx => hgH x hx
  have hw : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient 0 v1) (hHm.toLp H) :=
    (hweak.congr_ae hvgrad.symm).congr_ae_deriv (hd.trans hHm.coeFn_toLp.symm)
  refine ⟨Wkp.mk 0 v1 (hHm.toLp H) hw, ?_, ?_, ?_⟩
  · change Wkp.value (0 + 2) (Wkp.mk 0 v1 (hHm.toLp H) hw) =ᵐ[mu.restrict Omega] f
    rw [Wkp.value_mk, Wkp.value_one]
    exact hv
  · change Wkp.iteratedGradient 0 (Wkp.lowerOrder (0 + 1) (Wkp.mk 0 v1 (hHm.toLp H) hw)) =ᵐ[mu.restrict Omega] g
    rw [Wkp.lowerOrder_mk]
    exact hvgrad
  · change Wkp.iteratedGradient (0 + 1) (Wkp.mk 0 v1 (hHm.toLp H) hw) =ᵐ[mu.restrict Omega] H
    rw [Wkp.iteratedGradient_mk]
    exact hHm.coeFn_toLp

#print axioms exists_H2_graph_of_smooth_fields
end PLaplaceGenus
