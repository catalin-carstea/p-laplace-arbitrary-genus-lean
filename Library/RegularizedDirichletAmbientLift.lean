import RegularizedFactoredDirichletWeak
import TauCeti.Analysis.Sobolev.W1p.Extension

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal Distributions

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U H : Opens E}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3000000 in
/-- Extend only the homogeneous correction to an ambient chart. The
original weak equation holds on every smaller test domain, while the
same ambient smooth lift continues to specify the face trace. -/
theorem ambient_regularized_dirichlet_lift (hU : U ≤ H)
    (u : W1p μ U 2) (lift : W1p μ H 2)
    (hz : u - W1p.restrictL hU lift ∈ w1p0Submodule μ U 2)
    {s ε δ : ℝ} (A : E → E →L[ℝ] E)
    (hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (regularizedFactoredFlux s ε δ (A x) (W1p.gradient u x)) ∂μ = 0) :
    let z : W1p0 μ U 2 := ⟨u - W1p.restrictL hU lift, hz⟩
    let v := (W1p0.extendByZeroL hU z : W1p μ H 2) + lift
    W1p.restrictL hU v = u ∧ v - lift ∈ w1p0Submodule μ H 2 ∧
      ∀ {W : Opens E}, W ≤ U → ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux s ε δ (A x) (W1p.gradient v x)) ∂μ = 0 := by
  intro z v
  let zH := W1p0.extendByZeroL hU z
  have hR : W1p.restrictL hU v = u := by
    change W1p.restrictL hU ((zH : W1p μ H 2) + lift) = u
    rw [map_add, W1p0.restrictL_extendByZeroL]
    change u - W1p.restrictL hU lift + W1p.restrictL hU lift = u
    exact sub_add_cancel _ _
  refine ⟨hR, ?_, ?_⟩
  · change (zH : W1p μ H 2) + lift - lift ∈ _
    rw [add_sub_cancel_right]
    exact zH.property
  · intro W hW φ
    let Φ : 𝓓(U, ℝ) := TestFunction.monoCLM ℝ φ
    have hΦ : (Φ : E → ℝ) = φ := by simp [Φ, TestFunction.monoCLM_apply, hW]
    have he := hweak Φ
    rw [hΦ] at he
    let f x := fderiv ℝ (φ : E → ℝ) x
      (regularizedFactoredFlux s ε δ (A x) (W1p.gradient u x))
    have hφ₀ (x : E) (hx : x ∉ (W : Set E)) : f x = 0 := by
      dsimp only [f]
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]
    have hEq : (∫ x, f x ∂μ.restrict (W : Set E)) = ∫ x, f x ∂μ.restrict (U : Set E) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hφ₀,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hφ₀ x
          (fun hxW => hx (hW hxW)))]
    have hg := W1p.gradient_restrictL_ae hU v
    rw [hR] at hg
    have hgW := ae_restrict_of_ae_restrict_of_subset hW hg
    have hEqW : (∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux s ε δ (A x) (W1p.gradient v x)) ∂μ) =
        ∫ x in (W : Set E), f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hgW] with x hx
      dsimp only [f]
      rw [hx]
    exact hEqW.trans (hEq.trans he)

end PLaplaceGenus

#print axioms PLaplaceGenus.ambient_regularized_dirichlet_lift
