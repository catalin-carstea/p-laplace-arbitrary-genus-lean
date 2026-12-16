import WeakDerivativeFromCurrentSecant
import PlanarW2FromGradientComponents

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 4000000 in
/-- Once the regularized normal current and tangential gradient have
first Sobolev derivatives, an inverse-current estimate gives the H² jet
of the potential, up to a flat face when the readouts reach it. -/
theorem exists_Wkp_two_of_planar_current_secant
    {Ω : Opens E} (u : W1p Vol Ω 2) {R : E → ℝ} {G : E → Prop}
    (hR : MemLp R 2 ((Vol).restrict (Ω : Set E)))
    (hG : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), G x)
    (J Q : W1p Vol ⊤ 2) {A B : ℝ}
    (hQ : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), W1p.value Q x = W1p.gradient u x 1)
    (hsec : ∀ x ∈ Ω, G x → ∀ y ∈ Ω, G y →
      |W1p.gradient u y 0 - W1p.gradient u x 0| ≤
        A * |W1p.value J y - W1p.value J x| +
        B * |W1p.value Q y - W1p.value Q x| + ‖y - x‖ * |R x|) :
    ∃ w : Wkp Vol Ω 2 2, Wkp.firstOrder 1 w = u := by
  let a := fun x => W1p.gradient u x 0
  let L : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  have ha : MemLp a 2 ((Vol).restrict (Ω : Set E)) :=
    L.comp_memLp' (Lp.memLp (W1p.gradient u))
  have hdir (i : Fin 2) : ∃ D : Lp ℝ 2 ((Vol).restrict (Ω : Set E)),
      HasWeakLineDerivOn Vol Ω a D (e i) :=
    exists_weakLineDerivOn_of_current_secant ha hR hG J Q hsec (e.norm_eq_one i)
  choose d hd using hdir
  let D := fun x => d 0 x • innerSL ℝ (e 0) + d 1 x • innerSL ℝ (e 1)
  have hD : HasWeakFDerivOn Vol Ω a D := by
    have hloc : LocallyIntegrableOn a Ω Vol :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable (by norm_num))
    apply e.toBasis.hasWeakFDerivOn_of_forall hloc
    intro i
    have hread : (fun x => D x (e i)) = (d i : E → ℝ) := by
      funext x
      change d 0 x * inner ℝ (e 0) (e i) + d 1 x * inner ℝ (e 1) (e i) = d i x
      rw [e.inner_eq_ite, e.inner_eq_ite]
      fin_cases i <;> norm_num
    simpa only [OrthonormalBasis.coe_toBasis, hread] using hd i
  have hD₂ : MemLp D 2 ((Vol).restrict (Ω : Set E)) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (e 0))).comp_memLp' (Lp.memLp (d 0))).add
      ((ContinuousLinearMap.toSpanSingleton ℝ (innerSL ℝ (e 1))).comp_memLp' (Lp.memLp (d 1)))
  obtain ⟨w, hw, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn ha hD₂ hD
  let q := W1p.restrictL (le_top : Ω ≤ ⊤) Q
  refine exists_Wkp_two_of_planar_gradient_components u w q ?_
  filter_upwards [hw, W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) Q, hQ] with x hx hq hq'
  rw [hx, show W1p.value q x = W1p.value Q x from hq, hq']
  apply chartToNormalPlane.injective
  change chartToNormalPlane (chartToNormalPlane.symm (WithLp.toLp 2 (a x, W1p.gradient u x 1))) =
    chartToNormalPlane (W1p.gradient u x)
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Wkp_two_of_planar_current_secant
