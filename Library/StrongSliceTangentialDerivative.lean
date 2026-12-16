import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Function.Holder

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology ContDiff Distributions

noncomputable section

namespace PLaplaceGenus

/-- The tangential derivative identity survives strong convergence in a
Sobolev trace slice argument. The functions themselves need only converge in
Lᵖ, with a separate strong limit of their tangential derivatives. -/
theorem hasWeakLineDerivOn_of_tendsto_Lp_slices {I : Type*} {l : Filter I} [l.NeBot]
    {O : Opens ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p]
    {F G : I → Lp ℝ p (volume : Measure ℝ)} {f g : Lp ℝ p (volume : Measure ℝ)}
    (hF : Tendsto F l (𝓝 f)) (hG : Tendsto G l (𝓝 g))
    (h : ∀ᶠ i in l, HasWeakLineDerivOn (volume : Measure ℝ) O (F i : ℝ → ℝ) (G i : ℝ → ℝ) 1) :
    HasWeakLineDerivOn (volume : Measure ℝ) O (f : ℝ → ℝ) (g : ℝ → ℝ) 1 := by
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    ((Lp.memLp f).locallyIntegrable hp).locallyIntegrableOn O,
    ((Lp.memLp g).locallyIntegrable hp).locallyIntegrableOn O, ?_⟩
  intro φ
  let v := (φ : ℝ → ℝ)
  let d := fun x => lineDeriv ℝ v x 1
  have hφ₁ : ContDiff ℝ 1 v := φ.contDiff.of_le (by simp)
  have hdEq : d = fun x => fderiv ℝ v x 1 := by
    funext x
    exact HasLineDerivAt.lineDeriv ((hφ₁.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (1 : ℝ))
  have hvLp : MemLp v q (volume : Measure ℝ) := φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hdLp : MemLp d q (volume : Measure ℝ) := by
    rw [hdEq]
    exact ((hφ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).comp_left ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).map_zero))
  let L := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℝ) q p (hdLp.toLp d)
  let R := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℝ) q p (hvLp.toLp v)
  have hL (a : Lp ℝ p (volume : Measure ℝ)) : L a = ∫ y, d y • a y := by
    dsimp only [L]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hdLp.coeFn_toLp] with x hx
    rw [hx]
    rfl
  have hR (a : Lp ℝ p (volume : Measure ℝ)) : R a = ∫ y, v y • a y := by
    dsimp only [R]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hvLp.coeFn_toLp] with x hx
    rw [hx]
    rfl
  have hEq : (fun i => L (F i)) =ᶠ[l] fun i => -R (G i) := by
    filter_upwards [h] with i hi
    rw [hL, hR]
    exact hi.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hLF := (L.continuous.tendsto f).comp hF
  have hRG := ((R.continuous.tendsto g).comp hG).neg
  have he := tendsto_nhds_unique_of_eventuallyEq hLF hRG hEq
  rw [hL, hR] at he
  exact he

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakLineDerivOn_of_tendsto_Lp_slices
