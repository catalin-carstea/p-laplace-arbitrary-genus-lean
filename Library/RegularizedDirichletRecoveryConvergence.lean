import RegularizedEnergyComparisonLp
import TauRegularizedMinimizingSequenceConvergence
import DirichletLowerExponent
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 7500000 in
/-- The actual solutions of the doubled regularizations with converging
smooth recovery lifts converge strongly to the original Dirichlet
potential in W¹,p. Positive viscosity can be chosen by a diagonal cost
bound on the recovery lifts alone. -/
theorem tendsto_regularizedFactored_dirichlet_recovery
    {Ω : Opens E} [IsFiniteMeasure ((Vol).restrict (Ω : Set E))]
    {c : E} {R : ℝ≥0} (hΩ : (Ω : Set E) ⊆ Metric.ball c (R : ℝ))
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (hpq : ENNReal.ofReal p ≤ 2)
    (A : E → E →L[ℝ] E) (M N : ℝ≥0)
    (hA : AEStronglyMeasurable A ((Vol).restrict (Ω : Set E)))
    (hM : ∀ x, ‖A x‖ ≤ M)
    (hN : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ∀ v : E, ‖v‖ ≤ (N : ℝ) * ‖A x v‖)
    (u : W1p Vol Ω (ENNReal.ofReal p))
    (lift v : ℕ → W1p Vol Ω 2)
    (hLift : Tendsto (fun n => W1p.ofExponentLEL hpq (lift n)) atTop (𝓝 u))
    (hz : ∀ n, v n - lift n ∈ w1p0Submodule Vol Ω 2)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hεlim : Tendsto ε atTop (𝓝 0))
    (hδCost : Tendsto (fun n => δ n * ‖W1p.gradient (lift n)‖ ^ 2) atTop (𝓝 0))
    (hMin : ∀ n, (∫ x in (Ω : Set E),
        regularizedFactoredEnergy (p / 2 - 1) (ε n) (δ n) (A x) (W1p.gradient (v n) x)) ≤
      ∫ x in (Ω : Set E),
        regularizedFactoredEnergy (p / 2 - 1) (ε n) (δ n) (A x) (W1p.gradient (lift n) x))
    (hOriginal : let T := lpFieldMap A hA M (Eventually.of_forall hM)
      ∀ z : W1p Vol Ω (ENNReal.ofReal p), z ∈ w1p0Submodule Vol Ω (ENNReal.ofReal p) →
        ‖T (W1p.gradient u)‖ ≤ ‖T (W1p.gradient (u + z))‖) :
    Tendsto (fun n => W1p.ofExponentLEL hpq (v n)) atTop (𝓝 u) := by
  let P := ENNReal.ofReal p
  let ν := (Vol).restrict (Ω : Set E)
  let Fb := W1p Vol Ω P
  let T := lpFieldMap (p := P) A hA M (Eventually.of_forall hM)
  let G : Fb →L[ℝ] Lp E P ν := W1p.gradientL
  let L := T.comp G
  let F := W1p.ofExponentLEL (mu := Vol) (Omega := Ω) hpq
  let t := fun n => F (v n)
  let b := fun n => F (lift n)
  let z := fun n => t n - b n
  let e := fun n => u - b n
  let y := fun n => L (t n)
  let x := L u
  let r := fun n => L (b n)
  let d := fun n => L (e n)
  have hz' (n : ℕ) : z n ∈ w1p0Submodule Vol Ω P := by
    simpa only [F, t, b, z, map_sub] using W1p.ofExponentLEL_mem_w1p0Submodule hpq (hz n)
  have hd₀ : Tendsto e atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := u)).sub hLift
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [Function.comp_def, map_zero] using L.continuous.continuousAt.tendsto.comp hd₀
  have hr : Tendsto r atTop (𝓝 x) := L.continuous.continuousAt.tendsto.comp hLift
  have hShift (n : ℕ) : y n + d n = L (u + z n) := by
    change L (t n) + L (u - b n) = L (u + (t n - b n))
    rw [← map_add, show t n + (u - b n) = u + (t n - b n) by abel]
  have hLower (n : ℕ) : ‖x‖ ≤ ‖y n + d n‖ := by
    rw [hShift]
    exact hOriginal (z n) (hz' n)
  have hMid (n : ℕ) : ‖x‖ ≤ ‖(1 / 2 : ℝ) • ((y n + d n) + x)‖ := by
    rw [hShift]
    change ‖x‖ ≤ ‖(1 / 2 : ℝ) • (L (u + z n) + L u)‖
    rw [← map_add, ← map_smul, show (1 / 2 : ℝ) • (u + z n + u) = u + (1 / 2 : ℝ) • z n by module]
    exact hOriginal _ ((w1p0Submodule Vol Ω P).smul_mem _ (hz' n))
  let V := (volume (Ω : Set E)).toReal
  let err n := V * ε n ^ (p / 2) + (p / 2) * (δ n * ‖W1p.gradient (lift n)‖ ^ 2)
  have hComp (n : ℕ) : ‖y n‖ ^ p ≤ ‖r n‖ ^ p + err n := by
    have h := regularizedFactoredEnergy_weighted_p_comparison hp hp₂ (hε n) (hδ n) A M hA hM
      (v n) (lift n) (hMin n)
    refine h.trans_eq ?_
    change ‖r n‖ ^ p + V * ε n ^ (p / 2) +
      p * δ n / 2 * ‖W1p.gradient (lift n)‖ ^ 2 = _
    dsimp only [err]
    ring
  have hPow : Tendsto (fun n => ε n ^ (p / 2)) atTop (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t ^ (p / 2)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by linarith))
    have h := hc.continuousAt.tendsto.comp hεlim
    simpa only [Function.comp_def, id_eq, Real.zero_rpow (show p / 2 ≠ 0 by linarith)] using h
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hPow.const_mul V).add (hδCost.const_mul (p / 2))
  have hP₁ : 1 < P := by
    dsimp [P]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < p)).2 hp
  let : UniformConvexSpace (Lp E P ν) := Lp.uniformConvexSpace hP₁ ENNReal.ofReal_ne_top
  have hY := tendsto_of_regularized_minimizing_comparison (show 0 < p by linarith) hr hd hErr hComp hLower hMid
  have hyD : Tendsto (fun n => L (u + z n)) atTop (𝓝 x) := by
    have he : (fun n => y n + d n) = fun n => L (u + z n) := funext hShift
    have hb := hY.add hd
    rw [add_zero, he] at hb
    exact hb
  have hLz : Tendsto (fun n => L (z n)) atTop (𝓝 0) := by
    have h := hyD.sub_const (L u)
    have he : (fun n => L (u + z n) - L u) = fun n => L (z n) := by
      funext n
      rw [map_add, add_comm (L u), add_sub_cancel_right]
    change Tendsto (fun n => L (u + z n) - L u) atTop (𝓝 (L u - L u)) at h
    rwa [he, sub_self] at h
  let K : ℝ := 2 * R + 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hPoincare (n : ℕ) : ‖z n‖ ≤ K * ‖G (z n)‖ := by
    have hv := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hΩ (hz' n)
    have hn := W1p.norm_le_norm_value_add_norm_gradient (z n)
    change ‖z n‖ ≤ K * ‖W1p.gradient (z n)‖
    dsimp only [K]
    nlinarith only [hv, hn]
  have hOp (n : ℕ) : ‖G (z n)‖ ≤ (N : ℝ) * ‖L (z n)‖ :=
    norm_le_lpFieldMap_norm A hA M (Eventually.of_forall hM) (G (z n)) N hN
  have hZ : Tendsto z atTop (𝓝 0) := by
    have h := (hLz.norm.const_mul ((N : ℝ) * K))
    have h' : Tendsto (fun n => (N : ℝ) * K * ‖L (z n)‖) atTop (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using h
    apply squeeze_zero_norm' _ h'
    exact Eventually.of_forall fun n => (hPoincare n).trans
      ((mul_le_mul_of_nonneg_left (hOp n) hK).trans_eq (by ring))
  have hFinal := hLift.add hZ
  have hEq : (fun n => b n + z n) = t := by
    funext n
    change b n + (t n - b n) = t n
    abel
  change Tendsto (fun n => b n + z n) atTop (𝓝 (u + 0)) at hFinal
  rwa [hEq, add_zero] at hFinal

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_regularizedFactored_dirichlet_recovery
