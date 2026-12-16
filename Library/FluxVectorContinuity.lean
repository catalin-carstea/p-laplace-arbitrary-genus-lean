import FluxFrechet
import MetricSupport.FluxBound
import Mathlib.Topology.Instances.Matrix

open Filter Matrix Set
open scoped Topology

namespace PLaplaceGenus

/-- The coordinate flux is continuous on positive metric fields, including at
a zero differential for exponents (p>1). -/
theorem continuousOn_fluxVector_of_gt_one {X : Type*} [TopologicalSpace X]
    {S : Set X} {p : ℝ} (hp : 1 < p) {G : X → Mat₂} {v : X → Covector}
    (hGc : ContinuousOn G S) (hvc : ContinuousOn v S)
    (hG : ∀ x ∈ S, (G x).PosDef) :
    ContinuousOn (fun x => fluxVector p (G x) (v x)) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hGc hvc ⊢
  let g : S → Mat₂ := fun x => G x
  let a : S → Covector := fun x => v x
  change Continuous g at hGc
  change Continuous a at hvc
  change Continuous (fun x : S => fluxVector p (g x) (a x))
  have hpos (x : S) : (g x).PosDef := hG x x.2
  have hInv : Continuous (fun x : S => (g x)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hAt : ContinuousAt Inv.inv (g x) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hpos x).det_pos.ne'
    exact hAt.comp hGc.continuousAt
  have hVec := hInv.matrix_mulVec hvc
  have hS : Continuous (fun x : S => lengthSq (g x) (a x)) := hvc.dotProduct hVec
  have hD := Real.continuous_sqrt.comp hGc.matrix_det
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hz : a x = 0
  · rw [ContinuousAt, show fluxVector p (g x) (a x) = 0 by simp [hz, fluxVector]]
    apply tendsto_pi_nhds.mpr
    intro i
    let b : Covector := Pi.single i 1
    have hBi : Continuous (fun y : S => lengthSq (g y) b) := continuous_const.dotProduct
      (hInv.matrix_mulVec continuous_const)
    have hbound : Continuous (fun y : S => Real.sqrt (g y).det *
        Real.sqrt (lengthSq (g y) (a y)) ^ (p - 1) * Real.sqrt (lengthSq (g y) b)) :=
      (hD.mul ((Real.continuous_sqrt.comp hS).rpow_const fun _ => Or.inr (sub_nonneg.mpr hp.le))).mul
        (Real.continuous_sqrt.comp hBi)
    have ht : Tendsto (fun y : S => Real.sqrt (g y).det *
        Real.sqrt (lengthSq (g y) (a y)) ^ (p - 1) * Real.sqrt (lengthSq (g y) b)) (𝓝 x) (𝓝 0) := by
      simpa [ContinuousAt, hz, lengthSq, Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
        hbound.continuousAt (x := x)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun y => norm_nonneg _) (fun y => ?_) ht
    have hsingle : b ⬝ᵥ fluxVector p (g y) (a y) = fluxVector p (g y) (a y) i := by simp [b]
    simpa only [Real.norm_eq_abs, ← hsingle, dotProduct_fluxVector] using
      abs_fluxPair_le hp (hpos y) (a y) b
  · have hq : 0 < lengthSq (g x) (a x) := (hpos x).inv.dotProduct_mulVec_pos hz
    have hpow := hS.continuousAt.rpow_const (p := (p - 2) / 2) (Or.inl hq.ne')
    exact (hD.continuousAt.mul hpow).smul hVec.continuousAt

end PLaplaceGenus

#print axioms PLaplaceGenus.continuousOn_fluxVector_of_gt_one
