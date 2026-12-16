import MetricSupport.Reconstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Instances.Matrix

noncomputable section

namespace PLaplaceGenus

open Matrix

/-- Conductivity depends continuously on the metric and the covector at every
positive-definite metric and nonzero covector. -/
theorem continuousAt_conductivity (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) :
    ContinuousAt (fun z : Mat₂ × Covector => conductivity p z.1 z.2) (G, v) := by
  have hinvBase : ContinuousAt Inv.inv G := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hG.det_pos.ne'
  let x : Mat₂ × Covector := (G, v)
  have hfst : ContinuousAt (Prod.fst : Mat₂ × Covector → Mat₂) x :=
    continuous_fst.continuousAt
  have hsnd : ContinuousAt (Prod.snd : Mat₂ × Covector → Covector) x :=
    continuous_snd.continuousAt
  have hinv : ContinuousAt (fun z : Mat₂ × Covector => z.1⁻¹) x :=
    hinvBase.comp hfst
  have hmulVec : Continuous (fun z : Mat₂ × Covector => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hdotProduct : Continuous (fun z : Covector × Covector => z.1 ⬝ᵥ z.2) :=
    continuous_fst.dotProduct continuous_snd
  have hpair : ContinuousAt (fun z : Mat₂ × Covector => (z.1⁻¹, z.2)) x :=
    hinv.prodMk hsnd
  have hw : ContinuousAt (fun z : Mat₂ × Covector => z.1⁻¹ *ᵥ z.2) x :=
    ContinuousAt.comp (f := fun z : Mat₂ × Covector => (z.1⁻¹, z.2))
      (g := fun z : Mat₂ × Covector => z.1 *ᵥ z.2) hmulVec.continuousAt hpair
  have hpair' : ContinuousAt (fun z : Mat₂ × Covector => (z.2, z.1⁻¹ *ᵥ z.2)) x :=
    hsnd.prodMk hw
  have hq : ContinuousAt (fun z : Mat₂ × Covector => lengthSq z.1 z.2) x :=
    ContinuousAt.comp (f := fun z : Mat₂ × Covector => (z.2, z.1⁻¹ *ᵥ z.2))
      (g := fun z : Covector × Covector => z.1 ⬝ᵥ z.2) hdotProduct.continuousAt hpair'
  have hq_pos : 0 < lengthSq G v := by
    simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv
  have hwouter : Continuous (fun w : Covector => vecMulVec w w) :=
    continuous_matrix fun i j => (continuous_apply i).mul (continuous_apply j)
  have hsqrt : ContinuousAt (fun z : Mat₂ × Covector => Real.sqrt (lengthSq z.1 z.2))
      (G, v) := Real.continuous_sqrt.continuousAt.comp hq
  have hdet : Continuous (fun z : Mat₂ × Covector => Real.sqrt z.1.det) :=
    Real.continuous_sqrt.comp continuous_fst.matrix_det
  have hscale : ContinuousAt
      (fun z : Mat₂ × Covector => Real.sqrt z.1.det * Real.sqrt (lengthSq z.1 z.2) ^ (p - 2)) x :=
    hdet.continuousAt.mul (hsqrt.rpow_const (Or.inl (Real.sqrt_pos.2 hq_pos).ne'))
  have hquot : ContinuousAt (fun z : Mat₂ × Covector => (p - 2) / lengthSq z.1 z.2) x :=
    continuousAt_const.div hq hq_pos.ne'
  have houter : ContinuousAt (fun z : Mat₂ × Covector =>
      vecMulVec (z.1⁻¹ *ᵥ z.2) (z.1⁻¹ *ᵥ z.2)) x :=
    hwouter.continuousAt.comp hw
  unfold conductivity
  exact hscale.smul (hinv.add (hquot.smul houter))

/-- The pointwise conductivity field is continuous wherever the input data are
continuous and the metric and covector satisfy the stated nondegeneracy conditions. -/
theorem continuousOn_conductivity_comp {X : Type*} [TopologicalSpace X] {s : Set X}
    (p : ℝ) {G : X → Mat₂} {v : X → Covector}
    (hGc : ContinuousOn G s) (hvc : ContinuousOn v s)
    (hG : ∀ x ∈ s, (G x).PosDef) (hv : ∀ x ∈ s, v x ≠ 0) :
    ContinuousOn (fun x => conductivity p (G x) (v x)) s := by
  intro x hx
  exact (continuousAt_conductivity p (hG x hx) (hv x hx)).comp_continuousWithinAt (f := fun y => (G y, v y))
    ((hGc x hx).prodMk (hvc x hx))

end PLaplaceGenus
