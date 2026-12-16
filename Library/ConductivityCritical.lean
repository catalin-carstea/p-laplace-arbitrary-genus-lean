import ConductivityContinuity
import ConductivityEllipticity
import BregmanUpperBound

noncomputable section
namespace PLaplaceGenus

/-- At the zero covector the formula vanishes whenever the exponent differs
from two. For subquadratic problems this value is used with a separate
zero-gradient constraint. -/
theorem conductivity_zero_of_exponent_ne_two {p : ℝ} (hp : p ≠ 2) (G : Mat₂) :
    conductivity p G 0 = 0 := by
  simp [conductivity, lengthSq, Real.zero_rpow (sub_ne_zero.mpr hp)]
open Matrix

theorem conductivity_zero_of_superquadratic {p : ℝ} (hp : 2 < p) (G : Mat₂) :
    conductivity p G 0 = 0 := by
  have hp' : p - 2 ≠ 0 := by linarith
  simp [conductivity, lengthSq, Real.zero_rpow hp']

theorem conductivity_posDef_or_zero {p : ℝ} (hp : 2 < p) {G : Mat₂}
    (hG : G.PosDef) (v : Covector) :
    (conductivity p G v).PosDef ∨ conductivity p G v = 0 := by
  by_cases hv : v = 0
  · right; subst v; exact conductivity_zero_of_superquadratic hp G
  · left; exact conductivity_posDef (by linarith) hG hv

theorem conductivity_entry_bound {p : ℝ} (hp : 2 < p) {G : Mat₂}
    (hG : G.PosDef) (v : Covector) (i j : Fin 2) :
    |conductivity p G v i j| ≤
      (Real.sqrt G.det * Real.sqrt (lengthSq G v) ^ (p - 2)) *
        ((p - 1) * (lengthSq G (Pi.single i 1) + lengthSq G (Pi.single j 1)) / 2) := by
  by_cases hv : v = 0
  · subst v
    simp [conductivity_zero_of_superquadratic hp, lengthSq, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
  · let C := conductivity p G v
    let e : Fin 2 → Covector := fun k => Pi.single k 1
    have hC := (conductivity_posDef (by linarith : 1 < p) hG hv).posSemidef
    have hsym : C j i = C i j := by
      have h := congrArg (fun M : Mat₂ => M i j) hC.isHermitian.eq
      simpa [C] using h
    have hplus := hC.dotProduct_mulVec_nonneg (e i + e j)
    have hminus := hC.dotProduct_mulVec_nonneg (e i - e j)
    have hupperi := conductivity_upper p hG hv (e i)
    have hupperj := conductivity_upper p hG hv (e j)
    rw [max_eq_right (by linarith : (1 : ℝ) ≤ p - 1)] at hupperi hupperj
    have he (a b : Fin 2) : e a ⬝ᵥ C *ᵥ e b = C a b := by
      fin_cases a <;> fin_cases b <;> simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    change 0 ≤ (e i + e j) ⬝ᵥ C *ᵥ (e i + e j) at hplus
    change 0 ≤ (e i - e j) ⬝ᵥ C *ᵥ (e i - e j) at hminus
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, he] at hplus hminus
    rw [hsym] at hplus hminus
    change (e i ⬝ᵥ C *ᵥ e i) ≤ _ at hupperi
    change (e j ⬝ᵥ C *ᵥ e j) ≤ _ at hupperj
    rw [he] at hupperi hupperj
    apply abs_le.mpr
    constructor <;> dsimp [C, e] at * <;> nlinarith

/-- The inverse-metric squared length is continuous in the metric and covector
at each positive-definite metric. -/
theorem continuousAt_lengthSq (G : Mat₂) (hG : G.PosDef) (v : Covector) :
    ContinuousAt (fun z : Mat₂ × Covector => lengthSq z.1 z.2) (G, v) := by
  have hinvBase : ContinuousAt Inv.inv G := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hG.det_pos.ne'
  let x : Mat₂ × Covector := (G, v)
  have hfst : ContinuousAt (Prod.fst : Mat₂ × Covector → Mat₂) x :=
    continuous_fst.continuousAt
  have hsnd : ContinuousAt (Prod.snd : Mat₂ × Covector → Covector) x :=
    continuous_snd.continuousAt
  have hinv : ContinuousAt (fun z : Mat₂ × Covector => z.1⁻¹) x := hinvBase.comp hfst
  have hmulVec : Continuous (fun z : Mat₂ × Covector => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hdot : Continuous (fun z : Covector × Covector => z.1 ⬝ᵥ z.2) :=
    continuous_fst.dotProduct continuous_snd
  have hw : ContinuousAt (fun z : Mat₂ × Covector => z.1⁻¹ *ᵥ z.2) x :=
    ContinuousAt.comp (f := fun z : Mat₂ × Covector => (z.1⁻¹, z.2))
      (g := fun z : Mat₂ × Covector => z.1 *ᵥ z.2) hmulVec.continuousAt (hinv.prodMk hsnd)
  exact ContinuousAt.comp (f := fun z : Mat₂ × Covector => (z.2, z.1⁻¹ *ᵥ z.2))
    (g := fun z : Covector × Covector => z.1 ⬝ᵥ z.2) hdot.continuousAt (hsnd.prodMk hw)

theorem continuousOn_conductivity_superquadratic {X : Type*} [TopologicalSpace X]
    {s : Set X} {p : ℝ} (hp : 2 < p) {G : X → Mat₂} {v : X → Covector}
    (hGc : ContinuousOn G s) (hvc : ContinuousOn v s)
    (hG : ∀ x ∈ s, (G x).PosDef) :
    ContinuousOn (fun x => conductivity p (G x) (v x)) s := by
  intro x hx
  by_cases hv : v x = 0
  · have hq (w : X → Covector) (hw : ContinuousWithinAt w s x) :
        ContinuousWithinAt (fun y => lengthSq (G y) (w y)) s x :=
      (continuousAt_lengthSq (G x) (hG x hx) (w x)).comp_continuousWithinAt (f := fun y => (G y, w y))
        ((hGc x hx).prodMk hw)
    have hdet : ContinuousWithinAt (fun y => Real.sqrt (G y).det) s x :=
      (Real.continuous_sqrt.comp continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hGc x hx)
    have hpow : ContinuousWithinAt (fun y => Real.sqrt (lengthSq (G y) (v y)) ^ (p - 2)) s x :=
      (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt (hq v (hvc x hx))).rpow_const
        (Or.inr (by linarith))
    change ContinuousWithinAt (fun y : X => (conductivity p (G y) (v y) : Fin 2 → Fin 2 → ℝ)) s x
    apply (continuousWithinAt_pi (ι := Fin 2) (X := fun _ => Fin 2 → ℝ)).2
    intro i
    apply (continuousWithinAt_pi (ι := Fin 2) (X := fun _ => ℝ)).2
    intro j
    have hb : ContinuousWithinAt (fun y =>
        (Real.sqrt (G y).det * Real.sqrt (lengthSq (G y) (v y)) ^ (p - 2)) *
        ((p - 1) * (lengthSq (G y) (Pi.single i 1) + lengthSq (G y) (Pi.single j 1)) / 2)) s x :=
      (hdet.mul hpow).mul ((continuousWithinAt_const.mul
        ((hq _ continuousWithinAt_const).add (hq _ continuousWithinAt_const))).div_const 2)
    have hb0 : (Real.sqrt (G x).det * Real.sqrt (lengthSq (G x) (v x)) ^ (p - 2)) *
        ((p - 1) * (lengthSq (G x) (Pi.single i 1) + lengthSq (G x) (Pi.single j 1)) / 2) = 0 := by
      simp [hv, lengthSq, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    have ht : Filter.Tendsto (fun y =>
        (Real.sqrt (G y).det * Real.sqrt (lengthSq (G y) (v y)) ^ (p - 2)) *
        ((p - 1) * (lengthSq (G y) (Pi.single i 1) + lengthSq (G y) (Pi.single j 1)) / 2))
        (nhdsWithin x s) (nhds 0) := by simpa only [ContinuousWithinAt, hb0] using hb
    have he : ∀ᶠ y in nhdsWithin x s, ‖conductivity p (G y) (v y) i j‖ ≤
        (Real.sqrt (G y).det * Real.sqrt (lengthSq (G y) (v y)) ^ (p - 2)) *
        ((p - 1) * (lengthSq (G y) (Pi.single i 1) + lengthSq (G y) (Pi.single j 1)) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      simpa [Real.norm_eq_abs] using conductivity_entry_bound hp (hG y hy) (v y) i j
    have hr := squeeze_zero_norm' he ht
    simpa only [ContinuousWithinAt, hv, conductivity_zero_of_superquadratic hp, Matrix.zero_apply] using hr
  · exact (continuousAt_conductivity p (hG x hx) hv).comp_continuousWithinAt (f := fun y => (G y, v y))
      ((hGc x hx).prodMk (hvc x hx))

#print axioms continuousOn_conductivity_superquadratic
#print axioms conductivity_entry_bound
#print axioms conductivity_zero_of_superquadratic
#print axioms conductivity_posDef_or_zero
end PLaplaceGenus
