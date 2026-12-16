import ConductivityEllipticity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation

open Set Matrix
open scoped ContDiff Matrix

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω} {s : Set E} {G : E → Mat₂}

theorem contDiffOn_det_two
    (hG : ∀ i j, ContDiffOn ℝ n (fun x => G x i j) s) :
    ContDiffOn ℝ n (fun x => (G x).det) s := by
  simp only [Matrix.det_fin_two]
  exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))

theorem contDiffOn_inv_two_entry
    (hG : ∀ i j, ContDiffOn ℝ n (fun x => G x i j) s)
    (hdet : ∀ x ∈ s, (G x).det ≠ 0) (i j : Fin 2) :
    ContDiffOn ℝ n (fun x => (G x)⁻¹ i j) s := by
  have hd := (contDiffOn_det_two hG).inv hdet
  have ha : ContDiffOn ℝ n (fun x => (G x).adjugate i j) s := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two] <;>
      first | exact hG _ _ | exact (hG _ _).neg
  refine (hd.mul ha).congr fun x _ => ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv]

/-- For a noncritical covector, every entry of the actual conductivity
has the regularity of the metric and covector entries. -/
theorem contDiffOn_conductivity_entry (p : ℝ) {v : E → Covector}
    (hG : ∀ i j, ContDiffOn ℝ n (fun x => G x i j) s)
    (hv : ∀ i, ContDiffOn ℝ n (fun x => v x i) s)
    (hpos : ∀ x ∈ s, (G x).PosDef) (hnc : ∀ x ∈ s, v x ≠ 0)
    (i j : Fin 2) : ContDiffOn ℝ n (fun x => conductivity p (G x) (v x) i j) s := by
  let q (x : E) := lengthSq (G x) (v x)
  let w (x : E) := (G x)⁻¹ *ᵥ v x
  have hpq (x : E) (hx : x ∈ s) : 0 < q x :=
    (hpos x hx).inv.dotProduct_mulVec_pos (hnc x hx)
  have hinv k l := contDiffOn_inv_two_entry hG (fun x hx => (hpos x hx).det_pos.ne') k l
  have hw (k : Fin 2) : ContDiffOn ℝ n (fun x => w x k) s := by
    simp only [w, Matrix.mulVec, dotProduct]
    exact ContDiffOn.sum (fun l _ => (hinv k l).mul (hv l))
  have hq : ContDiffOn ℝ n q s := by
    change ContDiffOn ℝ n (fun x => v x ⬝ᵥ w x) s
    simp only [dotProduct]
    exact ContDiffOn.sum (fun k _ => (hv k).mul (hw k))
  have hq₀ (x : E) (hx : x ∈ s) : q x ≠ 0 := (hpq x hx).ne'
  have hqS : ContDiffOn ℝ n (fun x => Real.sqrt (q x) ^ (p - 2)) s :=
    (hq.sqrt hq₀).rpow_const_of_ne (fun x hx => (Real.sqrt_pos.2 (hpq x hx)).ne')
  have hGd : ContDiffOn ℝ n (fun x => Real.sqrt (G x).det) s :=
    (contDiffOn_det_two hG).sqrt (fun x hx => (hpos x hx).det_pos.ne')
  have hfrac : ContDiffOn ℝ n (fun x => (p - 2) / q x) s := contDiffOn_const.div hq hq₀
  refine ((hGd.mul hqS).mul ((hinv i j).add (hfrac.mul ((hw i).mul (hw j))))).congr ?_
  intro x _
  simp [conductivity, q, w, Matrix.vecMulVec_apply, mul_add]

#print axioms contDiffOn_conductivity_entry

end PLaplaceGenus
