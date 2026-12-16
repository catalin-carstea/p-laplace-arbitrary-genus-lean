import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint Sobolev-chart jet sources use smooth evaluation of a
varying continuous multilinear map on varying arguments. -/
theorem contDiffOn_multilinear_eval {m : ℕ∞ω} {s : Set D} {n : ℕ}
    {A : D → E [×n]→L[ℝ] F} {v : D → Fin n → E}
    (hA : ContDiffOn ℝ m A s) (hv : ∀ i, ContDiffOn ℝ m (fun x => v x i) s) :
    ContDiffOn ℝ m (fun x => A x (v x)) s := by
  induction n with
  | zero =>
    let C := continuousMultilinearCurryFin0 ℝ E F
    have h := C.toContinuousLinearEquiv.contDiff.comp_contDiffOn hA
    convert h using 1
    funext x
    change A x (v x) = C (A x)
    rw [continuousMultilinearCurryFin0_apply, Subsingleton.elim (v x) 0]
  | succ n ih =>
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F
    have hC : ContDiff ℝ m (fun f : E [×(n + 1)]→L[ℝ] F => C f) := by
      exact ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := E [×(n + 1)]→L[ℝ] F)
        (F := E →L[ℝ] E [×n]→L[ℝ] F) (n := m) C.toContinuousLinearEquiv
    have h : ContDiffOn ℝ m (fun x => C (A x) (v x 0)) s :=
      (hC.comp_contDiffOn hA).clm_apply (hv 0)
    have hTail : ∀ i : Fin n, ContDiffOn ℝ m (fun x => Fin.tail (v x) i) s :=
      fun i => hv i.succ
    convert ih h hTail using 1
    funext x
    change A x (v x) = C (A x) (v x 0) (Fin.tail (v x))
    rw [show C (A x) (v x 0) (Fin.tail (v x)) = A x (Fin.cons (v x 0) (Fin.tail (v x))) from rfl,
      Fin.cons_self_tail]

#print axioms contDiffOn_multilinear_eval
end PLaplaceGenus.Wolff
