import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Function
open scoped ContDiff

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The boundary initial-value map for a transverse flow has an invertible
ambient derivative. This is the linear step of the collar inverse. -/
theorem boundaryFlow_hasFDerivAt_equiv {Φ : E × ℝ → ℝ × E} {p : E} {b : ℝ × E}
    (hΦ : DifferentiableAt ℝ Φ (p, 0)) (hzero : ∀ x, Φ (x, 0) = (0, x))
    (ht : HasDerivAt (fun t ↦ Φ (p, t)) b 0) (hb : b.1 ≠ 0) :
    ∃ A : (E × ℝ) ≃L[ℝ] (ℝ × E),
      HasFDerivAt Φ A.toContinuousLinearMap (p, 0) ∧
      ∀ x : E × ℝ, A x = (0, x.1) + x.2 • b := by
  let L := fderiv ℝ Φ (p, 0)
  have hL : HasFDerivAt Φ L (p, 0) := hΦ.hasFDerivAt
  have hspace (u : E) : L (u, 0) = (0, u) := by
    have hpre : HasFDerivAt (fun u : E ↦ (u, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ)) p :=
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const (0 : ℝ) p)
    have hslice := hL.comp p hpre
    have hline : HasFDerivAt (fun x : E ↦ ((0 : ℝ), x))
        ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) p :=
      (hasFDerivAt_const (0 : ℝ) p).prodMk (hasFDerivAt_id p)
    have hslice' : HasFDerivAt (fun x : E ↦ ((0 : ℝ), x))
        (L.comp ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ))) p := by
      have heq : (Φ ∘ (fun u : E ↦ (u, (0 : ℝ)))) = fun u ↦ ((0 : ℝ), u) :=
        funext hzero
      exact heq ▸ hslice
    exact DFunLike.congr_fun (hslice'.unique hline) u
  have htime (t : ℝ) : L (0, t) = t • b := by
    have hpre : HasFDerivAt (fun s : ℝ ↦ (p, s))
        ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_const p (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
    have hslice := hL.comp (0 : ℝ) hpre
    exact DFunLike.congr_fun (hslice.unique ht.hasFDerivAt) t
  have hLform (q : E × ℝ) : L q = (0, q.1) + q.2 • b := by
    conv_lhs => rw [show q = (q.1, 0) + (0, q.2) by ext <;> simp]
    rw [map_add, hspace, htime]
  have hbij : Bijective L := by
    constructor
    · intro x y hxy
      rw [hLform, hLform] at hxy
      have hs : x.2 = y.2 := by
        have h := congrArg Prod.fst hxy
        simp only [Prod.fst_add, zero_add] at h
        exact mul_right_cancel₀ hb h
      apply Prod.ext ?_ hs
      rw [hs] at hxy
      exact congrArg Prod.snd (add_right_cancel hxy)
    · intro y
      refine ⟨(y.2 - (y.1 / b.1) • b.2, y.1 / b.1), ?_⟩
      rw [hLform]
      apply Prod.ext
      · simp [div_mul_cancel₀ _ hb]
      · simp
  let A := (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨A, hL, hLform⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.boundaryFlow_hasFDerivAt_equiv
