import WolffGradientDirectionalRead

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- It suffices to improve each derivative along the fixed basis in
order to improve the whole function on the same open set. -/
theorem contDiffOn_succ_of_basisFDeriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens E} {v : E → F} (hv : DifferentiableOn ℝ v Ω)
    {n : ℕ} (hGrad : ∀ i : Fin 2, ContDiffOn ℝ n (fun x => fderiv ℝ v x (b i)) Ω) :
    ContDiffOn ℝ (n + 1 : ℕ) v Ω := by
  let read (i : Fin 2) : F →L[ℝ] E →L[ℝ] F := (ContinuousLinearMap.smulRightL ℝ E F) (innerSL ℝ (b i))
  have hEq : fderiv ℝ v = fun x => ∑ i : Fin 2, read i (fderiv ℝ v x (b i)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro y
    calc
      fderiv ℝ v x y = fderiv ℝ v x (∑ i, ⟪b i, y⟫_ℝ • b i) := by
        rw [show (∑ i, ⟪b i, y⟫_ℝ • b i) = y by
          simpa only [(b).repr_apply_apply] using (b).sum_repr y]
      _ = _ := by
        simp only [map_sum, map_smul, sum_apply]
        rfl
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
  exact ⟨hv, by simp, hEq.symm ▸ ContDiffOn.sum (s := Finset.univ)
    (fun i _ => (read i).contDiff.comp_contDiffOn (hGrad i))⟩

/-- Recover the C⁴ potential from the improved Hessian coordinate
functions on the shared smaller chart. -/
theorem contDiffOn_four_of_secondDirectionals
    {W Ω : Opens E} (hΩ : Ω ≤ W) {u : E → ℝ} (hu : ContDiffOn ℝ 3 u W)
    (hH : ∀ i j : Fin 2, ContDiffOn ℝ 2
      (fun x => fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b j)) Ω) :
    ContDiffOn ℝ 4 u Ω := by
  have hGrad₂ : ContDiffOn ℝ 2 (∇ u) W :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen W.isOpen (by norm_num))
  have hDir₂ (i : Fin 2) : ContDiffOn ℝ 2 (fun x => fderiv ℝ (∇ u) x (b i)) Ω := by
    have hRs : ContDiffOn ℝ 2 (fun x => ∑ j : Fin 2,
        (fderiv ℝ (fun y => fderiv ℝ u y (b i)) x (b j)) • b j) Ω :=
      ContDiffOn.sum (s := Finset.univ) (fun j _ => (hH i j).smul contDiffOn_const)
    refine hRs.congr (fun x hx => ?_)
    rw [← gradient_directional_fderiv_eq (hu.of_le (by norm_num)) (b i) (hΩ hx)]
    rw [← (b).sum_repr (∇ (fun y => fderiv ℝ u y (b i)) x)]
    simp only [(b).repr_apply_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm, inner_gradient_left]
  have hGrad₃ : ContDiffOn ℝ 3 (∇ u) Ω :=
    contDiffOn_succ_of_basisFDeriv (n := 2) ((hGrad₂.mono hΩ).differentiableOn (by norm_num)) hDir₂
  have hF : ContDiffOn ℝ 3 (fderiv ℝ u) Ω := by
    have hEq : fderiv ℝ u = (InnerProductSpace.toDual ℝ E) ∘ ∇ u :=
      funext fun x => (toDual_gradient (f := u) (x := x)).symm
    rw [hEq]
    exact (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.contDiff.comp_contDiffOn hGrad₃
  rw [show (4 : ℕ∞ω) = 3 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen Ω.isOpen]
  exact ⟨(hu.mono hΩ).differentiableOn (by norm_num), by simp, hF⟩

#print axioms contDiffOn_succ_of_basisFDeriv
#print axioms contDiffOn_four_of_secondDirectionals
end PLaplaceGenus.Wolff
