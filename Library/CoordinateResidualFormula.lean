import CoordinatePiola
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

noncomputable section

open Filter Function
open scoped BigOperators Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev dx (k : Fin 2) (f : E → ℝ) (x : E) := fderiv ℝ f x (e k)

private theorem dx_mul (k : Fin 2) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dx k (f * g) x = dx k f x * g x + f x * dx k g x := by
  unfold dx
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

private theorem dx_sum {ι : Type*} (s : Finset ι) (f : ι → E → ℝ)
    (k : Fin 2) {x : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    dx k (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dx k (f i) x := by
  unfold dx
  rw [(HasFDerivAt.fun_sum (fun i hi => (hf i hi).hasFDerivAt)).fderiv,
    sum_apply]

set_option maxHeartbeats 1500000 in
/-- The explicit two-dimensional residual polynomial is the divergence of
the coordinate flux. The hypotheses identify its input coefficient and jet
readings with the corresponding coordinate derivatives. -/
theorem coordinateDivergence_eq_jetResidual
    (r : ℝ) {x : E} {V : E → E}
    (C B : Fin 2 → Fin 2 → E → ℝ) (v : Fin 2 → E → ℝ)
    (hC : ∀ i j, DifferentiableAt ℝ (C i j) x)
    (hB : ∀ i j, DifferentiableAt ℝ (B i j) x)
    (hv : ∀ i, DifferentiableAt ℝ (v i) x) :
    let Q (y : E) := ∑ i, ∑ j, C i j y * v i y * v j y
    let T (k : Fin 2) (y : E) := ∑ j, B k j y * v j y
    let P := ∑ k, ∑ j, (B k j x * dx k (v j) x + dx k (B k j) x * v j x)
    let R := ∑ k, (∑ i, ∑ j, (dx k (C i j) x * v i x * v j x +
      C i j x * (dx k (v i) x * v j x + v i x * dx k (v j) x))) * T k x
    Q x ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ k, V y k = Q y ^ r * T k y) →
    coordinateDivergence V x = Q x ^ r * P + r * Q x ^ (r - 1) * R := by
  intro Q T P R hQ₀ hV
  have hQd : DifferentiableAt ℝ Q x := by
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro j _
    exact ((hC i j).mul (hv i)).mul (hv j)
  have hTd (k : Fin 2) : DifferentiableAt ℝ (T k) x := by
    apply DifferentiableAt.fun_sum
    intro j _
    exact (hB k j).mul (hv j)
  have hQdx (k : Fin 2) : dx k Q x = ∑ i, ∑ j, (dx k (C i j) x * v i x * v j x +
      C i j x * (dx k (v i) x * v j x + v i x * dx k (v j) x)) := by
    change dx k (fun y => ∑ i, ∑ j, (C i j * v i * v j) y) x = _
    rw [dx_sum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [dx_sum]
      · apply Finset.sum_congr rfl
        intro j _
        rw [dx_mul _ ((hC i j).mul (hv i)) (hv j), dx_mul _ (hC i j) (hv i)]
        simp only [Pi.mul_apply]
        ring
      · exact fun j _ => ((hC i j).mul (hv i)).mul (hv j)
    · exact fun i _ => DifferentiableAt.fun_sum (fun j _ => ((hC i j).mul (hv i)).mul (hv j))
  have hTdx (k : Fin 2) : dx k (T k) x =
      ∑ j, (B k j x * dx k (v j) x + dx k (B k j) x * v j x) := by
    change dx k (fun y => ∑ j, (B k j * v j) y) x = _
    rw [dx_sum]
    · exact Finset.sum_congr rfl fun j _ => (dx_mul k (hB k j) (hv j)).trans (add_comm _ _)
    · exact fun j _ => (hB k j).mul (hv j)
  have hr := hQd.hasFDerivAt.rpow_const (p := r) (Or.inl hQ₀)
  have hcomp (k : Fin 2) : dx k (fun y => V y k) x =
      (r * Q x ^ (r - 1) * dx k Q x) * T k x + Q x ^ r * dx k (T k) x := by
    have heq : (fun y => V y k) =ᶠ[𝓝 x] fun y => Q y ^ r * T k y :=
      hV.mono fun y hy => hy k
    have hder := (hr.mul (hTd k).hasFDerivAt).congr_of_eventuallyEq heq
    unfold dx
    rw [hder.fderiv]
    simp only [add_apply, smul_apply]
    ring
  rw [coordinateDivergence_eq_sum]
  change (∑ k, dx k (fun y => V y k) x) = _
  have hP : P = ∑ k, dx k (T k) x := Finset.sum_congr rfl fun k _ => (hTdx k).symm
  have hR : R = ∑ k, dx k Q x * T k x :=
    Finset.sum_congr rfl fun k _ => congrArg (· * T k x) (hQdx k).symm
  calc
    _ = ∑ k, (Q x ^ r * dx k (T k) x + (r * Q x ^ (r - 1)) * (dx k Q x * T k x)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hcomp]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP, hR]

end PLaplaceGenus

#print axioms PLaplaceGenus.coordinateDivergence_eq_jetResidual
