import HolderCenteredPower
import HolderJointPower
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Filter Matrix TauCeti
open scoped NNReal Topology Matrix

namespace PLaplaceGenus

variable {X : Type*} [MetricSpace X] [Nonempty X] {α : ℝ≥0}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "H" => HolderSpace α X ℝ

/-- A two-dimensional Hölder metric with a uniformly positive reference
determinant has analytic inverse, area density, and inverse area density
readouts under analytic changes of its entries. -/
theorem exists_holder_metric_readouts_analytic
    (G : W → Matrix (Fin 2) (Fin 2) H) (w₀ : W)
    (hG : ∀ i j, AnalyticAt ℝ (fun w => G w i j) w₀)
    {m : ℝ} (hm : 0 < m)
    (hdet : ∀ x, m ≤ (Matrix.of (fun i j => G w₀ i j x)).det) :
    ∃ (C : W → Matrix (Fin 2) (Fin 2) H) (S N InvDet : W → H),
      (∀ i j, AnalyticAt ℝ (fun w => C w i j) w₀) ∧
      AnalyticAt ℝ S w₀ ∧ AnalyticAt ℝ N w₀ ∧ AnalyticAt ℝ InvDet w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∀ x,
        let g := Matrix.of (fun i j => G w i j x)
        (∀ i j, C w i j x = g⁻¹ i j) ∧
          S w x = Real.sqrt g.det ∧ N w x = (Real.sqrt g.det)⁻¹ ∧ InvDet w x = g.det⁻¹ ∧ 0 < g.det := by
  let D (w : W) := G w 0 0 * G w 1 1 - G w 0 1 * G w 1 0
  have hD : AnalyticAt ℝ D w₀ :=
    ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have heval (w : W) (x : X) :
      D w x = (Matrix.of (fun i j => G w i j x)).det := by
    rw [Matrix.det_fin_two]
    simp only [D, HolderSpace.sub_apply, HolderSpace.mul_apply, Matrix.of_apply]
  have hmD : ∀ x, m ≤ D w₀ x := fun x => heval w₀ x ▸ hdet x
  obtain ⟨I, hIa, hIe⟩ := exists_holder_rpow_analytic (D w₀) hm hmD (-1)
  obtain ⟨T, hTa, hTe⟩ := exists_holder_rpow_analytic (D w₀) hm hmD (1 / 2)
  obtain ⟨U, hUa, hUe⟩ := exists_holder_rpow_analytic (D w₀) hm hmD (-(1 / 2))
  let adj (w : W) : Matrix (Fin 2) (Fin 2) H :=
    !![G w 1 1, -G w 0 1; -G w 1 0, G w 0 0]
  have hAdj (i j : Fin 2) : AnalyticAt ℝ (fun w => adj w i j) w₀ := by
    fin_cases i <;> fin_cases j
    · exact hG 1 1
    · exact (hG 0 1).neg
    · exact (hG 1 0).neg
    · exact hG 0 0
  let C (w : W) : Matrix (Fin 2) (Fin 2) H := Matrix.of fun i j => I (D w) * adj w i j
  refine ⟨C, T ∘ D, U ∘ D, I ∘ D, fun i j => (hIa.comp hD).mul (hAdj i j),
    hTa.comp hD, hUa.comp hD, hIa.comp hD, ?_⟩
  filter_upwards [hD.continuousAt.eventually hIe, hD.continuousAt.eventually hTe,
    hD.continuousAt.eventually hUe,
    hD.continuousAt.eventually (eventually_holder_half_lower_bound (D w₀) hm hmD)]
    with w hi ht hu hp x
  dsimp only [Function.comp_apply]
  have hpos : 0 < (Matrix.of (fun i j => G w i j x)).det :=
    (half_pos hm).trans ((heval w x) ▸ (hp x))
  rw [ht x, hu x, heval, Real.sqrt_eq_rpow, Real.rpow_neg hpos.le]
  refine ⟨?_, rfl, rfl, by rw [hi x, heval, Real.rpow_neg_one], hpos⟩
  intro i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  change (I (D w) * adj w i j) x = _
  rw [HolderSpace.mul_apply, hi x, heval, Real.rpow_neg_one, Matrix.adjugate_fin_two]
  congr 1
  fin_cases i <;> fin_cases j <;> simp [adj, HolderSpace.neg_apply]

#print axioms exists_holder_metric_readouts_analytic

end PLaplaceGenus
