import FlatFaceHessianEnergy
import Mathlib.MeasureTheory.Function.L2Space

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev N := NormalPlane
private abbrev HMat := EuclideanSpace ℝ (Fin 2 × Fin 2)
private abbrev b := normalPlaneBasis
local notation "Vol" => (volume : Measure N)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- View a weak Hessian in the Euclidean space of its Cartesian entries,
whose Hilbert norm is its Frobenius norm. -/
def normalPlaneHessianFrobeniusL : (N →L[ℝ] N) →L[ℝ] HMat :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 × Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ij => weakHessianEntry (b ij.1) (b ij.2))

private theorem lp_two_hilbert_norm_sq
    {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure X} (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _

private theorem normalPlane_l2_hessian_frobenius_norm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (H : Lp (N →L[ℝ] N) 2 μ) :
    ‖normalPlaneHessianFrobeniusL.compLpL 2 μ H‖ ^ 2 =
      ∑ i, ∑ j, ‖(weakHessianEntry (b i) (b j)).compLpL 2 μ H‖ ^ 2 := by
  let A := normalPlaneHessianFrobeniusL
  let D (i j : Fin 2) := weakHessianEntry (b i) (b j)
  let w := A.compLpL 2 μ H
  have hD (i j : Fin 2) : MemLp (fun x => D i j (H x)) 2 μ :=
    (D i j).comp_memLp' (Lp.memLp H)
  have hI (i j : Fin 2) : Integrable (fun x => (D i j (H x)) ^ 2) μ := (hD i j).integrable_sq
  have hA (x : X) : ‖A (H x)‖ ^ 2 = ∑ i, ∑ j, (D i j (H x)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_product']
    rfl
  have hw : (w : X → HMat) =ᵐ[μ] (fun x => A (H x)) := A.coeFn_compLpL H
  rw [lp_two_hilbert_norm_sq]
  calc
    _ = ∫ x, ∑ i, ∑ j, (D i j (H x)) ^ 2 ∂μ := integral_congr_ae (hw.mono fun x hx => by rw [hx, hA])
    _ = ∑ i, ∑ j, ∫ x, (D i j (H x)) ^ 2 ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hI i j)]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hI i j)
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [lp_two_hilbert_norm_sq]
      symm
      apply integral_congr_ae
      filter_upwards [(D i j).coeFn_compLpL H] with x hx
      change ‖(D i j).compLpL 2 μ H x‖ ^ 2 = (D i j (H x)) ^ 2
      rw [hx, Real.norm_eq_abs, sq_abs]

/-- Exact sharp half-space control in the L² norm of the actual Frobenius
Hessian field, with a zero Dirichlet trace. -/
theorem flatFace_weakHessian_frobenius_norm_eq_trace {a : ℝ}
    (u : Wkp Vol (normalHalfSpace a) 2 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule Vol (normalHalfSpace a) 2) :
    let μ := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set N)
    ‖normalPlaneHessianFrobeniusL.compLpL 2 μ (Wkp.iteratedGradient 1 u)‖ =
      ‖(traceCLM ℝ N).compLpL 2 μ (Wkp.iteratedGradient 1 u)‖ := by
  intro μ
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [normalPlane_l2_hessian_frobenius_norm_sq]
  exact flatFace_weakHessian_energy_eq_trace u hu

end PLaplaceGenus

#print axioms PLaplaceGenus.flatFace_weakHessian_frobenius_norm_eq_trace
