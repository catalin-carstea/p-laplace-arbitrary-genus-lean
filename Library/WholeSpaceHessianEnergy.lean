import WholeSpaceHessianTestEnergy
import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Density
import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace Laplacian
open scoped ENNReal InnerProductSpace Distributions ContDiff LineDeriv Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Vol" => (volume : Measure E)
local notation "ν" => (Measure.restrict (volume : Measure E) ((⊤ : Opens E) : Set E))
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3500000 in
/-- On the full space the sum of the squared weak-Hessian component
norms is exactly the squared norm of its trace. The sharp constant is
needed for Cordes absorption. -/
theorem wholeSpace_weakHessian_energy_eq_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : Wkp Vol ⊤ 2 2) :
    ∑ i, ∑ j, ‖(weakHessianEntry (b i) (b j)).compLpL 2 ν (Wkp.iteratedGradient 1 u)‖ ^ 2 =
      ‖(traceCLM ℝ E).compLpL 2 ν (Wkp.iteratedGradient 1 u)‖ ^ 2 := by
  let A (i j : ι) := ((weakHessianEntry (b i) (b j)).compLpL 2 ν).comp (Wkp.iteratedGradientL 1)
  let T := ((traceCLM ℝ E).compLpL 2 ν).comp (Wkp.iteratedGradientL 1)
  have hClosed : IsClosed {u : Wkp Vol ⊤ 2 2 | ∑ i, ∑ j, ‖A i j u‖ ^ 2 = ‖T u‖ ^ 2} :=
    isClosed_eq (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (A i j).continuous.norm.pow 2) (T.continuous.norm.pow 2)
  have hDense := Wkp.denseRange_ofTestFunctionₗ_top (E := E) (mu := Vol) (p := 2) (by simp) 2
  change u ∈ {u : Wkp Vol ⊤ 2 2 | ∑ i, ∑ j, ‖A i j u‖ ^ 2 = ‖T u‖ ^ 2}
  refine isClosed_property (p := fun u => ∑ i, ∑ j, ‖A i j u‖ ^ 2 = ‖T u‖ ^ 2) hDense hClosed ?_ u
  exact wholeSpace_weakHessian_test_energy_eq_trace b

end PLaplaceGenus

#print axioms PLaplaceGenus.wholeSpace_weakHessian_energy_eq_trace
