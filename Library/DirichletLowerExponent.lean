import TauCeti.Analysis.Sobolev.W1p.Zero

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Distributions

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E} [IsFiniteMeasure (μ.restrict (Ω : Set E))]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- On a finite-measure patch, lowering the Sobolev exponent preserves
the actual homogeneous Dirichlet class. -/
theorem W1p.ofExponentLEL_mem_w1p0Submodule (hpq : p ≤ q)
    {u : W1p μ Ω q} (hu : u ∈ w1p0Submodule μ Ω q) :
    W1p.ofExponentLEL hpq u ∈ w1p0Submodule μ Ω p := by
  let L := W1p.ofExponentLEL (mu := μ) (Omega := Ω) hpq
  have hC : IsClosed (L ⁻¹' (w1p0Submodule μ Ω p : Set (W1p μ Ω p))) :=
    (w1p0Submodule μ Ω p).isClosed.preimage L.continuous
  exact w1p0Submodule_subset_of_isClosed hC (fun φ => by
    have h : L (W1p.ofTestFunctionₗ μ Ω q φ) = W1p.ofTestFunctionₗ μ Ω p φ := by
      apply W1p.ext_value
      apply Lp.ext
      rw [W1p.value_ofExponentLEL]
      rw [Lp.coeFn_ofExponentLEL]
      exact
        (W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := q) φ).trans
          (W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := p) φ).symm
    change L (W1p.ofTestFunctionₗ μ Ω q φ) ∈ w1p0Submodule μ Ω p
    rw [h]
    exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ) hu

end PLaplaceGenus

#print axioms PLaplaceGenus.W1p.ofExponentLEL_mem_w1p0Submodule
