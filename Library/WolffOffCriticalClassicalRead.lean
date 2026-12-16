import WolffOffCriticalStrongEquation

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ContDiff Topology Distributions Gradient ENNReal Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Classical pointwise weighted p-Laplace on the exact noncritical set of
the given weak solution. This follows already at the checked C³ stage. -/
theorem coordinateDivergence_eq_zero_offCritical_of_weightedChartTests
    {p : ℝ} (hp : 1 < p)
    {Ω : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    (hWeak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) = 0) :
    ∀ x ∈ (Ω : Set E) ∩ {x | ∇ f x ≠ 0}, coordinateDivergence
      (fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) x = 0 := by
  have hG : ContinuousOn (∇ f) Ω := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  let V : Opens E := ⟨(Ω : Set E) ∩ {x | ∇ f x ≠ 0},
    hG.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton⟩
  have hV : V ≤ Ω := inter_subset_left
  have hC3 : ContDiffOn ℝ 3 f V :=
    contDiffOn_three_offCritical_of_weightedChartTests hp hA hPos hf (fun φ => hWeak φ)
  have hWeakV := weightedChartTests_restrict hV A f (fun φ => hWeak φ)
  exact coordinateDivergence_eq_zero_of_weightedChartTests ((hA.of_le (by norm_num)).mono hV)
    (fun x hx => hPos x (hV hx)) (hC3.of_le (by norm_num)) (fun _ hx => hx.2) (fun φ => hWeakV φ)

#print axioms coordinateDivergence_eq_zero_offCritical_of_weightedChartTests
end PLaplaceGenus.Wolff
