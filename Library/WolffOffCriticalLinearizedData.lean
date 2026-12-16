import WeakWeightedPChartInteriorC3

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ContDiff Gradient InnerProductSpace ENNReal Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "L" => E →L[ℝ] E

/-- The actual p-flux has smooth dependence on its factor and gradient
off zero, and its gradient derivative has a uniform positive quadratic
bound on a compact subpatch of the noncritical region. -/
theorem weightedChartFlux_offCritical_linearizedData
    {Ω : Opens E} {p : ℝ} (hp : 1 < p) {A : E → Mat₂} (hA : ContDiffOn ℝ ∞ A Ω)
    (hPos : ∀ x ∈ Ω, (A x).PosDef) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f Ω)
    {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty) (hKΩ : K ⊆ Ω)
    (hNZ : ∀ x ∈ K, ∇ f x ≠ 0) :
    let G (w : L × E) := factoredGradientFlux (p - 2) w.1 w.2
    let T := pChartFluxFactor ∘ A
    ContDiffOn ℝ ∞ T Ω ∧
      ContDiffOn ℝ ∞ G {w : L × E | w.1 w.2 ≠ 0} ∧
      (∀ x ∈ Ω, G (T x, ∇ f x) =
        WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ f x)))) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E,
        c * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (fun z => G (T x, z)) (∇ f x) v⟫_ℝ := by
  dsimp only
  have hL : ContDiffOn ℝ ∞ (pChartFluxFactor ∘ A) Ω := by
    refine contDiffOn_pChartFluxFactor.comp hA fun x hx => ?_
    exact ⟨(hPos x hx).diag_pos, (hPos x hx).det_pos⟩
  have hGrad : ContinuousOn (∇ f) Ω :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl)
  obtain ⟨m, _, hm, _, hLower⟩ := exists_pChartFluxFactor_positive_bounds
    hK hKn (hA.continuousOn.mono hKΩ) (fun x hx => hPos x (hKΩ hx))
  have hNoZero (x : E) (hx : x ∈ K) : (pChartFluxFactor ∘ A) x (∇ f x) ≠ 0 := by
    apply norm_pos_iff.mp
    exact (mul_pos hm (norm_pos_iff.mpr (hNZ x hx))).trans_le ((hLower x hx).2 _)
  refine ⟨hL, contDiffOn_factoredGradientFlux_off_zero p, ?_, ?_⟩
  · intro x hx
    exact factoredGradientFlux_pChartFluxFactor p (hPos x hx) (∇ f x)
  · exact exists_factoredGradientFlux_fderiv_quadratic_lower_of_compact hK hKn
      (hL.continuousOn.mono hKΩ) (hGrad.mono hKΩ) (by linarith : -1 < p - 2)
      hNoZero hm (fun x hx => (hLower x hx).2)

#print axioms weightedChartFlux_offCritical_linearizedData
end PLaplaceGenus.Wolff
