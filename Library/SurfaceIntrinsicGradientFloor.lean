import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

noncomputable section

open Bundle Set TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

namespace PLaplaceGenus

/-- The intrinsic length of a nonvanishing differential is bounded
away from zero on the entire compact manifold, including its boundary. -/
theorem exists_intrinsicGradient_floor
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hNonzero : ∀ x, mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ ‖mgradient I f x‖ := by
  have hContinuous : Continuous (fun x => ‖mgradient I f x‖) := continuous_norm_mgradient hf
  obtain ⟨x,_,hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hContinuous.continuousOn
  have hGradient : mgradient I f x ≠ 0 := by
    intro hZero
    exact hNonzero x (mvfderiv_eq_zero_iff.mp (mgradient_eq_zero_iff.mp hZero))
  exact ⟨‖mgradient I f x‖,norm_pos_iff.mpr hGradient,fun y => hMin (mem_univ y)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_intrinsicGradient_floor
