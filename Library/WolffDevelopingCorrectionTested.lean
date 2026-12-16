import WolffSurfaceGraphContraction
import WolffDevelopingAtlasRemainderMap

noncomputable section

set_option maxHeartbeats 1500000

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A tested correction equation on the physical \(L^2\) value of the
surface graph. The two test readings are the transpose test and the
original test. The nonlinear value retains the exact chart flux reads. -/
theorem exists_developingAtlas_tested_correction
    {M ι T : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω)
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    (p : ℝ) (a : M → E) (c P G : (Fin 2 × Fin 2) → M → ℝ) (q : M → ℝ)
    (R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph Ω 4 J)
    (err : ChartSobolevGraph Ω 2 J) (φ ψ : T → Lp ℝ 2 μ)
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hhδ : h^2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hTest : ∀ f t, ⟪(R f).val.1, ψ t⟫_ℝ = ⟪f.val.1, φ t⟫_ℝ)
    (hErr : normalizedSurfaceGraphNorm h err ≤ C_E * h^4)
    (hPair : ∀ r s : ChartSobolevGraph Ω 4 J,
      normalizedSurfaceGraphNorm h r ≤ δ → normalizedSurfaceGraphNorm h s ≤ δ →
      ∃ v : ChartSobolevGraph Ω 2 J, DevelopingRemainderRead A p h a c P G q r s v ∧
        normalizedSurfaceGraphNorm h v ≤ C_N *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s))
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1) :
    ∃ (r : ChartSobolevGraph Ω 4 J) (v : ChartSobolevGraph Ω 2 J),
      normalizedSurfaceGraphNorm h r ≤ h^2 ∧
      normalizedSurfaceGraphNorm h r ≤ C_R * (C_E + C_N) * h^3 ∧
      DevelopingRemainderRead A p h a c P G q r 0 v ∧
      ∀ t, ⟪r.val.1, ψ t⟫_ℝ + ⟪err.val.1, φ t⟫_ℝ + ⟪v.val.1, φ t⟫_ℝ = 0 := by
  have hMap := @exists_developingAtlas_remainderMap M ι _ _ μ Ω A J hJ p h a c P G q
    δ C_N ((sq_nonneg h).trans hhδ) (fun r s hr hs => hPair r s hr hs)
  refine Exists.elim hMap (fun N hNData => ?_)
  have hFix := @exists_surfaceGraph_correction ι M _ _ μ Ω J 4 2
    R.toLinearMap N err h δ C_R C_E C_N hh h₁ hhδ hR₀ hN₀ (fun f => hR f)
    hErr hNData.1 (fun r s hr hs => hNData.2.2 r s hr hs) hself hcontr
  refine Exists.elim hFix (fun r hrData => ?_)
  have hr := hrData.1
  refine ⟨r, N r, hr, hrData.2.1, hNData.2.1 r (hr.trans hhδ), ?_⟩
  intro t
  have he : -(⟪(R (err + N r)).val.1, ψ t⟫_ℝ) = ⟪r.val.1, ψ t⟫_ℝ := by
    have hFixed := congrArg (fun v : ChartSobolevGraph Ω 4 J => ⟪v.val.1, ψ t⟫_ℝ) hrData.2.2
    change ⟪-(R (err + N r)).val.1, ψ t⟫_ℝ = ⟪r.val.1, ψ t⟫_ℝ at hFixed
    exact (inner_neg_left _ _).symm.trans hFixed
  rw [← he, hTest]
  have hadd : (err + N r).val.1 = err.val.1 + (N r).val.1 := rfl
  rw [hadd, inner_add_left]
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_developingAtlas_tested_correction
