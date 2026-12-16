import WolffCorrectedGradientNonvanishing
import WolffPhysicalH4JetReadout
import WolffSurfaceRemainderGraphBound

noncomputable section

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Replace the jet chosen by the physical chart data by the bounded
closed reader only in the estimate. The two readers have the same values
and the same scaled derivatives on the full closed chart. -/
theorem physicalClosedH4Jet_norm_scaledDisplacement_eq
    {Ω : Opens E} {h : ℝ} {r : ChartH Ω 4} (J J' : PhysicalClosedH4Jet Ω h r)
    (x : closure (Ω : Set E)) :
    ‖J.scaledDisplacement x‖ = ‖J'.scaledDisplacement x‖ := by
  obtain ⟨hVal, hDer⟩ := J.agree_on_closure_overlap J'
  have hx : (x : E) ∈ closure ((Ω : Set E) ∩ Ω) := by simpa only [inter_self] using x.property
  have hv : J.value x = J'.value x := by
    have h := hVal hx
    rwa [closedJetExtend_apply_of_mem _ x, closedJetExtend_apply_of_mem _ x] at h
  have hd (j : Fin 2) : J.scaledDerivative j x = J'.scaledDerivative j x := by
    have h := hDer j hx
    rwa [closedJetExtend_apply_of_mem _ x, closedJetExtend_apply_of_mem _ x] at h
  simp only [PhysicalClosedH4Jet.scaledDisplacement, hv, hd]

/-- The cubic normalized H⁴ graph bound gives the nonvanishing
corrected ordinary gradient on every closed chart with the uniform
scaled first-jet embedding and approximate gradient floor. -/
theorem correctedClosedGradient_nonvanishing_of_cubicGraphBound
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M} {Ω : ι → Opens E}
    {T : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)} {h : ℝ} (hh : 0 < h)
    (r : ChartSobolevGraph Ω 4 T) (i : ι) (J : PhysicalClosedH4Jet (Ω i) h (r.val.2 i))
    (u₀ : E → ℝ) (P : closure (Ω i : Set E) → E →L[ℝ] E)
    (a : closure (Ω i : Set E) → E)
    {c C K Kjet : ℝ} (hC : 0 ≤ C) (hKjet : 0 ≤ Kjet)
    (hr : normalizedSurfaceGraphNorm h r ≤ K * h ^ 3)
    (hJ : ∀ x, ‖J.scaledDisplacement x‖ ≤ Kjet * normalizedSurfaceGraphNorm h r)
    (hApprox : ∀ x : closure (Ω i : Set E),
      (h * Real.exp (-(x : E) 0 / h)) • P x (gradient u₀ x) = a x)
    (hFloor : ∀ x, c ≤ ‖a x‖) (hP : ∀ x, ‖P x‖ ≤ C)
    (hGap : C * ((Kjet * K) * h ^ 3) < c) :
    (∀ x, c - C * ((Kjet * K) * h ^ 3) ≤ ‖normalizedCorrectedClosedGradient J u₀ P x‖ ∧
      correctedClosedChartGradient J u₀ x ≠ 0) := by
  refine correctedClosedGradient_nonvanishing J hh u₀ P a hApprox hC hFloor hP ?_ hGap
  intro x
  exact ((hJ x).trans (mul_le_mul_of_nonneg_left hr hKjet)).trans_eq (by ring)

#print axioms physicalClosedH4Jet_norm_scaledDisplacement_eq
#print axioms correctedClosedGradient_nonvanishing_of_cubicGraphBound
end PLaplaceGenus.Wolff
