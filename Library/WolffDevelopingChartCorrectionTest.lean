import WolffDevelopingChartTestLift
import WolffDevelopingRemainderRead

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
variable {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}

theorem developingGraph_value_ae (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    {k : ℕ} (u : ChartSobolevGraph Ω k J) (i : ι) :
    (Wkp.value k (u.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (u.val.1 : M → ℝ) ∘ A.read i := by
  have he := mem_chartSobolevGraph_iff.mp u.property i
  rw [he]
  exact hJ u.val.1 i

theorem developingGraph_inner_chart_test (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    {k : ℕ} (u : ChartSobolevGraph Ω k J) (i : ι)
    {f : E → ℝ} (hf : Measurable f) (hLp : MemLp f 2 ((volume : Measure E).restrict (Ω i))) :
    ⟪u.val.1, developingChartTestLp A i hf hLp⟫_ℝ =
      ∫ x in (Ω i : Set E), f x * Wkp.value k (u.val.2 i) x := by
  rw [developingChartTestLp_inner]
  apply integral_congr_ae
  filter_upwards [developingGraph_value_ae A hJ u i] with x hx
  rw [hx]
  rfl

set_option maxHeartbeats 1100000 in
/-- Restrict the three global real L² terms to one compactly supported chart
test and its actual local transpose. The explicit transpose premise is a
local integration-by-parts identity for the same correction. -/
theorem developingGraph_chart_tested_correction
    (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    (r : ChartSobolevGraph Ω 4 J) (err v : ChartSobolevGraph Ω 2 J)
    {T : Type*} (φ ψ : T → Lp ℝ 2 μ)
    (hTest : ∀ t, ⟪r.val.1, ψ t⟫_ℝ + ⟪err.val.1, φ t⟫_ℝ + ⟪v.val.1, φ t⟫_ℝ = 0)
    (i : ι) (n₁ : E → ℝ)
    (tOf : 𝓓(Ω i, ℝ) → T) (transpose : 𝓓(Ω i, ℝ) → E → ℝ)
    (hMeas : ∀ f, Measurable (transpose f))
    (hLp : ∀ f, MemLp (transpose f) 2 ((volume : Measure E).restrict (Ω i)))
    (hφ : ∀ f, φ (tOf f) = developingCompactChartTestLp A i f)
    (hψ : ∀ f, ψ (tOf f) = developingChartTestLp A i (hMeas f) (hLp f))
    (hInt : ∀ f : 𝓓(Ω i, ℝ), Integrable (fun x => (f : E → ℝ) x * n₁ x)
      ((volume : Measure E).restrict (Ω i)))
    (hLin : ∀ f : 𝓓(Ω i, ℝ),
      (∫ x in (Ω i : Set E), transpose f x * Wkp.value 4 (r.val.2 i) x) =
        ∫ x in (Ω i : Set E), (f : E → ℝ) x * n₁ x) :
    ∀ f : 𝓓(Ω i, ℝ),
      (∫ x in (Ω i : Set E), (f : E → ℝ) x *
        (Wkp.value 2 (err.val.2 i) x + n₁ x + Wkp.value 2 (v.val.2 i) x)) = 0 := by
  intro f
  let pair (g : Lp ℝ 2 μ) (z : Lp ℝ 2 μ) := ⟪g, z⟫_ℝ
  have hr : pair r.val.1 (ψ (tOf f)) = ∫ x in (Ω i : Set E), (f : E → ℝ) x * n₁ x :=
    (congrArg (pair r.val.1) (hψ f)).trans
      ((developingGraph_inner_chart_test A hJ r i (hMeas f) (hLp f)).trans (hLin f))
  have hfm : MemLp (f : E → ℝ) 2 ((volume : Measure E).restrict (Ω i)) :=
    (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).mono_measure Measure.restrict_le_self
  have he : pair err.val.1 (φ (tOf f)) =
      ∫ x in (Ω i : Set E), (f : E → ℝ) x * Wkp.value 2 (err.val.2 i) x :=
    (congrArg (pair err.val.1) (hφ f)).trans (developingGraph_inner_chart_test A hJ err i
      f.continuous.measurable hfm)
  have hv : pair v.val.1 (φ (tOf f)) =
      ∫ x in (Ω i : Set E), (f : E → ℝ) x * Wkp.value 2 (v.val.2 i) x :=
    (congrArg (pair v.val.1) (hφ f)).trans (developingGraph_inner_chart_test A hJ v i
      f.continuous.measurable hfm)
  have ht := ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hr he) hv).symm.trans (hTest (tOf f)))
  have h0 : Integrable (fun x => (f : E → ℝ) x * Wkp.value 2 (err.val.2 i) x)
      ((volume : Measure E).restrict (Ω i)) :=
    hfm.integrable_mul (Lp.memLp (Wkp.value 2 (err.val.2 i)))
  have h2 : Integrable (fun x => (f : E → ℝ) x * Wkp.value 2 (v.val.2 i) x)
      ((volume : Measure E).restrict (Ω i)) :=
    hfm.integrable_mul (Lp.memLp (Wkp.value 2 (v.val.2 i)))
  simp only [mul_add]
  calc
    _ = (∫ x in (Ω i : Set E), (f : E → ℝ) x * Wkp.value 2 (err.val.2 i) x +
        (f : E → ℝ) x * n₁ x) + ∫ x in (Ω i : Set E), (f : E → ℝ) x * Wkp.value 2 (v.val.2 i) x :=
      integral_add (h0.add (hInt f)) h2
    _ = _ := by
      rw [integral_add h0 (hInt f)]
      linarith

#print axioms developingGraph_chart_tested_correction
end PLaplaceGenus.Wolff
