import WolffSmoothForcingGraph
import WolffDevelopingScalarAtlas

noncomputable section

open Function Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {ι M : Type*} [Fintype ι] [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {Ω : ι → Opens E} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}

/-- The actual measurable residual defines the physical L² value of
the graph. The same value supplies every chart read through its
measure-preserving inverse sheet. -/
theorem scaledForcingGraph_of_developingFunction
    (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ v i, (J i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (v : M → ℝ) ∘ A.read i)
    (hfinite : ∀ i, IsFiniteMeasure ((volume : Measure E).restrict (Ω i))) (k : ℕ) :
    let C₀ := (μ univ).toReal ^ (2⁻¹ : ℝ)
    let c (i : ι) := lpNorm (1 : E → ℝ) 2 ((volume : Measure E).restrict (Ω i))
    let C := Real.sqrt (C₀^2 + ((k+1 : ℕ) : ℝ) * ∑ i, (c i)^2)
    ∀ h : ℝ, 0 < h → ∀ (g : M → ℝ) (f : ι → E → ℝ),
      Measurable g →
      (∀ i, g ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] f i) →
      (∀ i, ContDiffOn ℝ k (f i) (Ω i)) →
      ∀ D : ℝ, 0 ≤ D → (∀ᵐ x ∂μ, ‖g x‖ ≤ D) →
        (∀ i n, n ≤ k → ∀ x ∈ Ω i, h^n * ‖iteratedFDeriv ℝ n (f i) x‖ ≤ D) →
        ∃ F : ChartSobolevGraph Ω k J, (F.val.1 : M → ℝ) =ᵐ[μ] g ∧
          normalizedSurfaceGraphNorm h F ≤ C * (D / h) := by
  intro C₀ c C h hh g f hg hread hf D hD hbound hjet
  have hm : MemLp g 2 μ :=
    (memLp_const D).mono' hg.aestronglyMeasurable hbound
  let v := hm.toLp g
  have hv : (v : M → ℝ) =ᵐ[μ] g := hm.coeFn_toLp
  have hvNorm : ‖v‖ ≤ C₀ * D := norm_Lp_two_le_of_ae_bound v hD (by
    filter_upwards [hv,hbound] with x hx hDx
    rwa [hx])
  have hVread (i : ι) : (J i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] f i := by
    have hw : (v : M → ℝ) =ᵐ[Measure.map (A.read i)
        ((volume : Measure E).restrict (Ω i))] g := by
      rw [(A.chartMeasure i).map_eq]
      exact ae_mono Measure.restrict_le_self hv
    have hread' : (v : M → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ A.read i :=
      ae_of_ae_map (A.chartMeasure i).aemeasurable hw
    exact (hJ v i).trans (hread'.trans (hread i))
  obtain ⟨F,hF,hNorm⟩ := scaledForcingGraph_of_classicalJets (J := J) hfinite k C₀ h hh v f
    hf hVread D hD hvNorm hjet
  refine ⟨F,?_,hNorm⟩
  rw [hF]
  exact hv

theorem exists_scaledForcingGraph_of_developingFunction
    (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ v i, (J i v : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (v : M → ℝ) ∘ A.read i)
    (hfinite : ∀ i, IsFiniteMeasure ((volume : Measure E).restrict (Ω i))) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ (g : M → ℝ) (f : ι → E → ℝ),
      Measurable g →
      (∀ i, g ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)] f i) →
      (∀ i, ContDiffOn ℝ k (f i) (Ω i)) →
      ∀ D : ℝ, 0 ≤ D → (∀ᵐ x ∂μ, ‖g x‖ ≤ D) →
        (∀ i n, n ≤ k → ∀ x ∈ Ω i, h^n * ‖iteratedFDeriv ℝ n (f i) x‖ ≤ D) →
        ∃ F : ChartSobolevGraph Ω k J, (F.val.1 : M → ℝ) =ᵐ[μ] g ∧
          normalizedSurfaceGraphNorm h F ≤ C * (D / h) :=
  ⟨_, Real.sqrt_nonneg _, scaledForcingGraph_of_developingFunction A hJ hfinite k⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaledForcingGraph_of_developingFunction
