import WolffDevelopingSubdomainLp
import WolffSurfaceRemainderGraphBound

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {Ω : ι → Opens E}

/-- Keep the same chart values when changing the physical carrier from
ambient restricted measure to the open subdomain. -/
def developingSubdomainChartRead (μ : Measure M) (D : Opens M)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) :
    ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i) :=
  fun i => (J i).comp (developingSubdomainLpEquiv μ D).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem developingSubdomainChartRead_ae (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ (f : Lp ℝ 2 (μ.restrict D)) (i : ι),
      (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        (f : M → ℝ) ∘ Subtype.val ∘ A.read i)
    (g : Lp ℝ 2 (developingSubdomainMeasure μ D)) (i : ι) :
    (developingSubdomainChartRead μ D J i g : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (g : D → ℝ) ∘ A.read i := by
  let f := (developingSubdomainLpEquiv μ D).symm g
  have he : ∀ᵐ y ∂developingSubdomainMeasure μ D, f y.val = g y := by
    have h := developingSubdomainLpEquiv_ae μ D f
    have hf : developingSubdomainLpEquiv μ D f = g := (developingSubdomainLpEquiv μ D).apply_symm_apply g
    rw [hf] at h
    exact h.symm
  exact (hJ f i).trans
    ((A.chartMeasure i).quasiMeasurePreserving.ae (ae_mono Measure.restrict_le_self he))

variable [Fintype ι]

/-- Change the physical carrier of an Hᵏ chart graph without changing
its chart components, its ordinary norm or its normalized graph norm. -/
def developingSubdomainGraphEquiv (μ : Measure M) (D : Opens M) (k : ℕ)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) :
    ChartSobolevGraph Ω k J ≃ₗᵢ[ℝ] ChartSobolevGraph Ω k (developingSubdomainChartRead μ D J) where
  toLinearEquiv :=
    { toFun := fun u => ⟨(developingSubdomainLpEquiv μ D u.val.1, u.val.2), by
        apply mem_chartSobolevGraph_iff.mpr
        intro i
        have h := mem_chartSobolevGraph_iff.mp u.property i
        change Wkp.value k (u.val.2 i) =
          J i ((developingSubdomainLpEquiv μ D).symm (developingSubdomainLpEquiv μ D u.val.1))
        rw [LinearIsometryEquiv.symm_apply_apply]
        exact h⟩
      invFun := fun u => ⟨((developingSubdomainLpEquiv μ D).symm u.val.1, u.val.2), by
        apply mem_chartSobolevGraph_iff.mpr
        intro i
        exact mem_chartSobolevGraph_iff.mp u.property i⟩
      left_inv := fun u => Subtype.ext (Prod.ext ((developingSubdomainLpEquiv μ D).symm_apply_apply _) rfl)
      right_inv := fun u => Subtype.ext (Prod.ext ((developingSubdomainLpEquiv μ D).apply_symm_apply _) rfl)
      map_add' := fun u v => Subtype.ext (Prod.ext (map_add (developingSubdomainLpEquiv μ D) _ _) rfl)
      map_smul' := fun a v => Subtype.ext (Prod.ext (map_smul (developingSubdomainLpEquiv μ D) _ _) rfl) }
  norm_map' u := by
    change ‖(developingSubdomainLpEquiv μ D u.val.1, u.val.2)‖ = ‖u.val‖
    simp only [Prod.norm_def, LinearIsometryEquiv.norm_map]

theorem developingSubdomainGraphEquiv_physical (μ : Measure M) (D : Opens M) {k : ℕ}
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) (u : ChartSobolevGraph Ω k J) :
    (developingSubdomainGraphEquiv μ D k J u).val.1 = developingSubdomainLpEquiv μ D u.val.1 := rfl

theorem developingSubdomainGraphEquiv_chart (μ : Measure M) (D : Opens M) {k : ℕ}
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) (u : ChartSobolevGraph Ω k J) :
    (developingSubdomainGraphEquiv μ D k J u).val.2 = u.val.2 := rfl

theorem developingSubdomainGraphEquiv_normalizedNorm (μ : Measure M) (D : Opens M) {k : ℕ} (h : ℝ)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) (u : ChartSobolevGraph Ω k J) :
    normalizedSurfaceGraphNorm h (developingSubdomainGraphEquiv μ D k J u) =
      normalizedSurfaceGraphNorm h u := by
  simp only [normalizedSurfaceGraphNorm, chartSobolevGraphNormSq, developingSubdomainGraphEquiv_physical,
    developingSubdomainGraphEquiv_chart, LinearIsometryEquiv.norm_map]

#print axioms developingSubdomainChartRead_ae
#print axioms developingSubdomainGraphEquiv
#print axioms developingSubdomainGraphEquiv_normalizedNorm
end PLaplaceGenus.Wolff
