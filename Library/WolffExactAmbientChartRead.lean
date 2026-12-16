import WolffDevelopingSubdomainInverseTransport

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {Ω : ι → Opens E}

/-- An exact ambient chart read equals the canonical read of the
subdomain atlas, including as a continuous linear graph parameter. -/
theorem exactAmbientChartRead_eq_canonical
    (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (g : ι → E → M) (hA : ∀ i x, x ∈ Ω i → (A.read i x : M) = g i x)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ i u, (J i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (u : M → ℝ) ∘ g i) :
    J = developingAmbientChartReadL μ D A := by
  funext i
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  refine (hJ i u).trans (EventuallyEq.trans ?_ (developingAmbientChartReadL_ae μ D A u i).symm)
  filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx
  exact congrArg (u : M → ℝ) (hA i x hx).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exactAmbientChartRead_eq_canonical
