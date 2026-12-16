import WolffDevelopingChartCorrectionTest
import WolffDevelopingRemainderAdaptedRead
import WolffAdaptedWeightedChartWeakEquation

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff Matrix Gradient InnerProductSpace Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
variable {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}

private theorem integrable_normalized_density_test {O : Opens E} {n D scale : E → ℝ}
    (hs : ContDiffOn ℝ ∞ scale O) (hD : LocallyIntegrableOn D O volume)
    (hn : n =ᵐ[(volume : Measure E).restrict O] fun x => scale x * D x)
    (φ : 𝓓(O, ℝ)) : Integrable (fun x => (φ : E → ℝ) x * n x) ((volume : Measure E).restrict O) := by
  obtain ⟨ψ, hψ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hs φ
  apply ((TestFunction.integrable_smul ψ hD).restrict (s := (O : Set E))).congr
  filter_upwards [hn] with x hx
  rw [hx, hψ]
  change (scale x * (φ : E → ℝ) x) * D x = (φ : E → ℝ) x * (scale x * D x)
  ring

set_option maxHeartbeats 4200000 in
/-- Convert an actual tested developing-graph solution on one branch to the
ordinary weighted p-Laplace weak equation of its reconstructed chart function. -/
theorem developingGraph_chart_physical_weak_equation
    (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    (r : ChartSobolevGraph Ω 4 J) (err v : ChartSobolevGraph Ω 2 J)
    {p h κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (a : M → E) (c P G : (Fin 2 × Fin 2) → M → ℝ) (q : M → ℝ)
    (hN : DevelopingRemainderRead A p h a c P G q r 0 v)
    {T : Type*} (φ ψ : T → Lp ℝ 2 μ)
    (hTest : ∀ t, ⟪r.val.1, ψ t⟫_ℝ + ⟪err.val.1, φ t⟫_ℝ + ⟪v.val.1, φ t⟫_ℝ = 0)
    (i : ι) (jet : PhysicalClosedH4Jet (Ω i) h (r.val.2 i))
    (u₀ : E → ℝ) (hu₀ : ∀ x ∈ Ω i, DifferentiableAt ℝ u₀ x)
    (γ : E → ℝ) (hγ : ContDiffOn ℝ ∞ γ (Ω i)) (hγpos : ∀ x ∈ Ω i, 0 < γ x)
    (C metric : E → Mat₂)
    (hFrame : (fun k => c k ∘ A.read i) = adaptedCoordinateFrame)
    (hCoframe : (fun k => P k ∘ A.read i) = wolffCoframeTranspose C)
    (hPiola : (fun k => G k ∘ A.read i) = wolffPiolaWeight C γ)
    (hPost : q ∘ A.read i = fun x => (κ * γ x)⁻¹)
    (Ptranspose : closure (Ω i : Set E) → E →L[ℝ] E)
    (hTrans : ∀ (x : closure (Ω i : Set E)) (z : E),
      WithLp.ofLp (Ptranspose x z) = (C x)ᵀ *ᵥ WithLp.ofLp z)
    (ha : ∀ x : closure (Ω i : Set E),
      (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (gradient u₀ x) = a (A.read i x))
    (haDiff : ∀ x ∈ Ω i, DifferentiableAt ℝ (radialPFlux p) (a (A.read i x)))
    (hCdet : ∀ x ∈ Ω i, 0 < (C x).det)
    (hMetric : ∀ x ∈ Ω i, metric x = (C x)⁻¹ᵀ * (C x)⁻¹)
    (hMetricPos : ∀ x ∈ Ω i, (metric x).PosDef)
    (n₁ D₁ : E → ℝ)
    (hBg : ContDiffOn ℝ 1 (wolffAdaptedBackgroundFlux p h γ C (a ∘ A.read i)) (Ω i))
    (hn₀ : (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] fun x =>
      wolffAdaptedNormalization p h κ γ x *
        coordinateDivergence (wolffAdaptedBackgroundFlux p h γ C (a ∘ A.read i)) x)
    (hLin : WolffTestedFluxDivergence (Ω i) (wolffAdaptedLinearFlux p h γ C (a ∘ A.read i) (r.val.2 i)) D₁)
    (hn₁ : n₁ =ᵐ[(volume : Measure E).restrict (Ω i)] fun x => wolffAdaptedNormalization p h κ γ x * D₁ x)
    (tOf : 𝓓(Ω i, ℝ) → T) (transpose : 𝓓(Ω i, ℝ) → E → ℝ)
    (hMeas : ∀ f, Measurable (transpose f))
    (hLp : ∀ f, MemLp (transpose f) 2 ((volume : Measure E).restrict (Ω i)))
    (hφ : ∀ f, φ (tOf f) = developingCompactChartTestLp A i f)
    (hψ : ∀ f, ψ (tOf f) = developingChartTestLp A i (hMeas f) (hLp f))
    (hTranspose : ∀ f : 𝓓(Ω i, ℝ),
      (∫ x in (Ω i : Set E), transpose f x * Wkp.value 4 (r.val.2 i) x) =
        ∫ x in (Ω i : Set E), (f : E → ℝ) x * n₁ x) :
    ∀ f : 𝓓(Ω i, ℝ), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ x) (metric x))
        (WithLp.ofLp (gradient (correctedChartFunction jet u₀) x))))) = 0 := by
  have hRead := @DevelopingRemainderRead.adapted_read M ι _ μ Ω J A p h κ a c P G q r v hN
    i C γ hFrame hCoframe hPiola hPost
  have hInt := integrable_normalized_density_test (wolffAdaptedNormalization_contDiffOn hκ hγ hγpos)
    hLin.locallyIntegrable_density hn₁
  have hLoc := developingGraph_chart_tested_correction A hJ r err v φ ψ hTest i n₁ tOf transpose
    hMeas hLp hφ hψ hInt hTranspose
  refine Exists.elim hRead ?_
  intro w hLocalRead
  exact wolff_adapted_weighted_chart_weak_equation jet hp hh hκ u₀ hu₀ γ hγ hγpos C metric
    (a ∘ A.read i) Ptranspose hTrans ha haDiff hCdet hMetric hMetricPos _ n₁ D₁ hBg hn₀ hLin hn₁
    w (v.val.2 i) hLocalRead.1 hLocalRead.2 hLoc

#print axioms developingGraph_chart_physical_weak_equation
end PLaplaceGenus.Wolff
