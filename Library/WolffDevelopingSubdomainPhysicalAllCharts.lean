import WolffDevelopingSubdomainTestedCorrection
import WolffDevelopingChartPhysicalEquation
import WolffDevelopingChartTestCompatibility

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff Matrix Gradient InnerProductSpace Distributions Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι T : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  {Ω : ι → Opens E}

/-- Physical coefficient, residual and test reads on one chart of the shared
developing atlas, at the fixed graph orders. -/
structure DevelopingSubdomainPhysicalChart
    (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (p h : ℝ) (a : D → E) (c P G : (Fin 2 × Fin 2) → D → ℝ) (q : D → ℝ)
    (err : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A))
    (φ ψ : T → Lp ℝ 2 (μ.restrict D)) (i : ι) where
  jet : ∀ r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A), normalizedSurfaceGraphNorm h r ≤ h^2 →
    PhysicalClosedH4Jet (Ω i) h (r.val.2 i)
  hp : 1 < p
  κ : ℝ
  hκ : 0 < κ
  u₀ : E → ℝ
  hu₀ : ∀ x ∈ Ω i, DifferentiableAt ℝ u₀ x
  γ : E → ℝ
  hγ : ContDiffOn ℝ ∞ γ (Ω i)
  hγpos : ∀ x ∈ Ω i, 0 < γ x
  C : E → Mat₂
  metric : E → Mat₂
  hFrame : (fun k => c k ∘ A.read i) = adaptedCoordinateFrame
  hCoframe : (fun k => P k ∘ A.read i) = wolffCoframeTranspose C
  hPiola : (fun k => G k ∘ A.read i) = wolffPiolaWeight C γ
  hPost : q ∘ A.read i = fun x => (κ * γ x)⁻¹
  Ptranspose : closure (Ω i : Set E) → E →L[ℝ] E
  hTrans : ∀ (x : closure (Ω i : Set E)) (z : E),
    WithLp.ofLp (Ptranspose x z) = (C x)ᵀ *ᵥ WithLp.ofLp z
  ha : ∀ x : closure (Ω i : Set E),
    (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (gradient u₀ x) = a (A.read i x)
  haDiff : ∀ x ∈ Ω i, DifferentiableAt ℝ (radialPFlux p) (a (A.read i x))
  hCdet : ∀ x ∈ Ω i, 0 < (C x).det
  hMetric : ∀ x ∈ Ω i, metric x = (C x)⁻¹ᵀ * (C x)⁻¹
  hMetricPos : ∀ x ∈ Ω i, (metric x).PosDef
  n₁ : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A) → E → ℝ
  D₁ : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A) → E → ℝ
  hBg : ContDiffOn ℝ 1 (wolffAdaptedBackgroundFlux p h γ C (a ∘ A.read i)) (Ω i)
  hn₀ : (Wkp.value 2 (err.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] fun x =>
    wolffAdaptedNormalization p h κ γ x *
      coordinateDivergence (wolffAdaptedBackgroundFlux p h γ C (a ∘ A.read i)) x
  hLin : ∀ r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A), normalizedSurfaceGraphNorm h r ≤ h^2 →
    WolffTestedFluxDivergence (Ω i) (wolffAdaptedLinearFlux p h γ C (a ∘ A.read i) (r.val.2 i)) (D₁ r)
  hn₁ : ∀ r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A), normalizedSurfaceGraphNorm h r ≤ h^2 →
    n₁ r =ᵐ[(volume : Measure E).restrict (Ω i)] fun x => wolffAdaptedNormalization p h κ γ x * D₁ r x
  tOf : 𝓓(Ω i, ℝ) → T
  transpose : 𝓓(Ω i, ℝ) → E → ℝ
  hMeas : ∀ f, Measurable (transpose f)
  hLp : ∀ f, MemLp (transpose f) 2 ((volume : Measure E).restrict (Ω i))
  hφRead : ∀ f, (developingSubdomainLpEquiv μ D (φ (tOf f)) : D → ℝ) ∘ A.read i
    =ᵐ[(volume : Measure E).restrict (Ω i)] (f : E → ℝ)
  hφOut : ∀ f, ∀ᵐ y ∂developingSubdomainMeasure μ D,
    y ∉ A.patch i → developingSubdomainLpEquiv μ D (φ (tOf f)) y = 0
  hψRead : ∀ f, (developingSubdomainLpEquiv μ D (ψ (tOf f)) : D → ℝ) ∘ A.read i
    =ᵐ[(volume : Measure E).restrict (Ω i)] transpose f
  hψOut : ∀ f, ∀ᵐ y ∂developingSubdomainMeasure μ D,
    y ∉ A.patch i → developingSubdomainLpEquiv μ D (ψ (tOf f)) y = 0
  hTranspose : ∀ r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A), normalizedSurfaceGraphNorm h r ≤ h^2 →
    ∀ f : 𝓓(Ω i, ℝ),
    (∫ x in (Ω i : Set E), transpose f x * Wkp.value 4 (r.val.2 i) x) =
      ∫ x in (Ω i : Set E), (f : E → ℝ) x * n₁ r x

set_option maxHeartbeats 2300000 in
/-- The restricted tested equation reads as the physical weak equation
on every chart using the same correction and nonlinear remainder. -/
theorem developingSubdomain_physical_weak_equation_all_charts
    (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (p : ℝ) (a : D → E) (c P G : (Fin 2 × Fin 2) → D → ℝ) (q : D → ℝ)
    (err v : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A))
    (φ ψ : T → Lp ℝ 2 (μ.restrict D))
    {h : ℝ} (hh : 0 < h)
    (r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A))
    (hr : normalizedSurfaceGraphNorm h r ≤ h^2)
    (hN : DevelopingRemainderRead A p h a c P G q r 0 v)
    (hTest : ∀ t, ⟪r.val.1, developingSubdomainLpEquiv μ D (ψ t)⟫_ℝ +
      ⟪err.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ +
      ⟪v.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ = 0)
    (charts : ∀ i, DevelopingSubdomainPhysicalChart μ D A p h a c P G q err φ ψ i) :
    ∀ i (f : 𝓓(Ω i, ℝ)), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p ((charts i).γ x) ((charts i).metric x))
        (WithLp.ofLp (gradient (correctedChartFunction ((charts i).jet r hr) (charts i).u₀) x))))) = 0 := by
  let J := developingSubdomainAtlasChartReadL μ D A
  let φD (t : T) := developingSubdomainLpEquiv μ D (φ t)
  let ψD (t : T) := developingSubdomainLpEquiv μ D (ψ t)
  have hJ : ∀ (f : Lp ℝ 2 (developingSubdomainMeasure μ D)) j,
      (J j f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω j)] (f : D → ℝ) ∘ A.read j := by
    intro f j
    change (developingSubdomainChartRead μ D (developingAmbientChartReadL μ D A) j f : E → ℝ)
      =ᵐ[(volume : Measure E).restrict (Ω j)] _
    rw [developingSubdomainChartRead_ambient]
    exact developingAtlasChartReadL_ae A f j
  intro i f
  let B := charts i
  have hφ (test : 𝓓(Ω i, ℝ)) : φD (B.tOf test) = developingCompactChartTestLp A i test :=
    developingCompactChartTestLp_eq_of_read_and_support A i (φD (B.tOf test)) test
      (B.hφRead test) (B.hφOut test)
  have hψ (test : 𝓓(Ω i, ℝ)) :
      ψD (B.tOf test) = developingChartTestLp A i (B.hMeas test) (B.hLp test) :=
    developingChartTestLp_eq_of_read_and_support A i (ψD (B.tOf test)) (B.hMeas test) (B.hLp test)
      (B.hψRead test) (B.hψOut test)
  exact @developingGraph_chart_physical_weak_equation D ι _ (developingSubdomainMeasure μ D)
    Ω J A hJ r err v p h B.κ B.hp hh B.hκ a c P G q hN T φD ψD hTest
    i (B.jet r hr) B.u₀ B.hu₀ B.γ B.hγ B.hγpos B.C B.metric B.hFrame B.hCoframe B.hPiola
    B.hPost B.Ptranspose B.hTrans B.ha B.haDiff B.hCdet B.hMetric B.hMetricPos
    (B.n₁ r) (B.D₁ r) B.hBg B.hn₀ (B.hLin r hr) (B.hn₁ r hr) B.tOf B.transpose
    B.hMeas B.hLp hφ hψ (B.hTranspose r hr) f

set_option maxHeartbeats 2800000 in
/-- One tested correction on the physical ambient inverse solves the chart
weak equation simultaneously on all sheets of this finite atlas. -/
theorem exists_developingSubdomain_physical_weak_correction_all_charts
    (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (p : ℝ) (a : D → E) (c P G : (Fin 2 × Fin 2) → D → ℝ) (q : D → ℝ)
    (R : ChartSobolevGraph Ω 2 (developingAmbientChartReadL μ D A) →L[ℝ]
      ChartSobolevGraph Ω 4 (developingAmbientChartReadL μ D A))
    (err : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A))
    (φ ψ : T → Lp ℝ 2 (μ.restrict D))
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hhδ : h ^ 2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hTest : ∀ f t, ⟪(R f).val.1, ψ t⟫_ℝ = ⟪f.val.1, φ t⟫_ℝ)
    (hErr : normalizedSurfaceGraphNorm h err ≤ C_E * h ^ 4)
    (hPair : ∀ r s : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A),
      normalizedSurfaceGraphNorm h r ≤ δ → normalizedSurfaceGraphNorm h s ≤ δ →
      ∃ v : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A),
        DevelopingRemainderRead A p h a c P G q r s v ∧
        normalizedSurfaceGraphNorm h v ≤ C_N *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s))
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1)
    (charts : ∀ i, DevelopingSubdomainPhysicalChart μ D A p h a c P G q err φ ψ i) :
    ∃ (r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A)) (v : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A))
      (hr : normalizedSurfaceGraphNorm h r ≤ h^2),
      normalizedSurfaceGraphNorm h r ≤ C_R * (C_E + C_N) * h^3 ∧
      DevelopingRemainderRead A p h a c P G q r 0 v ∧
      (∀ t, ⟪r.val.1, developingSubdomainLpEquiv μ D (ψ t)⟫_ℝ +
        ⟪err.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ +
        ⟪v.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ = 0) ∧
      ∀ i (f : 𝓓(Ω i, ℝ)), (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p ((charts i).γ x) ((charts i).metric x))
          (WithLp.ofLp (gradient (correctedChartFunction ((charts i).jet r hr) (charts i).u₀) x))))) = 0 := by
  have hSolved := @exists_developingSubdomain_tested_correction M ι _ _ _ Ω T _
    μ D A p a c P G q R err φ ψ h δ C_R C_E C_N hh h₁ hhδ hR₀ hN₀
    (fun f => hR f) (fun f t => hTest f t) hErr (fun r s hr hs => hPair r s hr hs) hself hcontr
  refine Exists.elim hSolved (fun r hrData => ?_)
  refine Exists.elim hrData (fun v hData => ?_)
  have hr := hData.1
  have hN := hData.2.2.1
  refine ⟨r, v, hr, hData.2.1, hN, hData.2.2.2, ?_⟩
  exact developingSubdomain_physical_weak_equation_all_charts μ D A p a c P G q err v
    φ ψ hh r hr hN hData.2.2.2 charts

#print axioms developingSubdomain_physical_weak_equation_all_charts
#print axioms exists_developingSubdomain_physical_weak_correction_all_charts
end PLaplaceGenus.Wolff
