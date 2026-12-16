import WolffDevelopingGlobalWeakSubdomain
import WolffDevelopingSubdomainPhysicalAllCharts

noncomputable section

open Filter Set Function TopologicalSpace MeasureTheory Matrix TauCeti
open scoped ContDiff Manifold Distributions Topology BigOperators ENNReal InnerProductSpace Gradient Matrix

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

/-- The flux of the already corrected planar chart. -/
def correctedDevelopingChartFlux
    {M ι T : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
    {Ω : ι → Opens E} {μ : Measure M} {D : Opens M}
    {A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω}
    (p : ℝ) {h : ℝ} {a : D → E} {c P G : (Fin 2 × Fin 2) → D → ℝ} {q : D → ℝ}
    {err : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A)}
    {φ ψ : T → Lp ℝ 2 (μ.restrict D)} {i : ι}
    (B : DevelopingSubdomainPhysicalChart μ D A p h a c P G q err φ ψ i)
    (r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A))
    (hr : normalizedSurfaceGraphNorm h r ≤ h ^ 2) (x : E) : E :=
  WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (B.γ x) (B.metric x))
    (WithLp.ofLp (gradient (correctedChartFunction (B.jet r hr) B.u₀) x)))

variable {M ι T α : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

set_option maxHeartbeats 2800000 in
/-- One correction witness gives the intrinsic compact-smooth-test weak law
on the open regular subdomain. The common physical flux and its integrable
pairing have the prescribed chart reads. -/
theorem exists_developingSubdomain_intrinsic_weak_correction
    (μ : Measure M) (D : Opens M)
    (hD : Nonempty D) (hInterior : (D : Set M) ⊆ (𝓡∂ 2).interior M)
    (c₀ : α → RelativelyCompactSurfaceChart M)
    (hc₀ : ∀ j, (c₀ j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c₀ j).source)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ (developingBranchDomain ((e i).subtypeRestr hD) : Set E) → (A.read i x : M) = (e i).symm x)
    (p : ℝ) (a : D → E) (c P G : (Fin 2 × Fin 2) → D → ℝ) (q : D → ℝ)
    (R : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 2 (developingAmbientChartReadL μ D A) →L[ℝ]
      ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 4 (developingAmbientChartReadL μ D A))
    (err : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 2 (developingSubdomainAtlasChartReadL μ D A))
    (φ ψ : T → Lp ℝ 2 (μ.restrict D))
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hhδ : h ^ 2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hTest : ∀ f t, ⟪(R f).val.1, ψ t⟫_ℝ = ⟪f.val.1, φ t⟫_ℝ)
    (hErr : normalizedSurfaceGraphNorm h err ≤ C_E * h ^ 4)
    (hPair : ∀ r s : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 4 (developingSubdomainAtlasChartReadL μ D A),
      normalizedSurfaceGraphNorm h r ≤ δ → normalizedSurfaceGraphNorm h s ≤ δ →
      ∃ v : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 2 (developingSubdomainAtlasChartReadL μ D A),
        DevelopingRemainderRead A p h a c P G q r s v ∧
        normalizedSurfaceGraphNorm h v ≤ C_N *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s))
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1)
    (charts : ∀ i, DevelopingSubdomainPhysicalChart μ D A p h a c P G q err φ ψ i)
    (V : ∀ (r : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 4
      (developingSubdomainAtlasChartReadL μ D A)), normalizedSurfaceGraphNorm h r ≤ h ^ 2 →
      ∀ y : D, TangentSpace I (y : M))
    (hFlux : ∀ r hr i,
      correctedDevelopingChartFlux p (charts i) r hr
        =ᵐ[(volume : Measure E).restrict ((e i).subtypeRestr hD).target]
        fun x => Dκ κ (A.read i x : M) (V r hr (A.read i x)))
    (hInt : ∀ r hr (φ₀ : SurfaceCompactSmoothTests (D : Set M)),
      Integrable (fun y : D => (show ℝ from Dₘ φ₀.val (y : M) (V r hr y)))
        (developingSubdomainMeasure μ D)) :
    ∃ (r : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 4 (developingSubdomainAtlasChartReadL μ D A)) (v : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 2 (developingSubdomainAtlasChartReadL μ D A))
      (hr : normalizedSurfaceGraphNorm h r ≤ h^2),
      normalizedSurfaceGraphNorm h r ≤ C_R * (C_E + C_N) * h^3 ∧
      DevelopingRemainderRead A p h a c P G q r 0 v ∧
      (∀ t, ⟪r.val.1, developingSubdomainLpEquiv μ D (ψ t)⟫_ℝ +
        ⟪err.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ +
        ⟪v.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ = 0) ∧
      ∀ φ₀ : SurfaceCompactSmoothTests (D : Set M),
        (∫ y : D, (show ℝ from Dₘ φ₀.val (y : M) (V r hr y)) ∂developingSubdomainMeasure μ D) = 0 := by
  have hSolved := exists_developingSubdomain_physical_weak_correction_all_charts
    μ D A p a c P G q R err φ ψ hh h₁ hhδ hR₀ hN₀ (fun f => hR f)
    (fun f t => hTest f t) hErr (fun r s hr hs => hPair r s hr hs) hself hcontr charts
  refine Exists.elim hSolved (fun r hrData => ?_)
  refine Exists.elim hrData (fun v hData => ?_)
  refine Exists.elim hData (fun hr hLocal => ?_)
  refine ⟨r, v, hr, hLocal.1, hLocal.2.1, hLocal.2.2.1, ?_⟩
  intro φ₀
  refine developingAtlas_intrinsic_weak_of_subdomain_chart_tests c₀ hc₀ hCov hD hInterior
    κ hκ hImm e he A hPatch hRead (V r hr) (fun i => correctedDevelopingChartFlux p (charts i) r hr)
    (fun i => hFlux r hr i) (hInt r hr) ?_ φ₀
  intro i f
  exact hLocal.2.2.2 i f

#print axioms exists_developingSubdomain_intrinsic_weak_correction
end PLaplaceGenus.Wolff
