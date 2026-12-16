import WolffCorrectedPhysicalRepresentative
import WolffTraceNonvanishingTransfer
import WolffCubicClosedNonvanishing

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped Manifold ContDiff ENNReal Gradient Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M N ι : Type*} [TopologicalSpace N] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- Restrict the same reconstructed H⁴ correction to the compact
physical surface. The cubic graph estimate and the uniform normalized
background floor give nonzero differentials up to the physical boundary. -/
theorem exists_correctedTrace_contMDiff_one_nonvanishing
    (μ : Measure M) {D : Opens M} (hD : Nonempty D)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) 1 κ) (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D)
      (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (hOverlap : ∀ i j, (A.overlap i j : Set E) = κ '' (Subtype.val '' (A.patch i ∩ A.patch j)))
    {h : ℝ} (hh : 0 < h)
    (r : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 4
      (developingSubdomainAtlasChartReadL μ D A))
    (J : ∀ i, PhysicalClosedH4Jet (developingBranchDomain ((e i).subtypeRestr hD)) h (r.val.2 i))
    (u₀ : M → ℝ) (hu₀ : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u₀ D)
    (bg : ι → E → ℝ)
    (hbg : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u₀ (A.read i x) = bg i x)
    (hbgD : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → DifferentiableAt ℝ (bg i) x)
    (P : ∀ i, closure ((e i).subtypeRestr hD).target → E →L[ℝ] E)
    (a : ∀ i, closure ((e i).subtypeRestr hD).target → E)
    {c C K Kjet : ℝ} (hC : 0 ≤ C) (hKjet : 0 ≤ Kjet)
    (hr : normalizedSurfaceGraphNorm h r ≤ K * h ^ 3)
    (hJ : ∀ i x, ‖(J i).scaledDisplacement x‖ ≤ Kjet * normalizedSurfaceGraphNorm h r)
    (hApprox : ∀ i (x : closure ((e i).subtypeRestr hD).target),
      (h * Real.exp (-(x : E) 0 / h)) • P i x (gradient (bg i) x) = a i x)
    (hFloor : ∀ i x, c ≤ ‖a i x‖) (hP : ∀ i x, ‖P i x‖ ≤ C)
    (hGap : C * ((Kjet * K) * h ^ 3) < c)
    (j : N → M) (hj : ContMDiff I I 1 j)
    (hjImm : ∀ x, Injective (mfderiv I I j x)) (hjD : ∀ x, j x ∈ D) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D ∧
      (∀ i x, x ∈ ((e i).subtypeRestr hD).target →
        u (A.read i x) = correctedChartFunction (J i) (bg i) x) ∧
      ContMDiff I 𝓘(ℝ, ℝ) 1 (u ∘ j) ∧ ∀ y, Dₘ (u ∘ j) y ≠ 0 := by
  have hCorrection := @exists_developingCorrected_contMDiffOn_one M ι _ _ _ _
    μ D hD κ hκ e (fun i => he i) A (fun i => hPatch i) (fun i x hx => hRead i x hx)
    (fun i k => hOverlap i k) h hh r (fun i => J i) u₀ hu₀ bg (fun i x hx => hbg i x hx)
  refine Exists.elim hCorrection (fun u hData => ?_)
  have hu := hData.1
  have huRead := hData.2
  have hNonzero := developingAtlas_mfderiv_ne_zero_of_chart_gradients hD κ hκ hImm e he A hPatch hRead
    u (fun i => correctedChartFunction (J i) (bg i)) huRead (fun i x hx => by
      have hClosed := correctedClosedGradient_nonvanishing_of_cubicGraphBound hh r i (J i)
        (bg i) (P i) (a i) hC hKjet hr (hJ i) (hApprox i) (hFloor i) (hP i) hGap
      have hFirst := correctedChartFunction_hasGradientAt (J i) le_rfl hh x hx (hbgD i x hx)
      exact ⟨hFirst.differentiableAt, fun hz => (hClosed ⟨x, subset_closure hx⟩).2
        (hFirst.gradient.symm.trans hz)⟩)
  exact ⟨u, hu, huRead, contMDiff_one_traceRepresentative j hj hjD hu,
    mfderiv_ne_zero_traceRepresentative j hj hjImm hjD hu hNonzero⟩

#print axioms exists_correctedTrace_contMDiff_one_nonvanishing
end PLaplaceGenus.Wolff
