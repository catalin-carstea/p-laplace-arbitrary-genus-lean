import WolffCorrectedPhysicalTraceNonvanishing
import WolffOffCriticalAtlasNeighborhood
import WolffOffCriticalCorrectedInputs
import WolffOffCriticalClassicalRead

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti Matrix
open scoped Manifold ContDiff ENNReal Gradient Topology Distributions Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M N ι : Type*} [TopologicalSpace N] [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- The very same H⁴ correction gives an unconditional C³ neighborhood
of the physical trace and, under the remaining nonlinear finite-order
bootstrap, a smooth neighborhood with the same nonzero differential. -/
theorem exists_correctedTrace_offCritical_regularityNeighborhood
    (μ : Measure M) {D : Opens M} (hD : Nonempty D)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ) (hImm : ∀ x, Injective (Dκ κ x))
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
    (hbg₁ : ∀ i, ContDiffOn ℝ 1 (bg i) ((e i).subtypeRestr hD).target)
    (P : ∀ i, closure ((e i).subtypeRestr hD).target → E →L[ℝ] E)
    (a : ∀ i, closure ((e i).subtypeRestr hD).target → E)
    {c C K Kjet : ℝ} (hC : 0 ≤ C) (hKjet : 0 ≤ Kjet)
    (hr : normalizedSurfaceGraphNorm h r ≤ K * h ^ 3)
    (hJ : ∀ i x, ‖(J i).scaledDisplacement x‖ ≤ Kjet * normalizedSurfaceGraphNorm h r)
    (hApprox : ∀ i (x : closure ((e i).subtypeRestr hD).target),
      (h * Real.exp (-(x : E) 0 / h)) • P i x (gradient (bg i) x) = a i x)
    (hFloor : ∀ i x, c ≤ ‖a i x‖) (hP : ∀ i x, ‖P i x‖ ≤ C)
    (hGap : C * ((Kjet * K) * h ^ 3) < c)
    {p : ℝ} (hp : 1 < p) (γ : ι → E → ℝ) (G : ι → E → Mat₂)
    (hγ : ∀ i, ContDiffOn ℝ ∞ (γ i) ((e i).subtypeRestr hD).target)
    (hγ₀ : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → 0 < γ i x)
    (hG : ∀ i, ContDiffOn ℝ ∞ (G i) ((e i).subtypeRestr hD).target)
    (hG₀ : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (G i x).PosDef)
    (hWeak : ∀ i (φ : 𝓓(developingBranchDomain ((e i).subtypeRestr hD), ℝ)),
      (∫ x in ((e i).subtypeRestr hD).target, fderiv ℝ (φ : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ i x) (G i x))
          (WithLp.ofLp (∇ (correctedChartFunction (J i) (bg i)) x))))) = 0)
    (j : N → M) (hj : ContMDiff I I 1 j)
    (hjImm : ∀ x, Injective (mfderiv I I j x)) (hjD : ∀ x, j x ∈ D) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D ∧
      (∀ i x, x ∈ ((e i).subtypeRestr hD).target →
        u (A.read i x) = correctedChartFunction (J i) (bg i) x) ∧
      (∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) 3 u V ∧
        (∀ x ∈ V, Dₘ u x ≠ 0)) ∧
      (WeightedChartOffCriticalStep p →
        ∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u V ∧
          (∀ x ∈ V, Dₘ u x ≠ 0)) := by
  have hbgD (i : ι) (x : E) (hx : x ∈ ((e i).subtypeRestr hD).target) :
      DifferentiableAt ℝ (bg i) x :=
    (((hbg₁ i) x hx).contDiffAt (((e i).subtypeRestr hD).open_target.mem_nhds hx)).differentiableAt
      (by decide)
  have hCorrection := @exists_correctedTrace_contMDiff_one_nonvanishing M N ι _ _ _ _ _ _ _
    μ D hD κ (hκ.of_le (by simp)) hImm e (fun i => he i) A (fun i => hPatch i)
    (fun i x hx => hRead i x hx) (fun i k => hOverlap i k) h hh r (fun i => J i) u₀ hu₀ bg
    (fun i x hx => hbg i x hx) hbgD (fun i => P i) (fun i => a i) c C K Kjet hC hKjet hr
    (fun i x => hJ i x) (fun i x => hApprox i x) (fun i x => hFloor i x) (fun i x => hP i x)
    hGap j hj hjImm hjD
  refine Exists.elim hCorrection (fun u hData => ?_)
  let g (i : ι) := correctedChartFunction (J i) (bg i)
  let B (i : ι) (x : E) := weightedPChartMatrix p (γ i x) (G i x)
  have hOne : ∀ i, ContDiffOn ℝ 1 (g i) ((e i).subtypeRestr hD).target :=
    fun i => correctedChartFunction_contDiffOn_one hh (J i) (hbg₁ i)
  have hCoeff (i : ι) : ContDiffOn ℝ ∞ (B i) ((e i).subtypeRestr hD).target ∧
      ∀ x ∈ ((e i).subtypeRestr hD).target, (B i x).PosDef :=
    correctedWeightedPChartMatrix_smooth_posDef (p := p) (Ω := developingBranchDomain ((e i).subtypeRestr hD)) (hγ i) (hγ₀ i) (hG i) (hG₀ i)
  refine ⟨u, hData.1, hData.2.1, ?_, ?_⟩
  · exact exists_C3_offCriticalNeighborhood_of_developingAtlas_tests hD κ hκ hImm e he A hPatch
      hRead g (fun i x hx => hData.2.1 i x hx) hOne hp B
      (fun i => (hCoeff i).1.of_le (by simp)) (fun i x hx => (hCoeff i).2 x hx)
      (fun i φ => hWeak i φ) j hj hjD hData.2.2.2
  · intro step
    exact exists_smooth_offCriticalNeighborhood_of_developingAtlas_tests hD κ hκ hImm e he A hPatch
      hRead g (fun i x hx => hData.2.1 i x hx) hOne hp step B
      (fun i => (hCoeff i).1) (fun i x hx => (hCoeff i).2 x hx)
      (fun i φ => hWeak i φ) j hj hjD hData.2.2.2

#print axioms exists_correctedTrace_offCritical_regularityNeighborhood
end PLaplaceGenus.Wolff
