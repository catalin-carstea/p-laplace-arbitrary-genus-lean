import WolffCorrectedPhysicalRegNeighborhood
import WolffOffCriticalWeightedFiniteGain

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

/-- The exact corrected trace belongs to a smooth noncritical
neighborhood of the entire original physical surface. -/
theorem exists_correctedTrace_smooth_offCriticalNeighborhood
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
      (∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u V ∧
        (∀ x ∈ V, Dₘ u x ≠ 0)) := by
  have hNeighbors := @exists_correctedTrace_offCritical_regularityNeighborhood M N ι _ _ _ _ _ _ _
    μ D hD κ hκ hImm e (fun i => he i) A (fun i => hPatch i) (fun i x hx => hRead i x hx)
    (fun i k => hOverlap i k) h hh r (fun i => J i) u₀ hu₀ bg (fun i x hx => hbg i x hx)
    (fun i => hbg₁ i) (fun i => P i) (fun i => a i) c C K Kjet hC hKjet hr
    (fun i x => hJ i x) (fun i x => hApprox i x) (fun i x => hFloor i x) (fun i x => hP i x)
    hGap p hp γ G (fun i => hγ i) (fun i x hx => hγ₀ i x hx) (fun i => hG i)
    (fun i x hx => hG₀ i x hx) (fun i t => hWeak i t) j hj hjImm hjD
  refine Exists.elim hNeighbors (fun u hData => ?_)
  refine ⟨u, hData.1, ?_, hData.2.2.2 (weightedChartOffCriticalStep_of_exponent hp)⟩
  intro i x hx
  exact hData.2.1 i x hx

#print axioms exists_correctedTrace_smooth_offCriticalNeighborhood
end PLaplaceGenus.Wolff
