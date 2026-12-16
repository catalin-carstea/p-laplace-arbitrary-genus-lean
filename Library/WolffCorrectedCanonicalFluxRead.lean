import WolffIntrinsicDevelopedCovector

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti Matrix
open scoped Manifold ContDiff Gradient Topology ENNReal Matrix Distributions

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The common physical corrected representative gives the canonical
intrinsic developed covector in each exact inverse sheet. -/
theorem developingAtlas_canonicalCovector_read
    {D : Opens M} (hD : Nonempty D) {ν : Measure D}
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) 1 κ) (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (u : M → ℝ) (g : ι → E → ℝ)
    (hChart : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u (A.read i x) = g i x)
    (hGrad : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → DifferentiableAt ℝ (g i) x)
    (i : ι) {x : E} (hx : x ∈ ((e i).subtypeRestr hD).target) :
    developedIntrinsicCovector κ u (A.read i x) = WithLp.ofLp (gradient (g i) x) := by
  have hxe : x ∈ (e i).target := by
    have h := hx
    rw [developingBranch_subtypeRestr_target] at h
    exact h.1
  let y : M := A.read i x
  have hy : y ∈ (e i).source := by
    rw [show y = (e i).symm x from hRead i x hx]
    exact (e i).map_target hxe
  have hyD : y ∈ (D : Set M) := (A.read i x).property
  have hyκ : κ y = x := by
    rw [← he i hy, show y = (e i).symm x from hRead i x hx, (e i).right_inv hxe]
  have hEq : u =ᶠ[nhds y] g i ∘ κ := by
    filter_upwards [(e i).open_source.mem_nhds hy, D.isOpen.mem_nhds hyD] with z hz hzD
    have hz' : (⟨z, hzD⟩ : D) ∈ ((e i).subtypeRestr hD).source := by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hz
    have hT := ((e i).subtypeRestr hD).map_source hz'
    change (e i) z ∈ ((e i).subtypeRestr hD).target at hT
    have hBack : (A.read i ((e i) z) : M) = z :=
      (hRead i _ hT).trans ((e i).left_inv hz)
    have hAt := hChart i _ hT
    change u (A.read i ((e i) z) : M) = g i ((e i) z) at hAt
    rw [hBack, he i hz] at hAt
    exact hAt
  have hd : DifferentiableAt ℝ (g i) (κ y) := by
    rw [hyκ]
    exact hGrad i x hx
  have h := developedIntrinsicCovector_eq_of_eventuallyEq κ hImm u (g i) (x := y)
    ((hκ y).mdifferentiableAt (by decide)) hd hEq
  rw [hyκ] at h
  exact h

/-- The local weighted weak chart equations give the intrinsic weak law
of that very scalar corrected function. Its tangent flux is computed
from its actual differential in the dual developing frame. -/
theorem developingAtlas_intrinsic_weak_of_canonical_chart_tests
    {α : Type*} [T2Space M] [BorelSpace M] [Fintype ι] [SigmaCompactSpace M] [IsManifold I ∞ M]
    (c : α → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    {D : Opens M} (hD : Nonempty D) (hInterior : (D : Set M) ⊆ (𝓡∂ 2).interior M)
    {ν : Measure D}
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ) (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (u : M → ℝ) (g : ι → E → ℝ)
    (hChart : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u (A.read i x) = g i x)
    (hGrad : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → DifferentiableAt ℝ (g i) x)
    (p : ℝ) (hp : 1 < p) (B : M → Mat₂) (σ : M → ℝ)
    (hB : ∀ y : D, (B y).PosDef) (hσ : ∀ y : D, 0 < σ y)
    (hInt : ∀ φ : SurfaceCompactSmoothTests (D : Set M),
      Integrable (fun y : D => (show ℝ from mfderiv I 𝓘(ℝ, ℝ) φ.val (y : M)
        (developedIntrinsicMetricFlux κ p B σ (developedIntrinsicCovector κ u) y))) ν)
    (hTest : ∀ i (f : 𝓓(developingBranchDomain ((e i).subtypeRestr hD), ℝ)),
      (∫ x in ((e i).subtypeRestr hD).target, fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (σ (A.read i x)) (B (A.read i x)))
          (WithLp.ofLp (gradient (g i) x))))) = 0)
    (φ : SurfaceCompactSmoothTests (D : Set M)) :
    (∫ y : D, (show ℝ from mfderiv I 𝓘(ℝ, ℝ) φ.val (y : M)
      (developedIntrinsicMetricFlux κ p B σ (developedIntrinsicCovector κ u) y)) ∂ν) = 0 := by
  let w := developedIntrinsicCovector κ u
  let V (y : D) := developedIntrinsicMetricFlux κ p B σ w y
  let F (i : ι) (x : E) := WithLp.toLp 2
    (pChartFlux p (weightedPChartMatrix p (σ (A.read i x)) (B (A.read i x)))
      (WithLp.ofLp (gradient (g i) x)))
  refine developingAtlas_intrinsic_weak_of_subdomain_chart_tests c hc hCov hD hInterior
    κ hκ hImm e he A hPatch hRead V F ?_ hInt hTest φ
  intro i
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E))
    ((e i).subtypeRestr hD).open_target.measurableSet] with x hx
  have hw : w (A.read i x) = WithLp.ofLp (gradient (g i) x) :=
    developingAtlas_canonicalCovector_read hD κ (hκ.of_le (by simp)) hImm e he A hRead u g
      hChart hGrad i hx
  change WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (σ (A.read i x)) (B (A.read i x)))
      (WithLp.ofLp (gradient (g i) x))) = _
  rw [← hw]
  exact weightedChartFlux_eq_intrinsicRead κ hImm p hp B σ w (A.read i x)
    (hσ (A.read i x)) (hB (A.read i x))

#print axioms developingAtlas_canonicalCovector_read
#print axioms developingAtlas_intrinsic_weak_of_canonical_chart_tests
end PLaplaceGenus.Wolff
