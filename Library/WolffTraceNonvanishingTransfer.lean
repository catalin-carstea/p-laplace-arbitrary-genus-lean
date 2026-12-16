import WolffCorrectedCanonicalFluxRead
import WolffTraceDevelopedFluxNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped Manifold ContDiff Gradient Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The exact chart gradients of the common corrected scalar control its
intrinsic nonvanishing throughout the developing atlas. -/
theorem developingAtlas_mfderiv_ne_zero_of_chart_gradients
    {D : Opens M} (hD : Nonempty D) {ν : Measure D}
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) 1 κ) (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (u : M → ℝ) (g : ι → E → ℝ)
    (hChart : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u (A.read i x) = g i x)
    (hGrad : ∀ i x, x ∈ ((e i).subtypeRestr hD).target →
      DifferentiableAt ℝ (g i) x ∧ gradient (g i) x ≠ 0) :
    ∀ y ∈ (D : Set M), Dₘ u y ≠ 0 := by
  intro y hy hZero
  let z : D := ⟨y, hy⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (A.covers (mem_univ z))
  have hs : z ∈ ((e i).subtypeRestr hD).source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source, ← hPatch]
    exact hi
  let x := (e i) y
  have hx : x ∈ ((e i).subtypeRestr hD).target := ((e i).subtypeRestr hD).map_source hs
  have hyS : y ∈ (e i).source := by
    have hr : z ∈ Subtype.val ⁻¹' (e i).source := hPatch i ▸ hi
    exact hr
  have hyR : (A.read i x : M) = y := (hRead i x hx).trans ((e i).left_inv hyS)
  have hCov := developingAtlas_canonicalCovector_read hD κ hκ hImm e he A hRead u g hChart
    (fun i x hx => (hGrad i x hx).1) i hx
  rw [hyR] at hCov
  have hn : developedIntrinsicCovector κ u y = 0 := by
    funext k
    unfold developedIntrinsicCovector surfaceDevelopingDualDerivative
    rw [hZero]
    rfl
  rw [hn] at hCov
  apply (hGrad i x hx).2
  apply WithLp.ofLp_injective
  exact hCov.symm

omit [MeasurableSpace M] in
/-- A same-dimensional smooth physical inclusion pulls a nonzero manifold
differential back to a nonzero differential, also at the boundary. -/
theorem mfderiv_ne_zero_traceRepresentative
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
    (j : M → N) (hj : ContMDiff I I 1 j)
    (hImm : ∀ x, Injective (mfderiv I I j x)) {D : Opens N} (hD : ∀ x, j x ∈ D)
    {u : N → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D)
    (hn : ∀ y ∈ (D : Set N), Dₘ u y ≠ 0) :
    ∀ x, Dₘ (u ∘ j) x ≠ 0 := by
  intro x hx
  have hU := ((hu (j x) (hD x)).contMDiffAt (D.isOpen.mem_nhds (hD x))).mdifferentiableAt (by decide)
  have hComp := mfderiv_comp x hU ((hj x).mdifferentiableAt (by decide))
  have hSurj : Surjective (mfderiv I I j x) := LinearMap.injective_iff_surjective.1 (hImm x)
  apply hn (j x) (hD x)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := hSurj v
  have hz : Dₘ (u ∘ j) x w = 0 := by rw [hx]; rfl
  exact (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L w) hComp).symm.trans hz

#print axioms developingAtlas_mfderiv_ne_zero_of_chart_gradients
#print axioms mfderiv_ne_zero_traceRepresentative
end PLaplaceGenus.Wolff
