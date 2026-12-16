import HolomorphicTraceFirstStrip
import WeightedSecondBound

/-!
# Lemma 9: the strip weighted bound from Lemma 7 and the boundary estimate

The strip form `StripWeightedBound` (used by `exists_segment_strip_coeff''`) follows from the
surface form `SecondSolutionWeightedBound MY Φ` of `WeightedSecondBound` (Lemma 7 for the second
solution, `Φ = e^{-εth} s₂ |dv₂|_{g₂}` on a compact `MY` of a Riemann surface) by a geometric
comparison of the chart reading with `Φ` (`weighted_strip_bound_of_lemma7`). The surface form in
turn follows from the boundary estimate `SecondBoundaryBound MY Φ` by Lemma 7
(`FiniteRankCorrection.second_solution_weighted_bound_of_complex`), recorded here as the field
`hL7` of `StripLemma7Data`.

* `StripLemma7Data` : the surface `Y ⊇ MY`, the Lemma 7 quantity `Φ`, the map `ψ` of the strip
  rectangle into `MY`, the comparison constant `Cg`, and the Lemma 7 implication.
* `stripWeightedBound_of_lemma7Data` : `StripWeightedBound` from such data and
  `SecondBoundaryBound`.
* `StripLemma7Premise` (residual) : such data with `SecondBoundaryBound`, for every analytic data.
* `conformalRecoveryPremiseDN_of_boundaryBound` : the B5a caller.
-/

noncomputable section
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

local notation "E" => ChartPlane

/-- **Lemma 7 data for the strip chart.** A topological space `Y` with a set `MY`, the Lemma 7
quantity `Φ ε t` on `Y`, a map `ψ` of the strip rectangle `Icc a b ×ˢ Icc 0 η` into `MY` with the
chart comparison `e^{-εt Re H(Z p)} sR(Z p) |Dv ε t (Z p)| ≤ Cg Φ ε t (ψ p)`, and the conclusion
of Lemma 7 (`SecondBoundaryBound MY Φ → SecondSolutionWeightedBound MY Φ`, as provided by
`FiniteRankCorrection.second_solution_weighted_bound_of_complex`). -/
structure StripLemma7Data (a b η : ℝ) (Z : ℝ × ℝ → ℂ) (H : ℂ → ℂ) (sR : ℂ → ℝ)
    (v : ℝ → ℝ → ℂ → ℂ) : Type (u + 1) where
  Y : Type u
  topY : TopologicalSpace Y
  MY : Set Y
  Φ : ℝ → ℝ → Y → ℝ
  ψ : ℝ × ℝ → Y
  Cg : ℝ
  hCg : 0 ≤ Cg
  hψ : ∀ p ∈ Icc a b ×ˢ Icc 0 η, ψ p ∈ MY
  hread : ∀ ε t, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
    Real.exp (-((ε * t) * (H (Z p)).re)) * (sR (Z p) * ‖fderiv ℝ (v ε t) (Z p)‖) ≤
      Cg * Φ ε t (ψ p)
  hL7 : @SecondBoundaryBound Y topY MY Φ → SecondSolutionWeightedBound MY Φ

/-- **The strip weighted bound from Lemma 7 and the boundary estimate.** -/
theorem stripWeightedBound_of_lemma7Data {a b η : ℝ} {Z : ℝ × ℝ → ℂ} {H : ℂ → ℂ}
    {sR : ℂ → ℝ} {v : ℝ → ℝ → ℂ → ℂ} (L : StripLemma7Data.{u} a b η Z H sR v)
    (hbd : @SecondBoundaryBound L.Y L.topY L.MY L.Φ) : StripWeightedBound a b η Z H sR v := by
  obtain ⟨C₀, hC⟩ := L.hL7 hbd
  refine ⟨L.Cg * C₀, fun ε hε => ?_⟩
  filter_upwards [hC ε hε] with t ht p hp
  calc _ ≤ L.Cg * L.Φ ε t (L.ψ p) := L.hread ε t p hp
    _ ≤ L.Cg * (C₀ * t) := mul_le_mul_of_nonneg_left (ht _ (L.hψ p hp)) L.hCg
    _ = L.Cg * C₀ * t := by ring

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **Residual hypothesis (Lemma 7 data and the boundary estimate).** In the situation of
`StripWeightedBoundPremise`, for every analytic data `A`: Lemma 7 data for the strip chart of `A`
(a surface `Y`, typically the CGO surface `ConformalOpen hA Q₂` with `MY = ψ(M)`, the quantity
`Φ = e^{-εth} s₂ |dv₂|_{g₂}`, the chart comparison and the Lemma 7 implication) together with the
boundary estimate `SecondBoundaryBound MY Φ`. -/
def StripLemma7Premise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c), C₁.IsSmooth c → C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ g : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g → IsChartHarmonic c C₂ g →
      ∀ (k : ι) (U : Set E) (e : ℂ ≃ₜ ℂ), IsOpen U → ContDiff ℝ 1 e → ContDiff ℝ 1 e.symm →
        ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U →
        (∀ q ∈ U ∩ (c k).coordinateClosure, SecondIsothermalAt C₂ k e q) →
      ∀ a b : ℝ, a < b → Icc a b ⊆ stripWindow (c k) →
        (∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U) →
      ∀ (f : M → ℝ) (D₁ : FirstSurfaceSegmentData k C₁ f g a b)
        (D₂ : SecondSurfaceSegmentFields k C₁ C₂ (fun y => e (chartComplexIso y)) a b
          D₁.σ D₁.F D₁.s D₁.r D₁.γ D₁.γ')
        (A : SecondSurfaceAnalyticData (c k) (fun q => normalizedDensity (C₂.coeff k q)) g
          a b (fun y => e (chartComplexIso y)) D₂.γ₂ D₂.s₂ D₂.u₂ D₂.w₂),
        ∃ L : StripLemma7Data.{u} a b A.η₀ (fun p => e (chartComplexIso (stripToFace p)))
            A.H A.sR A.v,
          @SecondBoundaryBound L.Y L.topY L.MY L.Φ

/-- `StripWeightedBoundPremise` from Lemma 7 data and the boundary estimate. -/
theorem stripWeightedBoundPremise_of_lemma7 [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (h : StripLemma7Premise c) : StripWeightedBoundPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN g hg hgh k U e hU he hes hsm hiso a b hab hwin hfU f D₁ D₂ A
  obtain ⟨L, hL⟩ := h hA hcover hbd C₁ C₂ h₁ h₂ hDN g hg hgh k U e hU he hes hsm hiso a b hab
    hwin hfU f D₁ D₂ A
  exact stripWeightedBound_of_lemma7Data L hL

/-- **The segment premise of (C)** from local CGO families of surface 1, the surface-2 analytic
data, Lemma 7 data with the boundary estimate `SecondBoundaryBound`, and a root chart. -/
theorem holomorphicTraceCGOSegmentPremise_of_boundaryBound [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (root : ι) (hroot : (c root).center.val 0 = 0)
    (h1 : FirstSurfaceLocalCGOPremise c) (hAn : SecondSurfaceAnalyticPremise c)
    (hL : StripLemma7Premise c) : HolomorphicTraceCGOSegmentPremise c :=
  holomorphicTraceCGOSegmentPremise_of_localCGO root hroot h1 hAn
    (stripWeightedBoundPremise_of_lemma7 hL)

/-- **B5a caller** from local CGO families of surface 1, the surface-2 analytic data, Lemma 7
data with the boundary estimate `SecondBoundaryBound`, and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_boundaryBound [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfaceLocalCGOPremise c)
    (hAn : SecondSurfaceAnalyticPremise c) (hL : StripLemma7Premise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_localCGO_analytic hc horient root hroot h1 hAn
    (stripWeightedBoundPremise_of_lemma7 hL)

end PLaplaceGenus

#print axioms PLaplaceGenus.stripWeightedBound_of_lemma7Data
#print axioms PLaplaceGenus.stripWeightedBoundPremise_of_lemma7
#print axioms PLaplaceGenus.holomorphicTraceCGOSegmentPremise_of_boundaryBound
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_boundaryBound
