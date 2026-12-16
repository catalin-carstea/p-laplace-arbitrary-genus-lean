import WeightedBoundaryFace
import WeightedBoundaryCGO
import HolomorphicTraceFirstWeighted

/-!
# Lemma 9, boundary step: assembly of `SecondBoundaryBound`

Step 3 of the boundary estimate `sup_{∂M} e^{-εth} |s₂ dv₂| ≤ c t` of Lemma 9.

* `secondBoundaryBound_of_comparison` : `SecondBoundaryBound MY Φ` from a frontier comparison
  `Φ ≤ Λ Ψ` and `Ψ ≤ c t` (abstract).
* `weighted_face_bound_transfer` : with the uniform constant `Λ₀` of
  `exists_face_covector_constant`, a weighted face bound `wt (‖du₁‖ + ‖dw₁‖) ≤ c₀ t` for surface-1
  solutions transfers to `wt (‖du₂‖ + ‖dw₂‖) ≤ Λ₀ c₀ t` for any surface-2 functions with the same
  boundary values and the same face currents.
* `exists_secondSolutions_weighted_face_bound` : the same for the surface-2 solutions produced by
  `exists_secondSolution_sameFaceCurrent_ball`.
* `StripLemma7FacePremise` (residual) and `stripLemma7Premise_of_face` : the consumer premise
  `StripLemma7Premise` from Lemma 7 data whose quantity `Φ` is dominated on the frontier of `MY`
  by the weighted face covectors of the surface-2 solutions, plus surface-1 solutions with the same
  boundary values and face currents that satisfy the weighted CGO face bound.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

/-- **Step 3, abstract assembly.** A frontier comparison `Φ ≤ Λ Ψ` with `Ψ ≤ c t` (eventually,
`ε = ±1`) gives the boundary estimate `SecondBoundaryBound MY Φ`. -/
theorem secondBoundaryBound_of_comparison {Y : Type*} [TopologicalSpace Y] {MY : Set Y}
    {Φ Ψ : ℝ → ℝ → Y → ℝ} {Λ c : ℝ} (hΛ : 0 ≤ Λ)
    (hcmp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ q ∈ frontier MY,
      Φ ε t q ≤ Λ * Ψ ε t q)
    (hΨ : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ q ∈ frontier MY, Ψ ε t q ≤ c * t) :
    SecondBoundaryBound MY Φ := by
  refine ⟨Λ * c, fun ε hε => ?_⟩
  filter_upwards [hcmp ε hε, hΨ ε hε] with t h1 h2 q hq
  calc Φ ε t q ≤ Λ * Ψ ε t q := h1 q hq
    _ ≤ Λ * (c * t) := mul_le_mul_of_nonneg_left (h2 q hq) hΛ
    _ = Λ * c * t := by ring

local notation "E" => ChartPlane

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- Equal face currents of two functions on every chart face of the chart balls. -/
def SameFaceCurrents (c : ι → RelativelyCompactSurfaceChart M)
    (C₁ C₂ : SurfaceConductivityDensity c) (v₁ v₂ : M → ℝ) : Prop :=
  ∀ j, ∀ y, chartProductCoordinates.symm (0, y) ∈ ball (c j).center.val (c j).radius →
    (C₁.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector v₁ (c j) (chartProductCoordinates.symm (0, y))) 0 =
      (C₂.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector v₂ (c j) (chartProductCoordinates.symm (0, y))) 0

/-- The weighted face quantity `wt (‖du‖ + ‖dw‖)` at the face point `(0, y)` of chart `k`. -/
def weightedFaceCovector (c : ι → RelativelyCompactSurfaceChart M) (wt : ι → ℝ → ℝ)
    (u w : M → ℝ) (k : ι) (y : ℝ) : ℝ :=
  wt k y * (‖surfaceChartCovector u (c k) (chartProductCoordinates.symm (0, y))‖ +
    ‖surfaceChartCovector w (c k) (chartProductCoordinates.symm (0, y))‖)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- **Transfer of the weighted face bound.** There is `Λ₀ ≥ 1` (depending on `C₁, C₂` only) such
that for families `u₁, w₁` (surface 1) and `u₂, w₂` (surface 2) of smooth functions with equal
boundary values and equal face currents, and weights `wt ≥ 0`, the weighted face bound
`wt (‖du₁‖ + ‖dw₁‖) ≤ c₀ t` implies `wt (‖du₂‖ + ‖dw₂‖) ≤ Λ₀ c₀ t`. -/
theorem weighted_face_bound_transfer (C₁ C₂ : SurfaceConductivityDensity c) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ (u₁ w₁ u₂ w₂ : ℝ → ℝ → M → ℝ) (wt : ℝ → ℝ → ι → ℝ → ℝ) (c₀ : ℝ),
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₁ ε t)) →
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ ε t)) →
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₂ ε t)) →
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ ε t)) →
      (∀ ε t, ∀ x ∈ (𝓡∂ 2).boundary M, u₂ ε t x = u₁ ε t x ∧ w₂ ε t x = w₁ ε t x) →
      (∀ ε t, SameFaceCurrents c C₁ C₂ (u₁ ε t) (u₂ ε t) ∧
        SameFaceCurrents c C₁ C₂ (w₁ ε t) (w₂ ε t)) →
      (∀ ε t k y, 0 ≤ wt ε t k y) →
      (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k y,
        chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
          weightedFaceCovector c (wt ε t) (u₁ ε t) (w₁ ε t) k y ≤ c₀ * t) →
      ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k y,
        chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
          weightedFaceCovector c (wt ε t) (u₂ ε t) (w₂ ε t) k y ≤ Λ₀ * c₀ * t := by
  obtain ⟨Λ₀, hΛ₀, hb⟩ := exists_face_covector_constant hc C₁ C₂
  refine ⟨Λ₀, hΛ₀, fun u₁ w₁ u₂ w₂ wt c₀ hu₁ hw₁ hu₂ hw₂ hbd hcur hwt h₁ ε hε => ?_⟩
  filter_upwards [h₁ ε hε] with t ht k y hy
  have hu := hb (u₁ ε t) (u₂ ε t) (hu₁ ε t) (hu₂ ε t) (fun x hx => (hbd ε t x hx).1)
    (hcur ε t).1 k y hy
  have hw := hb (w₁ ε t) (w₂ ε t) (hw₁ ε t) (hw₂ ε t) (fun x hx => (hbd ε t x hx).2)
    (hcur ε t).2 k y hy
  have h1 := ht k y hy
  unfold weightedFaceCovector at h1 ⊢
  calc wt ε t k y * (‖surfaceChartCovector (u₂ ε t) (c k) (chartProductCoordinates.symm (0, y))‖ +
        ‖surfaceChartCovector (w₂ ε t) (c k) (chartProductCoordinates.symm (0, y))‖)
      ≤ wt ε t k y * (Λ₀ * ‖surfaceChartCovector (u₁ ε t) (c k)
          (chartProductCoordinates.symm (0, y))‖ +
        Λ₀ * ‖surfaceChartCovector (w₁ ε t) (c k) (chartProductCoordinates.symm (0, y))‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hu hw) (hwt ε t k y)
    _ = Λ₀ * (wt ε t k y * (‖surfaceChartCovector (u₁ ε t) (c k)
          (chartProductCoordinates.symm (0, y))‖ +
        ‖surfaceChartCovector (w₁ ε t) (c k) (chartProductCoordinates.symm (0, y))‖)) := by ring
    _ ≤ Λ₀ * (c₀ * t) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = Λ₀ * c₀ * t := by ring

variable (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **The surface-2 solutions with the weighted face bound.** For surface-1 solution families
`u₁, w₁` (e.g. the real and imaginary parts of the CGO of surface 1, divided by `s`) with the
weighted face bound `wt (‖du₁‖ + ‖dw₁‖) ≤ c₀ t`, the surface-2 solutions of
`exists_secondSolution_sameFaceCurrent_ball` (smooth, `C₂`-harmonic, same boundary values)
satisfy `wt (‖du₂‖ + ‖dw₂‖) ≤ Λ₀ c₀ t`, with `Λ₀` depending on `C₁, C₂` only. -/
theorem exists_secondSolutions_weighted_face_bound [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ (u₁ w₁ : ℝ → ℝ → M → ℝ) (wt : ℝ → ℝ → ι → ℝ → ℝ) (c₀ : ℝ),
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₁ ε t)) →
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ ε t)) →
      (∀ ε t, ∀ k, ∀ q ∈ (c k).domain,
        chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector (u₁ ε t) (c k) x) q = 0) →
      (∀ ε t, ∀ k, ∀ q ∈ (c k).domain,
        chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector (w₁ ε t) (c k) x) q = 0) →
      (∀ ε t k y, 0 ≤ wt ε t k y) →
      (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k y,
        chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
          weightedFaceCovector c (wt ε t) (u₁ ε t) (w₁ ε t) k y ≤ c₀ * t) →
      ∃ u₂ w₂ : ℝ → ℝ → M → ℝ,
        (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₂ ε t) ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ ε t)) ∧
        (∀ ε t, ∀ k, ∀ q ∈ (c k).domain,
          chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector (u₂ ε t) (c k) x) q = 0 ∧
          chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector (w₂ ε t) (c k) x) q = 0) ∧
        (∀ ε t, ∀ x ∈ (𝓡∂ 2).boundary M, u₂ ε t x = u₁ ε t x ∧ w₂ ε t x = w₁ ε t x) ∧
        ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k y,
          chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
            weightedFaceCovector c (wt ε t) (u₂ ε t) (w₂ ε t) k y ≤ Λ₀ * c₀ * t := by
  obtain ⟨Λ₀, hΛ₀, hT⟩ := weighted_face_bound_transfer hc C₁ C₂
  refine ⟨Λ₀, hΛ₀, fun u₁ w₁ wt c₀ hu₁ hw₁ hdu₁ hdw₁ hwt hb => ?_⟩
  choose u₂ hu₂ hdu₂ hbu hcu using fun ε t =>
    exists_secondSolution_sameFaceCurrent_ball hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN
      (hu₁ ε t) (hdu₁ ε t)
  choose w₂ hw₂ hdw₂ hbw hcw using fun ε t =>
    exists_secondSolution_sameFaceCurrent_ball hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN
      (hw₁ ε t) (hdw₁ ε t)
  exact ⟨u₂, w₂, fun ε t => ⟨hu₂ ε t, hw₂ ε t⟩, fun ε t k q hq => ⟨hdu₂ ε t k q hq,
    hdw₂ ε t k q hq⟩, fun ε t x hx => ⟨hbu ε t x hx, hbw ε t x hx⟩,
    hT u₁ w₁ u₂ w₂ wt c₀ hu₁ hw₁ hu₂ hw₂ (fun ε t x hx => ⟨hbu ε t x hx, hbw ε t x hx⟩)
      (fun ε t => ⟨hcu ε t, hcw ε t⟩) hwt hb⟩

omit hc horient

/-- **Residual for `StripLemma7Premise`, after the face linear algebra.** In the situation of
`StripLemma7Premise`: Lemma 7 data `L` for the strip chart, surface-1 smooth families `u₁, w₁`
whose boundary values and face currents are those of the surface-2 solutions `D₂.u₂, D₂.w₂`, weights
`wt ≥ 0` with the weighted CGO face bound `wt (‖du₁‖ + ‖dw₁‖) ≤ c₀ t` (eventually, `ε = ±1`), and the
frontier comparison: every frontier point `q` of `L.MY` is controlled by a chart face point,
`L.Φ ε t q ≤ Cg wt (‖du₂‖ + ‖dw₂‖)`. -/
def StripLemma7FacePremise (c : ι → RelativelyCompactSurfaceChart M)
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
        ∃ (L : StripLemma7Data.{u} a b A.η₀ (fun p => e (chartComplexIso (stripToFace p)))
            A.H A.sR A.v) (u₁ w₁ : ℝ → ℝ → M → ℝ) (wt : ℝ → ℝ → ι → ℝ → ℝ) (Cg c₀ : ℝ),
          0 ≤ Cg ∧
          (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₁ ε t)) ∧
          (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ ε t)) ∧
          (∀ ε t, ∀ x ∈ (𝓡∂ 2).boundary M, D₂.u₂ ε t x = u₁ ε t x ∧ D₂.w₂ ε t x = w₁ ε t x) ∧
          (∀ ε t, SameFaceCurrents c C₁ C₂ (u₁ ε t) (D₂.u₂ ε t) ∧
            SameFaceCurrents c C₁ C₂ (w₁ ε t) (D₂.w₂ ε t)) ∧
          (∀ ε t k y, 0 ≤ wt ε t k y) ∧
          (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k y,
            chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
              weightedFaceCovector c (wt ε t) (u₁ ε t) (w₁ ε t) k y ≤ c₀ * t) ∧
          ∀ ε t, ∀ q ∈ @frontier L.Y L.topY L.MY, ∃ k y,
            chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius ∧
              L.Φ ε t q ≤ Cg * weightedFaceCovector c (wt ε t) (D₂.u₂ ε t) (D₂.w₂ ε t) k y

/-- **`StripLemma7Premise` from the face residual**, by the face linear algebra
(`weighted_face_bound_transfer`: equal tangential components and equal conormal currents). -/
theorem stripLemma7Premise_of_face [CompactSpace M] [ConnectedSpace M]
    (h : StripLemma7FacePremise.{u} c) : StripLemma7Premise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN g hg hgh k U e hU he hes hsm hiso a b hab hwin hfU f D₁ D₂ A
  obtain ⟨L, u₁, w₁, wt, Cg, c₀, hCg, hu₁, hw₁, hbv, hcur, hwt, hb₁, hfr⟩ :=
    h hA hcover hbd C₁ C₂ h₁ h₂ hDN g hg hgh k U e hU he hes hsm hiso a b hab hwin hfU f D₁ D₂ A
  obtain ⟨Λ₀, hΛ₀, hT⟩ := weighted_face_bound_transfer hA.mem_atlas C₁ C₂
  have h₂b := hT u₁ w₁ D₂.u₂ D₂.w₂ wt c₀ hu₁ hw₁ D₂.hu₂ D₂.hw₂ hbv hcur hwt hb₁
  refine ⟨L, Cg * (Λ₀ * c₀), fun ε hε => ?_⟩
  filter_upwards [h₂b ε hε] with t ht q hq
  obtain ⟨k', y, hy, hq'⟩ := hfr ε t q hq
  calc L.Φ ε t q ≤ Cg * weightedFaceCovector c (wt ε t) (D₂.u₂ ε t) (D₂.w₂ ε t) k' y := hq'
    _ ≤ Cg * (Λ₀ * c₀ * t) := mul_le_mul_of_nonneg_left (ht k' y hy) hCg
    _ = Cg * (Λ₀ * c₀) * t := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.secondBoundaryBound_of_comparison
#print axioms PLaplaceGenus.weighted_face_bound_transfer
#print axioms PLaplaceGenus.exists_secondSolutions_weighted_face_bound
#print axioms PLaplaceGenus.stripLemma7Premise_of_face
