import HolomorphicTraceFirstLocal
import ConformalMapSmoothnessPushIn

/-!
# Lemma 9: `HolomorphicTraceCGOSegmentPremise` from surface-1 data and the surface-2 strip data

* `SecondIsothermalAt` : the surface-2 isothermal reading `e ∘ chartComplexIso` is differentiable
  at `q` with conformal (for `normalizedDensity C₂`) orientation-preserving derivative.
* `exists_secondSurface_isothermalReading_ball'` : `exists_secondSurface_isothermalReading_ball`
  also exporting the smoothness of the reading on the open set `U`.
* `exists_secondSurface_segmentFields_near_ball'` : `exists_secondSurface_segmentFields_near_ball`
  for `FirstSurfaceSegmentData`, exporting the isothermal chart on an open `U` of the chart plane
  (not only along the face), as needed to build the surface-2 strip chart.
* `FirstSurfaceSegmentPremise` (residual, surface 1) and `SecondSurfaceStripPremise` (residual,
  surface-2 strip chart with the weighted bound `StripWeightedBound` of Lemma 7).
* `holomorphicTraceCGOSegmentPremise_of_weighted` : the segment premise of (C) from them.
* `conformalRecoveryPremiseDN_of_weighted` : the B5a caller.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- The surface-2 reading `e ∘ chartComplexIso` is isothermal for `normalizedDensity C₂` at `q`. -/
def SecondIsothermalAt (C₂ : SurfaceConductivityDensity c) (k : ι) (e : ℂ ≃ₜ ℂ) (q : E) : Prop :=
  HasFDerivAt (fun y => e (chartComplexIso y)) (isothermalReadingDeriv e q) q ∧
    0 < (chartComplexJacobian (isothermalReadingDeriv e q)).det ∧
    chartComplexJacobian (isothermalReadingDeriv e q) * normalizedDensity (C₂.coeff k q) *
        (chartComplexJacobian (isothermalReadingDeriv e q))ᵀ =
      (chartComplexJacobian (isothermalReadingDeriv e q)).det • (1 : Mat₂)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    [Fintype ι]
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

omit [Fintype ι] in
include hc horient in
/-- **Surface-2 isothermal chart reading near any face-ball point, smooth on an open set.** -/
theorem exists_secondSurface_isothermalReading_ball' (C₂ : SurfaceConductivityDensity c)
    (h₂ : C₂.IsSmooth c) (k : ι) {x₀ : ℝ} (hx₀ : x₀ ∈ stripWindow (c k)) :
    ∃ U : Set E, IsOpen U ∧ stripToFace (x₀, 0) ∈ U ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧
      ContDiff ℝ 1 e.symm ∧ ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U ∧
      ∀ q ∈ U ∩ (c k).coordinateClosure, SecondIsothermalAt C₂ k e q := by
  obtain ⟨hqb, hq0⟩ := stripToFace_mem_ball_and_zero hx₀
  set q := stripToFace (x₀, 0)
  obtain ⟨r, hr, hsub⟩ := exists_subChart_radius (c k) hqb
  let q' : EuclideanHalfSpace 2 := ⟨q, hq0.ge⟩
  let d := (c k).subChartAt q' r hr hsub
  obtain ⟨x, hx, hxB, hxq⟩ := (c k).exists_innerSource_subChartAt (hc k) q' r hr hsub hq0
  have hdK : d.coordinateClosure ⊆ (c k).coordinateClosure :=
    (c k).subChartAt_coordinateClosure_subset q' r hr hsub
  let N := C₂.normalized h₂ hc horient
  have hN := SurfaceConductivityDensity.normalized_isSmooth hc horient C₂ h₂
  obtain ⟨U, hU, hqU, e, he, hes, hsm, hiso⟩ :=
    d.exists_smooth_isothermalChart_at_innerBoundary (hc k) x hx hxB (A := N.coeff k)
      (fun i l => (hN k i l).mono hdK) (fun y hy => N.posDef k y (hdK hy))
      (fun y hy => SurfaceConductivityDensity.normalized_det hc horient C₂ h₂ k y (hdK hy))
  simp only at hqU
  rw [hxq] at hqU
  refine ⟨U ∩ ball q r, hU.inter isOpen_ball, ⟨hqU, mem_ball_self hr⟩, e, he, hes,
    hsm.mono inter_subset_left, fun y hy => ?_⟩
  have hy' : y ∈ U ∩ d.coordinateClosure :=
    ⟨hy.1.1, (c k).mem_subChartAt_coordinateClosure q' r hr hsub hy.2 hy.1.2⟩
  obtain ⟨hdet, hP⟩ := hiso y hy'
  unfold SecondIsothermalAt
  rw [chartComplexJacobian_isothermalReadingDeriv]
  set P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
  refine ⟨?_, hdet, ?_⟩
  · exact (he.differentiable one_ne_zero (chartComplexIso y)).hasFDerivAt.comp y
      chartComplexIso.toContinuousLinearEquiv.hasFDerivAt
  · have h := congrArg (fun A : Mat₂ => P.det • A) hP
    simp only [smul_smul, mul_inv_cancel₀ hdet.ne', one_smul] at h
    exact h

include hc horient in
/-- **The surface-2 fields of Lemma 9 near any point of the chart face, for surface-1 data.**
As `exists_secondSurface_segmentFields_near_ball`, exporting the smooth isothermal chart on an
open set `U` of the chart plane containing the face points of `W`. -/
theorem exists_secondSurface_segmentFields_near_ball' [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) (k : ι) {x₀ : ℝ}
    (hx₀ : x₀ ∈ stripWindow (c k)) :
    ∃ U : Set E, IsOpen U ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U ∧
      (∀ q ∈ U ∩ (c k).coordinateClosure, SecondIsothermalAt C₂ k e q) ∧
      ∃ W ∈ 𝓝 x₀, (∀ x ∈ W, x ∈ stripWindow (c k) ∧ stripToFace (x, 0) ∈ U) ∧
      ∀ a b : ℝ, Icc a b ⊆ W → ∀ {f g : M → ℝ} (D₁ : FirstSurfaceSegmentData k C₁ f g a b),
        Nonempty (SecondSurfaceSegmentFields k C₁ C₂ (fun y => e (chartComplexIso y)) a b
          D₁.σ D₁.F D₁.s D₁.r D₁.γ D₁.γ') := by
  obtain ⟨U, hU, hqU, e, he, hes, hsm, hiso⟩ :=
    exists_secondSurface_isothermalReading_ball' hc horient C₂ h₂ k hx₀
  let W : Set ℝ := (fun x => stripToFace (x, 0)) ⁻¹' U ∩ stripWindow (c k)
  have hW : W ∈ 𝓝 x₀ :=
    ((hU.preimage contDiff_stripToFace_face.continuous).inter
      (isOpen_stripWindow (c k))).mem_nhds ⟨hqU, hx₀⟩
  have hWK : ∀ x ∈ W, stripToFace (x, 0) ∈ U ∩ (c k).coordinateClosure := fun x hx =>
    ⟨hx.1, face_mem_coordinateClosure k hx.2⟩
  refine ⟨U, hU, e, he, hes, hsm, hiso, W, hW, fun x hx => ⟨hx.2, hx.1⟩, fun a b hab => ?_⟩
  intro f g D₁
  have hwin : Icc a b ⊆ stripWindow (c k) := fun x hx => (hab hx).2
  have hUK : ∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U ∩ (c k).coordinateClosure := fun x hx =>
    hWK x (hab hx)
  exact exists_secondSurface_segmentFields_ball hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN k
    hwin D₁.hΦ₁ D₁.hdet₁ D₁.hP₁ D₁.hγΦ D₁.hγ'D D₁.hsγ D₁.hu₁ D₁.hw₁ D₁.hdivu₁ D₁.hdivw₁
    (fun ε t x hx => D₁.differentiableAt_v₁ ε t hx) D₁.hread₁
    (Φ₂ := fun y => e (chartComplexIso y))
    (D₂ := fun x => isothermalReadingDeriv e (stripToFace (x, 0)))
    (fun x hx => (hiso _ (hUK x hx)).1) (fun x hx => (hiso _ (hUK x hx)).2.1.ne')
    (fun x hx => (hiso _ (hUK x hx)).2.2)
    (secondSurfaceComplexReading_of_homeomorph_ball hc k hes hwin)

/-- **Residual hypothesis (surface 1 of Lemma 9).** In every configuration of (C), every face
point of every chart has a neighbourhood such that every nondegenerate segment in it carries
surface-1 data (`FirstSurfaceSegmentData`) for the claim for `F` (`(f, g) = (l, h)`) and for the
claim for `-iF` (`(f, g) = (-h, l)`). -/
def FirstSurfaceSegmentPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c), C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
        IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
        (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
            (u : R₁.img → ℂ) (R₁.homeo b)) →
        ∀ k, ∀ x ∈ stripWindow (c k), ∃ W ∈ 𝓝 x, ∀ a b : ℝ, a < b → Icc a b ⊆ W →
          Nonempty (FirstSurfaceSegmentData k C₁ l h a b) ∧
          Nonempty (FirstSurfaceSegmentData k C₁ (fun z => -h z) l a b)

/-- **Residual hypothesis (surface-2 strip chart and Lemma 7).** For every smooth `C₂`-harmonic
`g`, every smooth isothermal surface-2 reading `e ∘ chartComplexIso` on an open `U` of the chart
plane of `c k` (as produced by `exists_secondSurface_segmentFields_near_ball'`), every
nondegenerate face segment with face points in `U`, every surface-1 data `D₁` for the claim for
`g` and surface-2 fields `D₂` for them: surface-2 strip chart data for `g` along the arc of `D₂`,
whose chart readings of the surface-2 solutions satisfy the weighted bound of Lemma 7
(`StripWeightedBound`). -/
def SecondSurfaceStripPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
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
          D₁.σ D₁.F D₁.s D₁.r D₁.γ D₁.γ'),
        ∃ S : SecondSurfaceStripData (c k) (fun q => normalizedDensity (C₂.coeff k q)) g a b
            D₂.γ₂ D₂.γ₂' D₂.s₂ D₂.v₂,
          StripWeightedBound a b S.η S.Z S.H S.sR S.v

/-- **The segment premise of (C) from the surface-1 data and the surface-2 strip data with the
weighted bound** (and a root chart on the boundary). -/
theorem holomorphicTraceCGOSegmentPremise_of_weighted [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfaceSegmentPremise c)
    (h2 : SecondSurfaceStripPremise c) : HolomorphicTraceCGOSegmentPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨W₁, hW₁, hD₁⟩ := h1 hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨U, hU, e, he, hes, hsm, hiso, W₂, hW₂, hW₂U, hF₂⟩ :=
    exists_secondSurface_segmentFields_near_ball' hA.mem_atlas hA.orient hcover root hroot
      C₁ C₂ h₁ h₂ hDN k hx
  obtain ⟨a, b, hab, hxab, hsub⟩ := exists_Icc_subset_of_mem_nhds (inter_mem hW₁ hW₂)
  have hwin : Icc a b ⊆ stripWindow (c k) := fun y hy => (hW₂U y (hsub hy).2).1
  have hfU : ∀ y ∈ Icc a b, stripToFace (y, 0) ∈ U := fun y hy => (hW₂U y (hsub hy).2).2
  obtain ⟨⟨D₁⟩, ⟨D₁'⟩⟩ := hD₁ a b hab fun y hy => (hsub hy).1
  have hsub₂ : Icc a b ⊆ W₂ := fun y hy => (hsub hy).2
  obtain ⟨D₂⟩ := hF₂ a b hsub₂ D₁
  obtain ⟨D₂'⟩ := hF₂ a b hsub₂ D₁'
  obtain ⟨S, hS⟩ := h2 hA hcover hbd C₁ C₂ h₁ h₂ hDN h hh hhh k U e hU he hes hsm hiso a b hab
    hwin hfU l D₁ D₂
  obtain ⟨S', hS'⟩ := h2 hA hcover hbd C₁ C₂ h₁ h₂ hDN l hl hlh k U e hU he hes hsm hiso a b hab
    hwin hfU (fun z => -h z) D₁' D₂'
  exact ⟨⟨a, b, hab, Ioo_subset_Icc_self hxab, hwin, holomorphicTraceCGOSegment_of_data D₁ D₂ S hS⟩,
    ⟨a, b, hab, Ioo_subset_Icc_self hxab, hwin, holomorphicTraceCGOSegment_of_data D₁' D₂' S' hS'⟩⟩

/-- **B5a caller** from the surface-1 data, the surface-2 strip data with the weighted bound of
Lemma 7, and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_weighted [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfaceSegmentPremise c)
    (h2 : SecondSurfaceStripPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_claim_root hc horient root hroot
    (holomorphicTraceClaimPremise_of_cgoSegments
      (holomorphicTraceCGOSegmentPremise_of_weighted root hroot h1 h2))

/-- **Residual hypothesis (surface 1 of Lemma 9, local CGO form).** In every configuration of (C),
at every face point of every chart, local CGO families of surface 1 in a `C¹` chart reading
(`FirstSurfaceLocalCGO`) for the claim for `F` (`(f, g) = (l, h)`) and for the claim for `-iF`
(`(f, g) = (-h, l)`). -/
def FirstSurfaceLocalCGOPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c), C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
        IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
        (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
            (u : R₁.img → ℂ) (R₁.homeo b)) →
        ∀ k, ∀ x ∈ stripWindow (c k),
          Nonempty (FirstSurfaceLocalCGO k C₁ l h x) ∧
          Nonempty (FirstSurfaceLocalCGO k C₁ (fun z => -h z) l x)

/-- The segment form of the surface-1 premise from local CGO families. -/
theorem firstSurfaceSegmentPremise_of_localCGO [CompactSpace M] [ConnectedSpace M]
    (hP : FirstSurfaceLocalCGOPremise c) : FirstSurfaceSegmentPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨⟨L⟩, ⟨L'⟩⟩ := hP hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨W, hW, hD⟩ := exists_nhds_firstSurfaceSegmentData L
  obtain ⟨W', hW', hD'⟩ := exists_nhds_firstSurfaceSegmentData L'
  exact ⟨W ∩ W', inter_mem hW hW', fun a b hab hsub =>
    ⟨hD a b hab fun y hy => (hsub hy).1, hD' a b hab fun y hy => (hsub hy).2⟩⟩

/-- **B5a caller from local CGO families of surface 1**, the surface-2 strip data with the
weighted bound of Lemma 7, and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_localCGO [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfaceLocalCGOPremise c)
    (h2 : SecondSurfaceStripPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_weighted hc horient root hroot
    (firstSurfaceSegmentPremise_of_localCGO h1) h2

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_secondSurface_isothermalReading_ball'
#print axioms PLaplaceGenus.exists_secondSurface_segmentFields_near_ball'
#print axioms PLaplaceGenus.holomorphicTraceCGOSegmentPremise_of_weighted
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_weighted
#print axioms PLaplaceGenus.firstSurfaceSegmentPremise_of_localCGO
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_localCGO
