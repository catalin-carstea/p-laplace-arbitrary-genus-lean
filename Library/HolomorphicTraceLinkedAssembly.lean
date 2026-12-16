import HolomorphicTraceLinkedFace
import HolomorphicTraceLinkedAnalytic

/-!
# Lemma 9: the linked assembly of B5a

`StripLemma7Premise` (in `HolomorphicTraceFirstWeighted`) quantifies over *arbitrary* surface-1
segment data `D₁` and surface-2 fields `D₂`; the surface-2 solutions in `D₂` are then only known
near the segment, while the weighted bound of Lemma 7 for them needs their boundary values on all
of `∂M`. Here the segment data are built from one global CGO family of surface 1 and the
`C₂`-solutions with *its* boundary values (Lemma 9 of the manuscript, lines 233–277):

* for each claim `(f, g)` and `ε = ±1`, `t`, `v₁(ε, t) = G.v (εt)` is the global CGO solution of
  surface 1 (`GlobalFirstCGO`: one family for the whole surface, local CGO readings at every face
  point with this same family); its weighted CGO bound on the inner chart faces follows by
  compactness (`global_face_bound_of_localCGO`);
* `v₂(ε, t)` is the `C₂`-solution with the boundary values and face currents of `v₁(ε, t)`
  (`exists_secondSolution_sameFaceCurrent_ball`);
* `D₁` and `D₂` are built from these same functions (`exists_nhds_firstSurfaceSegmentData_linked`,
  `exists_secondSurface_segmentFields_ball_linked`);
* the weighted face bound of `v₂` comes from that of `v₁` by the face linear algebra
  (`exists_face_covector_constant`: equal boundary values and equal face currents);
* Lemma 7 for surface 2 (`SecondLemma7ChartPremise`, fixed geometric data of surface 2 only)
  turns it into the interior chart bound, read in the strip chart through the surface-2 analytic
  data of the linked `v₂` (`secondSurfaceAnalyticData_of_isothermal_re`, with `Re H = g`) and the
  chart comparison `exists_strip_reading_comparison`, giving `StripWeightedBound`.

Residual hypotheses (each a statement about fixed data, not about arbitrary segment data):

* `GlobalFirstCGOPremise` : the global CGO families of surface 1 for the claims for `F` and `-iF`;
* `SecondLemma7ChartPremise` : Lemma 7 (the weighted maximum principle) for `C₂`-solutions in the
  chart covectors, `e^{-εtg}`-weighted.

`conformalRecoveryPremiseDN_of_globalCGO` : the B5a caller.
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

/-- The weighted chart quantity `e^{-εt g} (‖du‖ + ‖dw‖)` at the point `q` of chart `k`. -/
def chartWeightedCovector (c : ι → RelativelyCompactSurfaceChart M) (g : M → ℝ) (ε t : ℝ)
    (u w : M → ℝ) (k : ι) (q : E) : ℝ :=
  Real.exp (-((ε * t) * g ((c k).coordinates.symm q))) *
    (‖surfaceChartCovector u (c k) q‖ + ‖surfaceChartCovector w (c k) q‖)

/-- **The global CGO family of surface 1 for the claim `(f, g)`** (Lemma 6 on `M` with `a = 1`
and the phase `F` holomorphic near `M`, `Re F = g`, `Im F = f` on `∂M`): one family `v κ` on all
of `M` which at every face point of every chart is the solution family of a local CGO reading
(`FirstSurfaceLocalCGO` with `L.v = v`). The weighted CGO bound on the inner chart faces follows
(`global_face_bound_of_localCGO`). -/
structure GlobalFirstCGO (C₁ : SurfaceConductivityDensity c) (f g : M → ℝ) where
  v : ℂ → M → ℂ
  hloc : ∀ k, ∀ x ∈ stripWindow (c k), ∃ L : FirstSurfaceLocalCGO k C₁ f g x, L.v = v

/-- **Residual hypothesis (global CGO of surface 1).** In every configuration of (C), global CGO
families of surface 1 for the claim for `F` (`(f, g) = (l, h)`) and for `-iF`
(`(f, g) = (-h, l)`). -/
def GlobalFirstCGOPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι] [CompactSpace M]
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
        Nonempty (GlobalFirstCGO C₁ l h) ∧ Nonempty (GlobalFirstCGO C₁ (fun z => -h z) l)

/-- **Residual hypothesis (Lemma 7 for surface 2, chart form).** For every smooth `C₂`-harmonic
`g` and every pair of families `u₂, w₂` of smooth `C₂`-solutions on `M`: the weighted face bound
`e^{-εtg} (‖du₂‖ + ‖dw₂‖) ≤ c₀ t` on the inner chart faces (`InnerFacePoint`; they cover `∂M`)
(eventually, `ε = ±1`) implies the interior
bound `e^{-εtg} (‖du₂‖ + ‖dw₂‖) ≤ C₀ t` on all closed chart cores. This is
`sup_M e^{-τh}|s dv| ≤ c sup_{∂M} e^{-τh}|s dv|` (Lemma 7, `weightineq`) read in the fixed
charts; only fixed data of surface 2 enter. -/
def SecondLemma7ChartPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (_hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c), C₂.IsSmooth c →
      ∀ g : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g → IsChartHarmonic c C₂ g →
      ∀ (u₂ w₂ : ℝ → ℝ → M → ℝ),
        (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₂ ε t)) →
        (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ ε t)) →
        (∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector (u₂ ε t) (c k') x) q = 0) →
        (∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector (w₂ ε t) (c k') x) q = 0) →
      ∀ c₀ : ℝ,
        (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k y,
          InnerFacePoint c k y →
            weightedFaceCovector c (linkedFaceWeight c g ε t) (u₂ ε t) (w₂ ε t) k y ≤ c₀ * t) →
        ∃ C₀ : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k, ∀ q ∈ (c k).coordinateClosure,
          chartWeightedCovector c g ε t (u₂ ε t) (w₂ ε t) k q ≤ C₀ * t

variable [Fintype ι]

/-- **The linked segment for one claim.** From a global CGO family of surface 1 for the claim
`(f, g)` and Lemma 7 for surface 2, every face point of every
chart lies in a nondegenerate face segment carrying `HolomorphicTraceCGOSegment`. -/
theorem exists_holomorphicTraceCGOSegment_of_globalCGO [CompactSpace M] [ConnectedSpace M]
    (hA : OrientedSurfaceCover c) (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂) {f g : M → ℝ}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (hgh : IsChartHarmonic c C₂ g)
    (G : GlobalFirstCGO C₁ f g)
    (hL7 : SecondLemma7ChartPremise c) (k : ι) {x : ℝ} (hx : x ∈ stripWindow (c k)) :
    ∃ a b, a < b ∧ x ∈ Icc a b ∧ Icc a b ⊆ stripWindow (c k) ∧
      Nonempty (HolomorphicTraceCGOSegment (c k)
        (fun q => normalizedDensity (C₂.coeff k q)) f g a b) := by
  have hc := hA.mem_atlas
  have horient := hA.orient
  -- the local CGO reading of the global family at `x`, and the surface-1 segment data
  obtain ⟨L, hLv⟩ := G.hloc k x hx
  obtain ⟨W₁, hW₁, hD₁⟩ := exists_nhds_firstSurfaceSegmentData_linked L
  -- the surface-2 isothermal reading near `x`
  obtain ⟨U, hU, hqU, e, he, hes, hsm, hiso⟩ :=
    exists_secondSurface_isothermalReading_ball' hc horient C₂ h₂ k hx
  let W₂ : Set ℝ := (fun x => stripToFace (x, 0)) ⁻¹' U ∩ stripWindow (c k)
  have hW₂ : W₂ ∈ 𝓝 x :=
    ((hU.preimage contDiff_stripToFace_face.continuous).inter
      (isOpen_stripWindow (c k))).mem_nhds ⟨hqU, hx⟩
  obtain ⟨a, b, hab, hxab, hsub⟩ := exists_Icc_subset_of_mem_nhds (inter_mem hW₁ hW₂)
  have hwin : Icc a b ⊆ stripWindow (c k) := fun y hy => (hsub hy).2.2
  have hfU : ∀ y ∈ Icc a b, stripToFace (y, 0) ∈ U := fun y hy => (hsub hy).2.1
  have hUK : ∀ y ∈ Icc a b, stripToFace (y, 0) ∈ U ∩ (c k).coordinateClosure := fun y hy =>
    ⟨hfU y hy, face_mem_coordinateClosure k (hwin hy)⟩
  obtain ⟨D₁, hD₁v⟩ := hD₁ a b hab fun y hy => (hsub hy).1
  -- the surface-2 solutions with the boundary values and face currents of `D₁.u₁, D₁.w₁`
  choose u₂ hu₂ hdu₂ hbu hcu using fun ε t =>
    exists_secondSolution_sameFaceCurrent_ball hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN
      (D₁.hu₁ ε t) (D₁.hdivu₁ ε t)
  choose w₂ hw₂ hdw₂ hbw hcw using fun ε t =>
    exists_secondSolution_sameFaceCurrent_ball hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN
      (D₁.hw₁ ε t) (D₁.hdivw₁ ε t)
  -- the surface-2 fields built from these solutions
  obtain ⟨D₂, hDu, hDw⟩ := exists_secondSurface_segmentFields_ball_linked hc horient hcover C₁ C₂
    hDN k hwin D₁.hΦ₁ D₁.hdet₁ D₁.hP₁ D₁.hγΦ D₁.hγ'D D₁.hsγ D₁.hu₁ D₁.hw₁
    (fun ε t x hx => D₁.differentiableAt_v₁ ε t hx) D₁.hread₁
    (Φ₂ := fun y => e (chartComplexIso y))
    (D₂ := fun x => isothermalReadingDeriv e (stripToFace (x, 0)))
    (fun x hx => (hiso _ (hUK x hx)).1) (fun x hx => (hiso _ (hUK x hx)).2.1.ne')
    (fun x hx => (hiso _ (hUK x hx)).2.2)
    (secondSurfaceComplexReading_of_homeomorph_ball hc k hes hwin) u₂ w₂ hu₂ hw₂ hdu₂ hdw₂
    hbu hbw hcu hcw
  -- the weighted face bound of the surface-1 solutions of `D₁` (the global CGO, for large `t`)
  obtain ⟨c₀, hface⟩ := global_face_bound_of_localCGO hc G.hloc
  have hb₁ : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k' y, InnerFacePoint c k' y →
        weightedFaceCovector c (linkedFaceWeight c g ε t) (D₁.u₁ ε t) (D₁.w₁ ε t) k' y ≤
          c₀ * t := by
    intro ε hε
    filter_upwards [hface ε hε, hD₁v ε hε] with t ht hv k' y hy
    rw [hv.1, hv.2, hLv]
    exact ht k' y hy
  -- transfer to the surface-2 solutions (equal boundary values and face currents)
  obtain ⟨Λ₀, hΛ₀, hΛ⟩ := exists_face_covector_constant hc C₁ C₂
  have hb₂ : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k' y, InnerFacePoint c k' y →
        weightedFaceCovector c (linkedFaceWeight c g ε t) (u₂ ε t) (w₂ ε t) k' y ≤
          Λ₀ * c₀ * t := by
    intro ε hε
    filter_upwards [hb₁ ε hε] with t ht k' y hy
    have hu := hΛ (D₁.u₁ ε t) (u₂ ε t) (D₁.hu₁ ε t) (hu₂ ε t) (hbu ε t) (hcu ε t) k' y
      hy.mem_ball
    have hw := hΛ (D₁.w₁ ε t) (w₂ ε t) (D₁.hw₁ ε t) (hw₂ ε t) (hbw ε t) (hcw ε t) k' y
      hy.mem_ball
    have h1 := ht k' y hy
    have hwt := linkedFaceWeight_nonneg c g ε t k' y
    unfold weightedFaceCovector at h1 ⊢
    calc linkedFaceWeight c g ε t k' y *
          (‖surfaceChartCovector (u₂ ε t) (c k') (chartProductCoordinates.symm (0, y))‖ +
            ‖surfaceChartCovector (w₂ ε t) (c k') (chartProductCoordinates.symm (0, y))‖)
        ≤ linkedFaceWeight c g ε t k' y *
          (Λ₀ * ‖surfaceChartCovector (D₁.u₁ ε t) (c k') (chartProductCoordinates.symm (0, y))‖ +
            Λ₀ * ‖surfaceChartCovector (D₁.w₁ ε t) (c k')
              (chartProductCoordinates.symm (0, y))‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hu hw) hwt
      _ = Λ₀ * (linkedFaceWeight c g ε t k' y *
          (‖surfaceChartCovector (D₁.u₁ ε t) (c k') (chartProductCoordinates.symm (0, y))‖ +
            ‖surfaceChartCovector (D₁.w₁ ε t) (c k') (chartProductCoordinates.symm (0, y))‖)) := by
          ring
      _ ≤ Λ₀ * (c₀ * t) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Λ₀ * c₀ * t := by ring
  -- Lemma 7 for surface 2
  obtain ⟨C₀, hC₀⟩ := hL7 hA hcover hbd C₂ h₂ g hg hgh u₂ w₂ hu₂ hw₂ hdu₂ hdw₂ (Λ₀ * c₀)
    hb₂
  -- the surface-2 analytic data of the linked solutions (with `Re H = g`)
  subst hDu hDw
  obtain ⟨A₀, hRe₀⟩ := secondSurfaceAnalyticData_of_isothermal_re hc k C₂ h₂ hg hgh hU he hsm
    hiso hwin hfU D₂.hγ₂Φ D₂.hs₂ D₂.hu₂ D₂.hw₂ (fun ε t q hq => D₂.hdivu₂ ε t k q hq)
    (fun ε t q hq => D₂.hdivw₂ ε t k q hq)
  -- a thinner rectangle inside the closed chart core
  obtain ⟨η', hη', hη'K⟩ := exists_thin_strip_mem_coordinateClosure (c := c) k hwin
  let A := A₀.thin (min A₀.η₀ η') (lt_min A₀.hη₀ hη') (min_le_left _ _)
  have hRA : Icc a b ×ˢ Icc 0 A.η₀ ⊆ Icc a b ×ˢ Icc 0 A₀.η₀ := fun _ hp =>
    ⟨hp.1, hp.2.1, hp.2.2.trans (min_le_left _ _)⟩
  have hRK : ∀ p ∈ Icc a b ×ˢ Icc 0 A.η₀, stripToFace p ∈ (c k).coordinateClosure :=
    fun p hp => hη'K p ⟨hp.1, hp.2.1, hp.2.2.trans (min_le_right _ _)⟩
  -- the chart comparison of the readings
  obtain ⟨Cg, hCg, hcmp⟩ := exists_strip_reading_comparison hc k he hes
    (isCompact_Icc.prod isCompact_Icc) hRK A.hV A.hRV A.hsR.continuousOn
    (fun ε t => (A.hv ε t).differentiableOn (by norm_num)) D₂.hu₂ D₂.hw₂
    (fun ε t p hp => A.hvread ε t p hp)
  -- the strip weighted bound
  have hWb : StripWeightedBound a b A.η₀ (fun p => e (chartComplexIso (stripToFace p)))
      A.H A.sR A.v := by
    refine ⟨Cg * C₀, fun ε hε => ?_⟩
    filter_upwards [hC₀ ε hε] with t ht p hp
    have h1 := ht k _ (hRK p hp)
    unfold chartWeightedCovector at h1
    have hRe : (A.H (e (chartComplexIso (stripToFace p)))).re =
        g ((c k).coordinates.symm (stripToFace p)) := hRe₀ p (hRA hp)
    rw [hRe]
    calc Real.exp (-((ε * t) * g ((c k).coordinates.symm (stripToFace p)))) *
          (A.sR (e (chartComplexIso (stripToFace p))) *
            ‖fderiv ℝ (A.v ε t) (e (chartComplexIso (stripToFace p)))‖)
        ≤ Real.exp (-((ε * t) * g ((c k).coordinates.symm (stripToFace p)))) *
          (Cg * (‖surfaceChartCovector (D₂.u₂ ε t) (c k) (stripToFace p)‖ +
            ‖surfaceChartCovector (D₂.w₂ ε t) (c k) (stripToFace p)‖)) :=
          mul_le_mul_of_nonneg_left (hcmp p hp ε t) (Real.exp_pos _).le
      _ = Cg * (Real.exp (-((ε * t) * g ((c k).coordinates.symm (stripToFace p)))) *
          (‖surfaceChartCovector (D₂.u₂ ε t) (c k) (stripToFace p)‖ +
            ‖surfaceChartCovector (D₂.w₂ ε t) (c k) (stripToFace p)‖)) := by ring
      _ ≤ Cg * (C₀ * t) := mul_le_mul_of_nonneg_left h1 hCg
      _ = Cg * C₀ * t := by ring
  obtain ⟨S, hS⟩ := secondSurfaceStripData_of_analytic hc hU hsm hiso hwin hfU D₂ A hWb
  exact ⟨a, b, hab, Ioo_subset_Icc_self hxab, hwin, holomorphicTraceCGOSegment_of_data D₁ D₂ S hS⟩

/-- **The segment premise of (C)** from the global CGO of surface 1 and Lemma 7 for surface 2
(and a root chart on the boundary). -/
theorem holomorphicTraceCGOSegmentPremise_of_globalCGO [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0) (hG : GlobalFirstCGOPremise c)
    (hL7 : SecondLemma7ChartPremise c) :
    HolomorphicTraceCGOSegmentPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨⟨G⟩, ⟨G'⟩⟩ := hG hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr
  exact ⟨exists_holomorphicTraceCGOSegment_of_globalCGO hA hcover hbd root hroot C₁ C₂ h₁ h₂ hDN
      hh hhh G hL7 k hx,
    exists_holomorphicTraceCGOSegment_of_globalCGO hA hcover hbd root hroot C₁ C₂ h₁ h₂ hDN
      hl hlh G' hL7 k hx⟩

/-- **B5a caller (linked assembly of Lemma 9)** from the global CGO of surface 1
(`GlobalFirstCGOPremise`), Lemma 7 for surface 2 in chart form
(`SecondLemma7ChartPremise`), and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_globalCGO [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (hG : GlobalFirstCGOPremise c)
    (hL7 : SecondLemma7ChartPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_claim_root hc horient root hroot
    (holomorphicTraceClaimPremise_of_cgoSegments
      (holomorphicTraceCGOSegmentPremise_of_globalCGO root hroot hG hL7))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holomorphicTraceCGOSegment_of_globalCGO
#print axioms PLaplaceGenus.holomorphicTraceCGOSegmentPremise_of_globalCGO
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_globalCGO
