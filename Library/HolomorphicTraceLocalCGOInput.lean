import HolomorphicTraceLocalCGOPushIn

/-!
# Lemma 9, surface 1: the residual input on the push-in surface

`FirstSurfacePushInInput hA C₁ h₁ k f g x₀` bundles the hypotheses of
`SurfacePushIn.firstSurfaceChartCGO_of_pushIn` for `N = C₁.toInteriorConformalDensity`:

* the Lemma 6 setting on `M`: push-in `ψ`, open conformal density `Q` on `U ⊇ ψ M` extending the
  pushed density, a finite chart family `F` of `Y = ConformalOpen hA Q` covering a compact
  `X ⊇ ψ M` (`ψ M ⊆ interior X`), the corrections `RS`, `RT`, the factorization `C₁ = s² Ns`
  (`Ns = N` on the open half balls) and the conformal factor `S ∘ ψ = s`;
* **the phase**: an oscillating holomorphic phase `Φ` on `Y` with boundary values
  `Φ (ψ b) = g b + i f b` along the face near `x₀`;
* the face reading: a chart `j` of `F` whose core contains `ψ` of the face point, and a globally
  `C¹` reading `Φ₁` of `chart j ∘ ψ ∘ coordinates⁻¹` along the face parameters `O ∋ x₀`,
  nondegenerate, conformal for `normalizedDensity C₁` and injective there;
* `s = (det C₁)^{1/4}` at the face points.

* `FirstSurfacePushInInput.toChartCGO` : `FirstSurfaceChartCGO` from it (Lemma 6 read in the chart).
* `FirstSurfacePushInPremise` : the residual premise in this form;
  `firstSurfaceChartCGOPremise_of_pushIn`, `conformalRecoveryPremiseDN_of_pushIn` : the callers.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex Bornology TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι]

open SurfacePushIn HolChartFamily HolChartFamily.ParametrixData in
/-- **Residual input of surface 1 of Lemma 9 near the face parameter `x₀` of `c k`, on the
push-in surface.** -/
structure FirstSurfacePushInInput (hA : OrientedSurfaceCover c)
    (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (k : ι) (f g : M → ℝ) (x₀ : ℝ) where
  ψ : M → M
  hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ
  hinj : Injective ψ
  hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M
  hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)
  hor : SurfaceOrientationPreserving c ψ
  U : Opens M
  hU : range ψ ⊆ (U : Set M)
  Q : OpenConformalDensity c U
  hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
    Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor
      (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)).coeff i q
  ι' : Type
  [instFintype : Fintype ι']
  F : HolChartFamily (ConformalOpen hA Q) ι'
  X : Set (ConformalOpen hA Q)
  hX : IsCompact X
  hF : F.covers X
  hψX : ∀ x, toY hA hU x ∈ interior X
  D : F.ParametrixData X
  D' : F.ParametrixData X
  RS : D.FiniteRankCorrection
  RT : D'.FiniteRankCorrectionDel
  /-- The phase. -/
  Φ : ConformalOpen hA Q → ℂ
  hΦ : F.IsOscillatingPhase X Φ
  Ns : SurfaceConductivityDensity c
  hNs : Ns.IsSmooth c
  hNN : ∀ k, ∀ q ∈ (c k).domain,
    (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient).coeff k q = Ns.coeff k q
  s : M → ℝ
  hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s
  hspos : ∀ x, 0 < s x
  hC : C₁.IsScalarMultiple Ns s
  S : ConformalOpen hA Q → ℝ
  hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target
  hSpos : ∀ y, 0 < S y
  hSs : ∀ x, S (toY hA hU x) = s x
  /-- The chart of `Y` at the face point. -/
  j : ι'
  hj : toY hA hU ((c k).coordinates.symm (stripToFace (x₀, 0))) ∈ F.coreSet j
  O : Set ℝ
  hO : IsOpen O
  hx₀ : x₀ ∈ O
  hOw : O ⊆ stripWindow (c k)
  /-- The face reading of `chart j ∘ ψ`. -/
  Φ₁ : E → ℂ
  hΦ₁ : ContDiff ℝ 1 Φ₁
  hdet₁ : ∀ x ∈ O, (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det ≠ 0
  hP₁ : ∀ x ∈ O, chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))) *
      normalizedDensity (C₁.coeff k (stripToFace (x, 0))) *
      (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))))ᵀ =
    (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det • (1 : Mat₂)
  hinj₁ : InjOn (fun x => Φ₁ (stripToFace (x, 0))) O
  hread : ∀ x ∈ O, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
    toY hA hU ((c k).coordinates.symm y) ∈ (F.chart j).source ∧
      Φ₁ y = F.chart j (toY hA hU ((c k).coordinates.symm y))
  /-- The boundary values of the phase. -/
  hΦb : ∀ x ∈ O, Φ (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) =
    (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
      I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ)
  hsγ : ∀ x ∈ O, s ((c k).coordinates.symm (stripToFace (x, 0))) =
    Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)

attribute [instance] FirstSurfacePushInInput.instFintype

/-- **`FirstSurfaceChartCGO` from the push-in input** (Lemma 6 read in the chart `j`). -/
theorem FirstSurfacePushInInput.toChartCGO {hA : OrientedSurfaceCover c}
    {C₁ : SurfaceConductivityDensity c} {h₁ : C₁.IsSmooth c} {k : ι} {f g : M → ℝ} {x₀ : ℝ}
    (P : FirstSurfacePushInInput hA C₁ h₁ k f g x₀) :
    Nonempty (FirstSurfaceChartCGO k C₁ f g x₀) :=
  SurfacePushIn.firstSurfaceChartCGO_of_pushIn hA P.hψ P.hinj P.hint P.hbij P.hor
    (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient) P.hU P.hQ P.hX P.hF P.hψX P.RS P.RT
    P.hΦ P.hNs P.hNN P.hs P.hspos P.hC P.hS P.hSpos P.hSs P.j P.hj P.hO P.hx₀ P.hOw P.hΦ₁
    P.hdet₁ P.hP₁ P.hinj₁ P.hread P.hΦb P.hsγ

/-- **Residual hypothesis (surface 1 of Lemma 9, push-in form).** In every configuration of (C),
at every face point of every chart, push-in inputs (`FirstSurfacePushInInput`: Lemma 6 setting,
a holomorphic phase on the push-in surface with boundary values `g + i f`, a face reading) for the
claim for `F` (`(f, g) = (l, h)`) and for the claim for `-iF` (`(f, g) = (-h, l)`). -/
def FirstSurfacePushInPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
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
          Nonempty (FirstSurfacePushInInput hA C₁ h₁ k l h x) ∧
          Nonempty (FirstSurfacePushInInput hA C₁ h₁ k (fun z => -h z) l x)

/-- The enlarged-surface chart form of the surface-1 premise from the push-in form. -/
theorem firstSurfaceChartCGOPremise_of_pushIn [CompactSpace M] [ConnectedSpace M]
    (hP : FirstSurfacePushInPremise c) : FirstSurfaceChartCGOPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨⟨P⟩, ⟨P'⟩⟩ := hP hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  exact ⟨P.toChartCGO, P'.toChartCGO⟩

/-- **B5a caller from push-in inputs of surface 1**, the surface-2 strip data with the weighted
bound of Lemma 7, and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_pushIn [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfacePushInPremise c)
    (h2 : SecondSurfaceStripPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_chartCGO hc horient root hroot
    (firstSurfaceChartCGOPremise_of_pushIn h1) h2

end PLaplaceGenus

#print axioms PLaplaceGenus.FirstSurfacePushInInput.toChartCGO
#print axioms PLaplaceGenus.firstSurfaceChartCGOPremise_of_pushIn
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_pushIn
