import HolomorphicTraceLocalCGOFace

/-!
# Lemma 9, surface 1: the residual input without the face reading

`FirstSurfacePushInPhase hA C₁ h₁ k f g x₀` is `FirstSurfacePushInInput` with the face reading
(`O`, `Φ₁` and its properties) replaced by the conformality, for `normalizedDensity C₁`, of the
one-sided derivative of `R = chart j ∘ ψ ∘ coordinates⁻¹` at the face points near `x₀`
(`hconf`); the `C¹` reading itself is built by `SurfacePushIn.exists_faceReading`.

* `FirstSurfacePushInPhase.toInput` : `FirstSurfacePushInInput` from it.
* `FirstSurfacePushInPhasePremise`, `firstSurfacePushInPremise_of_phase`,
  `conformalRecoveryPremiseDN_of_pushInPhase` : the premise and the callers.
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
push-in surface, without the face reading**: the Lemma 6 setting, the phase with its boundary
values, and the conformality (for `normalizedDensity C₁`) of the one-sided derivative of the
reading `chart j ∘ ψ ∘ coordinates⁻¹` at the face points. -/
structure FirstSurfacePushInPhase (hA : OrientedSurfaceCover c)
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
  hx₀w : x₀ ∈ stripWindow (c k)
  O : Set ℝ
  hO : IsOpen O
  hx₀ : x₀ ∈ O
  /-- Conformality of the face reading. -/
  hconf : ∀ x ∈ O,
    chartComplexJacobian (fderivWithin ℝ (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
        (range (𝓡∂ 2)) (stripToFace (x, 0))) *
      normalizedDensity (C₁.coeff k (stripToFace (x, 0))) *
      (chartComplexJacobian (fderivWithin ℝ
        (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
        (range (𝓡∂ 2)) (stripToFace (x, 0))))ᵀ =
    (chartComplexJacobian (fderivWithin ℝ
        (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
        (range (𝓡∂ 2)) (stripToFace (x, 0)))).det • (1 : Mat₂)
  /-- The boundary values of the phase. -/
  hΦb : ∀ x ∈ O, Φ (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) =
    (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
      I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ)
  hsγ : ∀ x ∈ O, s ((c k).coordinates.symm (stripToFace (x, 0))) =
    Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)

attribute [instance] FirstSurfacePushInPhase.instFintype

omit [Fintype ι] in
/-- **`FirstSurfacePushInInput` from the phase input**, with the face reading of
`exists_faceReading`. -/
theorem FirstSurfacePushInPhase.toInput {hA : OrientedSurfaceCover c}
    {C₁ : SurfaceConductivityDensity c} {h₁ : C₁.IsSmooth c} {k : ι} {f g : M → ℝ} {x₀ : ℝ}
    (P : FirstSurfacePushInPhase hA C₁ h₁ k f g x₀) :
    Nonempty (FirstSurfacePushInInput hA C₁ h₁ k f g x₀) := by
  obtain ⟨O', hO', hx₀', hO'w, Φ₁, hΦ₁, hder, hdet, hinj, hread⟩ :=
    SurfacePushIn.exists_faceReading hA P.hψ P.hinj P.hbij P.hU P.j k P.hx₀w
      (P.F.coreSet_subset_source P.j P.hj)
  exact ⟨{
    ψ := P.ψ, hψ := P.hψ, hinj := P.hinj, hint := P.hint, hbij := P.hbij, hor := P.hor
    U := P.U, hU := P.hU, Q := P.Q, hQ := P.hQ, ι' := P.ι', F := P.F, X := P.X, hX := P.hX
    hF := P.hF, hψX := P.hψX, D := P.D, D' := P.D', RS := P.RS, RT := P.RT, Φ := P.Φ
    hΦ := P.hΦ, Ns := P.Ns, hNs := P.hNs, hNN := P.hNN, s := P.s, hs := P.hs
    hspos := P.hspos, hC := P.hC, S := P.S, hS := P.hS, hSpos := P.hSpos, hSs := P.hSs
    j := P.j, hj := P.hj
    O := P.O ∩ O'
    hO := P.hO.inter hO'
    hx₀ := ⟨P.hx₀, hx₀'⟩
    hOw := fun x hx => hO'w hx.2
    Φ₁ := Φ₁
    hΦ₁ := hΦ₁
    hdet₁ := fun x hx => hdet x hx.2
    hP₁ := fun x hx => by
      rw [hder x hx.2]
      exact P.hconf x hx.1
    hinj₁ := hinj.mono inter_subset_right
    hread := fun x hx => hread x hx.2
    hΦb := fun x hx => P.hΦb x hx.1
    hsγ := fun x hx => P.hsγ x hx.1 }⟩

/-- **Residual hypothesis (surface 1 of Lemma 9, push-in phase form).** In every configuration of
(C), at every face point of every chart, phase inputs (`FirstSurfacePushInPhase`) for the claim for
`F` (`(f, g) = (l, h)`) and for the claim for `-iF` (`(f, g) = (-h, l)`). -/
def FirstSurfacePushInPhasePremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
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
          Nonempty (FirstSurfacePushInPhase hA C₁ h₁ k l h x) ∧
          Nonempty (FirstSurfacePushInPhase hA C₁ h₁ k (fun z => -h z) l x)

/-- The push-in form of the surface-1 premise from the phase form. -/
theorem firstSurfacePushInPremise_of_phase [CompactSpace M] [ConnectedSpace M]
    (hP : FirstSurfacePushInPhasePremise c) : FirstSurfacePushInPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨⟨P⟩, ⟨P'⟩⟩ := hP hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  exact ⟨P.toInput, P'.toInput⟩

/-- **B5a caller from push-in phase inputs of surface 1**, the surface-2 strip data with the
weighted bound of Lemma 7, and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_pushInPhase [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfacePushInPhasePremise c)
    (h2 : SecondSurfaceStripPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_pushIn hc horient root hroot
    (firstSurfacePushInPremise_of_phase h1) h2

end PLaplaceGenus

#print axioms PLaplaceGenus.FirstSurfacePushInPhase.toInput
#print axioms PLaplaceGenus.firstSurfacePushInPremise_of_phase
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_pushInPhase
