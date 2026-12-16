import HolomorphicTraceGlobalPushIn
import FixedFactorBridge
import ConformalFactorExtension
import CauchyOperatorRightInverse
import CauchyOperatorInverseDelApprox

/-!
# The global push-in setting of surface 1 from a phase on the push-in surface

`GlobalFirstPushInSetting` (`HolomorphicTraceGlobalCGO`) collects the Lemma 6 data on the push-in
surface `Y = ConformalOpen hA Q`. All of it except the phase and its covering is constructed here:

* Lemma 3 data `D = D'`, `RS`, `RT` (`exists_parametrixData`, `exists_finiteRankCorrection`,
  `exists_finiteRankCorrectionDel`, with the density statements `dbarDenseOn`, `delDenseOn`);
* the unimodular factorization `C₁ = s² Ns`, `Ns = normalizedDensity C₁`, `s = (det C₁)^{1/4}`
  (`exists_conformalScale`, `isScalarMultiple_normalized`), so that `hsγ` holds
  (`sqrt_sqrt_det_of_isScalarMultiple`);
* the conformal factor `S` with `S ∘ toY = s` (`exists_conformalFactor`, flow representation);
* the face values `hΦb` from boundary values of the phase on `∂M` (`face_mem_boundary`).

* `GlobalFirstPushInSetting.of_phase` : the setting from push-in data, a compact `X ⊇ toY M`
  (in its interior, `Xᶜ ≠ ∅`) covered by `F`, and an oscillating phase with boundary values
  `g + i f`.
* `IsOscillatingPhase.const_mul` : the phase `-iΦ` of the claim for `-iF` is oscillating.
* `GlobalFirstPushInPhasePremise` : the restricted residual in phase form, and
  `globalFirstPushInSettingPremise_of_phase`, `conformalRecoveryPremiseDN_of_globalPushInPhase`.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Matrix Complex MeasureTheory
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {κ : Type*} {F : HolChartFamily Y κ}

/-- A nonzero constant multiple of an oscillating phase is oscillating. -/
theorem IsOscillatingPhase.const_mul {X : Set Y} {Φ : Y → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    {a : ℂ} (ha : a ≠ 0) : F.IsOscillatingPhase X (fun y => a * Φ y) := by
  refine ⟨fun i => (hΦ.holo i).const_mul a, fun i => measure_mono_null ?_ (hΦ.crit i)⟩
  intro z hz
  refine ⟨hz.1, ?_⟩
  have h := hz.2
  have he : F.phaseChart (fun y => a * Φ y) i = fun w => a * F.phaseChart Φ i w := rfl
  rw [he, deriv_const_mul_field] at h
  exact (mul_eq_zero.1 h).resolve_left ha

end HolChartFamily

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι]

open SurfacePushIn HolChartFamily ConformalFactorExtension in
/-- **The global push-in setting from a phase**: push-in data with flow representation, a compact
`X ⊇ toY M` (in its interior, with nonempty complement) covered by `F`, an oscillating phase `Φ`
with `Φ ∘ toY = g + i f` on `∂M`. -/
theorem GlobalFirstPushInSetting.of_phase [CompactSpace M] (hA : OrientedSurfaceCover c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) {f g : M → ℝ}
    {ψ : M → M} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ) (hemb : Topology.IsClosedEmbedding ψ)
    (hrep : PushInFlowRep ψ) {U : TopologicalSpace.Opens M} (hU : range ψ ⊆ (U : Set M))
    {Q : OpenConformalDensity c U}
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor
        (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)).coeff i q)
    (hconn : ConnectedSpace (ConformalOpen hA Q))
    {ι' : Type} [Fintype ι'] {F : HolChartFamily (ConformalOpen hA Q) ι'}
    {X : Set (ConformalOpen hA Q)} (hX : IsCompact X) (hF : F.covers X) (hXc : (Xᶜ).Nonempty)
    (hψX : ∀ x, toY hA hU x ∈ interior X)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    (hΦb : ∀ b ∈ (𝓡∂ 2).boundary M, Φ (toY hA hU b) = (g b : ℂ) + I * (f b : ℂ)) :
    Nonempty (GlobalFirstPushInSetting hA C₁ h₁ f g) := by
  classical
  -- the push-in surface is σ-compact
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  have := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace (ConformalOpen hA Q) := inferInstanceAs (SigmaCompactSpace U)
  -- Lemma 3 data
  obtain ⟨PD⟩ := F.exists_parametrixData hX hF
  obtain ⟨RS⟩ := PD.exists_finiteRankCorrection hX (F.dbarDenseOn hX hXc hF)
  obtain ⟨RT⟩ := PD.exists_finiteRankCorrectionDel hX (F.delDenseOn hX hXc hF)
  -- the unimodular factorization
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
      exact mem_iUnion.2 ⟨i, (c i).innerSource_subset_source hi⟩)
  obtain ⟨s, hs, hspos, hsK⟩ :=
    exists_conformalScale hA.mem_atlas hA.orient hcover ρ hρ C₁ h₁
  have hNs := SurfaceConductivityDensity.normalized_isSmooth hA.mem_atlas hA.orient C₁ h₁
  have hC : C₁.IsScalarMultiple (C₁.normalized h₁ hA.mem_atlas hA.orient) s :=
    fun k q hq => isScalarMultiple_normalized C₁ hsK k hq
  -- the conformal factor
  obtain ⟨S, hS, hSpos, hSs⟩ := exists_conformalFactor hA hemb hrep hU Q hs hspos
  exact ⟨{
    ψ := ψ, hψ := hψ, hinj := hinj, hint := hint, hbij := hbij, hor := hor, U := U, hU := hU
    Q := Q, hQ := hQ, ι' := ι', F := F, X := X, hX := hX, hF := hF, hψX := hψX, D := PD
    D' := PD, RS := RS, RT := RT, Φ := Φ, hΦ := hΦ
    Ns := C₁.normalized h₁ hA.mem_atlas hA.orient, hNs := hNs
    hNN := fun _ _ _ => rfl, s := s, hs := hs, hspos := hspos, hC := hC, S := S
    hS := fun j => hS _ (F.chart_mem_atlas j), hSpos := hSpos, hSs := hSs
    hΦb := fun k x hx => hΦb _ (face_mem_boundary hA.mem_atlas k (y := -x) hx)
    hsγ := fun k x hx => sqrt_sqrt_det_of_isScalarMultiple hC hspos
      (face_mem_coordinateClosure k (y := -x) hx)
      (SurfaceConductivityDensity.normalized_det hA.mem_atlas hA.orient C₁ h₁ k _
        (face_mem_coordinateClosure k (y := -x) hx)) }⟩

open SurfacePushIn ConformalFactorExtension in
/-- **Restricted residual hypothesis (surface 1 of Lemma 9, push-in phase form).** For every
smooth density `C₁`, some smoothly immersed realization `R₁` (the chain's choice) such that for
every germ `u` of `R₁` with nonconstant trace and harmonic extensions `h`, `l` of its trace:
push-in data (`ψ` with flow representation, `Q` extending the pushed density, `ConformalOpen hA Q`
connected), a compact `X ⊇ toY M` (in its interior, nonempty complement) covered by a chart family
`F`, and an oscillating phase `Φ` on `X` with `Φ ∘ toY = h + i l` on `∂M` (the representative of
`u` on the push-in surface). -/
def GlobalFirstPushInPhasePremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c),
      ∃ R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient), R₁.IsSmoothImmersion ∧
        ∀ (C₂ : SurfaceConductivityDensity c), C₂.IsSmooth c →
          SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
          ∀ (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
            IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
            (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
                (u : R₁.img → ℂ) (R₁.homeo b)) → R₁.TraceNonconst u →
            ∃ (ψ : M → M) (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
              (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
              (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
              (hor : SurfaceOrientationPreserving c ψ),
              Topology.IsClosedEmbedding ψ ∧ PushInFlowRep ψ ∧
              ∃ (U : TopologicalSpace.Opens M) (hU : range ψ ⊆ (U : Set M))
                (Q : OpenConformalDensity c U),
                (∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
                  Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor
                    (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)).coeff i q) ∧
                ConnectedSpace (ConformalOpen hA Q) ∧
                ∃ (ι' : Type) (_ : Fintype ι') (F : HolChartFamily (ConformalOpen hA Q) ι')
                  (X : Set (ConformalOpen hA Q)),
                  IsCompact X ∧ F.covers X ∧ (Xᶜ).Nonempty ∧ (∀ x, toY hA hU x ∈ interior X) ∧
                  ∃ Φ : ConformalOpen hA Q → ℂ, F.IsOscillatingPhase X Φ ∧
                    ∀ b ∈ (𝓡∂ 2).boundary M, Φ (toY hA hU b) = (h b : ℂ) + I * (l b : ℂ)

/-- The setting form of the restricted premise from the phase form (`F` with phase `Φ`, `-iF`
with phase `-iΦ`). -/
theorem globalFirstPushInSettingPremise_of_phase [CompactSpace M] [ConnectedSpace M]
    (hP : GlobalFirstPushInPhasePremise c) : GlobalFirstPushInSettingPremise c := by
  intro hA hcover hbd C₁ h₁
  obtain ⟨R₁, hE, hR⟩ := hP hA hcover hbd C₁ h₁
  refine ⟨R₁, hE, fun C₂ h₂ hDN u h l hh hl hhh hlh htr hnc => ?_⟩
  obtain ⟨ψ, hψ, hinj, hint, hbij, hor, hemb, hrep, U, hU, Q, hQ, hconn, ι', _, F, X, hX, hF,
    hXc, hψX, Φ, hΦ, hΦb⟩ := hR C₂ h₂ hDN u h l hh hl hhh hlh htr hnc
  refine ⟨GlobalFirstPushInSetting.of_phase hA hcover C₁ h₁ hψ hinj hint hbij hor hemb hrep hU
    hQ hconn hX hF hXc hψX hΦ hΦb, GlobalFirstPushInSetting.of_phase hA hcover C₁ h₁ hψ hinj
    hint hbij hor hemb hrep hU hQ hconn hX hF hXc hψX (hΦ.const_mul (a := -I) (by simp))
    fun b hb => ?_⟩
  rw [hΦb b hb]
  apply Complex.ext <;> simp

/-- **B5a caller from the push-in phase of surface 1 for the chain's realization**
(`GlobalFirstPushInPhasePremise`), Lemma 7 for surface 2 in chart form
(`SecondLemma7ChartPremise`), and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_globalPushInPhase [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (hP : GlobalFirstPushInPhasePremise c)
    (hL7 : SecondLemma7ChartPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_globalPushInSetting hc horient root hroot
    (globalFirstPushInSettingPremise_of_phase hP) hL7

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.IsOscillatingPhase.const_mul
#print axioms PLaplaceGenus.GlobalFirstPushInSetting.of_phase
#print axioms PLaplaceGenus.globalFirstPushInSettingPremise_of_phase
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_globalPushInPhase
