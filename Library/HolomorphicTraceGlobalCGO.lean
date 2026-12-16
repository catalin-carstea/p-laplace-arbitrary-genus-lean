import HolomorphicTraceLinkedAssembly
import HolomorphicTraceLocalCGOConformal

/-!
# Lemma 9, surface 1: one global CGO family read at every face point

`GlobalFirstCGO C₁ f g` asks for ONE family `v` on `M` which at every face point of every chart
is the solution family of a local CGO reading (`FirstSurfaceLocalCGO` with `L.v = v`). Here it is
built from the Lemma 6 setting on the push-in surface `Y = ConformalOpen hA Q`, with a phase `Φ`
on `Y` whose boundary values along all chart faces are `g + i f`
(`GlobalFirstPushInSetting`: the fields of `FirstSurfacePushInSetting` which do not depend on the
face point):

* Lemma 6 (`exists_surfaceCGO_interiorSlice`, amplitude `1`) is applied ONCE, giving `u κ`,
  `ρY κ` on `Y`;
* the remainders are replaced by `0` at the (eventually absent) parameters where they are not
  smooth over the interior slices (`ρY'`), giving the global family `u' κ`, `v κ = u' κ / s`;
* at every face point, a chart `j` of `F` (`F.covers X`), the face reading `exists_faceReading`,
  its conformality `faceReading_conformal` and a small disc `Ω` give a `FirstSurfaceChartCGO`
  with `u = u'` (`exists_firstSurfaceChartCGO_of_global`), whose local reading has `v = u'/s`
  (`FirstSurfaceChartCGO.exists_localCGO_v`).

* `GlobalFirstPushInSetting.nonempty_globalFirstCGO` : **`GlobalFirstCGO` from the global setting.**
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Matrix Complex Bornology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **`FirstSurfaceLocalCGO` from `FirstSurfaceChartCGO`, exporting the solution family**
`L'.v = L.u / L.s` (the proof of `FirstSurfaceChartCGO.toLocalCGO`). -/
theorem FirstSurfaceChartCGO.exists_localCGO_v {k : ι} {C₁ : SurfaceConductivityDensity c}
    {f g : M → ℝ} {x₀ : ℝ} (L : FirstSurfaceChartCGO k C₁ f g x₀) :
    ∃ L' : FirstSurfaceLocalCGO k C₁ f g x₀,
      L'.v = fun κ p => L.u κ p / ((L.s p : ℝ) : ℂ) := by
  have hface : ∀ x ∈ L.O, L.ζ ((c k).coordinates.symm (stripToFace (x, 0))) ∈ L.e.source ∧
      L.Φ₁ (stripToFace (x, 0)) = L.e (L.ζ ((c k).coordinates.symm (stripToFace (x, 0)))) :=
    fun x hx => (L.hread x hx).self_of_nhdsWithin (face_mem_coordinateClosure k (L.hOw hx))
  have hsymm : ∀ x ∈ L.O, L.e.symm (L.Φ₁ (stripToFace (x, 0))) =
      L.ζ ((c k).coordinates.symm (stripToFace (x, 0))) := fun x hx => by
    rw [(hface x hx).2, L.e.left_inv (hface x hx).1]
  let v : ℂ → M → ℂ := fun κ p => L.u κ p / ((L.s p : ℝ) : ℂ)
  have hvre : ∀ κ, (fun p => (v κ p).re) = fun p => (L.u κ p).re / L.s p := fun κ =>
    funext fun p => Complex.div_ofReal_re _ _
  have hvim : ∀ κ, (fun p => (v κ p).im) = fun p => (L.u κ p).im / L.s p := fun κ =>
    funext fun p => Complex.div_ofReal_im _ _
  have hs0 : ∀ p, L.s p ≠ 0 := fun p => (L.hspos p).ne'
  refine ⟨{
    O := L.O
    hO := L.hO
    hx₀ := L.hx₀
    Φ₁ := L.Φ₁
    hΦ₁ := L.hΦ₁
    hdet₁ := L.hdet₁
    hP₁ := L.hP₁
    hinj := L.hinj
    Ω := L.Ω
    hΩ := L.hΩ
    hΩc := L.hΩc
    hOΩ := L.hOΩ
    F := fun z => L.Φ (L.e.symm z)
    hF := L.hΦ.analyticOnNhd L.hΩ
    hnc := L.hnc
    hFb := fun x hx => by
      show L.Φ (L.e.symm _) = _
      rw [hsymm x hx]
      exact L.hΦb x hx
    sR := fun z => L.S (L.e.symm z)
    hsR := L.hS
    hsR0 := L.hSpos
    hsγ := fun x hx => by
      show L.S (L.e.symm _) = _
      rw [hsymm x hx, L.hSs]
      exact L.hsγ x hx
    ρ := fun κ w => L.ρY κ (L.e.symm w)
    hρd := L.hρd
    hρ0 := L.hρ0
    hρ1 := L.hρ1
    v := v
    hv := ?_ }, rfl⟩
  filter_upwards [L.hus, L.heq] with κ hus heq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hvre]
    exact (Complex.reCLM.contDiff.comp_contMDiff hus).div₀ L.hs hs0
  · rw [hvim]
    exact (Complex.imCLM.contDiff.comp_contMDiff hus).div₀ L.hs hs0
  · intro i q hq
    rw [hvre]
    exact (heq i q hq).1
  · intro i q hq
    rw [hvim]
    exact (heq i q hq).2
  · intro x hx
    filter_upwards [L.hread x hx] with y hy
    obtain ⟨hys, hyΦ⟩ := hy
    have hsy : L.e.symm (L.Φ₁ y) = L.ζ ((c k).coordinates.symm y) := by
      rw [hyΦ, L.e.left_inv hys]
    simp only [v]
    rw [hsy, L.hSs, L.hu]
    have h0 : ((L.s ((c k).coordinates.symm y) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (hs0 _)
    rw [Complex.ofReal_inv]
    field_simp

namespace SurfacePushIn

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

variable {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'} {X : Set (ConformalOpen hA Q)}

/-- **`FirstSurfaceChartCGO` at one face point from a GIVEN global CGO family** on the push-in
surface (remainders `ρY` with their global bounds over the interior slices), with `u` the given
family and `s` the given scale. -/
theorem exists_firstSurfaceChartCGO_of_global
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ)
    (hψX : ∀ x, toY hA hU x ∈ interior X)
    {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x)
    {C₁ : SurfaceConductivityDensity c} {S : ConformalOpen hA Q → ℝ}
    (hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target)
    (hSpos : ∀ y, 0 < S y) (hSs : ∀ x, S (toY hA hU x) = s x)
    {ρY : ℂ → ConformalOpen hA Q → ℂ}
    (hρd : ∀ κ j, ∀ z ∈ F.interiorSlice X j,
      DifferentiableAt ℝ (fun w => ρY κ ((F.chart j).symm w)) z)
    (hsup : ∀ ε > 0, ∀ᶠ κ in cobounded ℂ, ∀ j, ∀ z ∈ F.interiorSlice X j,
      ‖ρY κ ((F.chart j).symm z)‖ ≤ ε)
    (hgrad : ∀ j (K : Set ℂ), IsCompact K → K ⊆ F.interiorSlice X j → ∀ ε > 0,
      ∀ᶠ κ in cobounded ℂ, ∀ z ∈ K,
        ‖fderiv ℝ (fun w => ρY κ ((F.chart j).symm w)) z‖ ≤ ε * ‖κ‖)
    (hus : ∀ᶠ κ in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
      (fun p => cexp (κ * Φ (toY hA hU p)) * (1 + ρY κ (toY hA hU p))))
    (heq : ∀ᶠ κ in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector
        (fun y => (cexp (κ * Φ (toY hA hU y)) * (1 + ρY κ (toY hA hU y))).re / s y) (c i) x)
          q = 0 ∧
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector
        (fun y => (cexp (κ * Φ (toY hA hU y)) * (1 + ρY κ (toY hA hU y))).im / s y) (c i) x)
          q = 0)
    {k : ι} {f g : M → ℝ} {x₀ : ℝ} (j : ι')
    (hj : toY hA hU ((c k).coordinates.symm (stripToFace (x₀, 0))) ∈ F.coreSet j)
    {O : Set ℝ} (hO : IsOpen O) (hx₀ : x₀ ∈ O) (hOw : O ⊆ stripWindow (c k))
    {Φ₁ : E → ℂ} (hΦ₁ : ContDiff ℝ 1 Φ₁)
    (hdet₁ : ∀ x ∈ O, (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det ≠ 0)
    (hP₁ : ∀ x ∈ O, chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))) *
        normalizedDensity (C₁.coeff k (stripToFace (x, 0))) *
        (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))))ᵀ =
      (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det • (1 : Mat₂))
    (hinj₁ : InjOn (fun x => Φ₁ (stripToFace (x, 0))) O)
    (hread : ∀ x ∈ O, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
      toY hA hU ((c k).coordinates.symm y) ∈ (F.chart j).source ∧
        Φ₁ y = F.chart j (toY hA hU ((c k).coordinates.symm y)))
    (hΦb : ∀ x ∈ O, Φ (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) =
      (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
        I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ))
    (hsγ : ∀ x ∈ O, s ((c k).coordinates.symm (stripToFace (x, 0))) =
      Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)) :
    ∃ L : FirstSurfaceChartCGO k C₁ f g x₀,
      L.u = (fun κ p => cexp (κ * Φ (toY hA hU p)) * (1 + ρY κ (toY hA hU p))) ∧ L.s = s := by
  classical
  -- the base point in the chart
  set b₀ := (c k).coordinates.symm (stripToFace (x₀, 0))
  set z₀ := F.chart j (toY hA hU b₀)
  have hsrc : toY hA hU b₀ ∈ (F.chart j).source := F.coreSet_subset_source j hj
  have hz₀core : z₀ ∈ interior (F.core j) := by
    obtain ⟨w, hw, hwy⟩ := hj
    have hwt : w ∈ (F.chart j).target := F.core_subset_target j (interior_subset hw)
    show F.chart j (toY hA hU b₀) ∈ _
    rw [← hwy, (F.chart j).right_inv hwt]
    exact hw
  have hz₀sl : z₀ ∈ F.interiorSlice X j := by
    refine ⟨(F.chart j).map_source hsrc, ?_⟩
    rw [mem_preimage, (F.chart j).left_inv hsrc]
    exact hψX b₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.inter (F.isOpen_interiorSlice X j))
    z₀ ⟨hz₀core, hz₀sl⟩
  set Ω := ball z₀ r
  have hΩsl : Ω ⊆ F.interiorSlice X j := fun z hz => (hball hz).2
  have hΩt : Ω ⊆ (F.chart j).target := fun z hz => (hΩsl hz).1
  have hface : ∀ x ∈ O, Φ₁ (stripToFace (x, 0)) =
      F.chart j (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) :=
    fun x hx => ((hread x hx).self_of_nhdsWithin (face_mem_coordinateClosure k (hOw hx))).2
  set O' := O ∩ (fun x => Φ₁ (stripToFace (x, 0))) ⁻¹' Ω
  have hO' : IsOpen O' :=
    hO.inter (isOpen_ball.preimage (hΦ₁.continuous.comp contDiff_stripToFace_face.continuous))
  have hx₀' : x₀ ∈ O' := ⟨hx₀, by
    show Φ₁ (stripToFace (x₀, 0)) ∈ Ω
    rw [hface x₀ hx₀]
    exact mem_ball_self hr⟩
  have hO'O : O' ⊆ O := inter_subset_left
  refine ⟨{
    O := O'
    hO := hO'
    hx₀ := hx₀'
    hOw := hO'O.trans hOw
    Φ₁ := Φ₁
    hΦ₁ := hΦ₁
    hdet₁ := fun x hx => hdet₁ x (hO'O hx)
    hP₁ := fun x hx => hP₁ x (hO'O hx)
    hinj := hinj₁.mono hO'O
    Y := ConformalOpen hA Q
    ζ := toY hA hU
    e := F.chart j
    Ω := Ω
    hΩ := isOpen_ball
    hΩc := (convex_ball z₀ r).isPreconnected
    hΩe := hΩt
    hOΩ := fun x hx => hx.2
    hread := fun x hx => hread x (hO'O hx)
    Φ := Φ
    hΦ := (hΦ.holo j).mono hΩt
    hnc := ?_
    hΦb := fun x hx => hΦb x (hO'O hx)
    S := S
    hS := ((hS j).of_le (by simp)).mono hΩt
    hSpos := fun z _ => hSpos _
    s := s
    hs := hs
    hspos := hspos
    hSs := hSs
    hsγ := fun x hx => hsγ x (hO'O hx)
    ρY := ρY
    hρd := fun κ z hz => hρd κ j z (hΩsl hz)
    hρ0 := ?_
    hρ1 := ?_
    u := fun κ p => cexp (κ * Φ (toY hA hU p)) * (1 + ρY κ (toY hA hU p))
    hu := fun _ _ => rfl
    hus := hus
    heq := heq }, rfl, rfl⟩
  · by_contra hcon
    push Not at hcon
    have hsub : Ω ⊆ {z ∈ F.coreSlice X j | deriv (F.phaseChart Φ j) z = 0} := by
      intro z hz
      refine ⟨⟨interior_subset (hball hz).1, (interior_subset (hΩsl hz).2 : _)⟩, ?_⟩
      exact hcon z hz
    have h0 := measure_mono_null hsub (hΦ.crit j)
    exact (measure_ball_pos volume z₀ hr).ne' h0
  · intro K hK _ δ hδ
    filter_upwards [hsup δ hδ] with κ hκ z hz
    exact hκ j z (hΩsl (hK hz))
  · intro K hK hKc δ hδ
    filter_upwards [hgrad j K hKc (hK.trans hΩsl) δ hδ] with κ hκ z hz
    exact hκ z hz

end SurfacePushIn

variable [Fintype ι]

open SurfacePushIn HolChartFamily HolChartFamily.ParametrixData in
/-- **The global Lemma 6 setting of surface 1 on the push-in surface for the claim `(f, g)`**: the
fields of `FirstSurfacePushInSetting` which do not depend on the face point, with the boundary
values `g + i f` of the phase and `s = (det C₁)^{1/4}` along every chart face. -/
structure GlobalFirstPushInSetting (hA : OrientedSurfaceCover c)
    (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (f g : M → ℝ) where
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
  /-- The boundary values of the phase along every chart face. -/
  hΦb : ∀ k, ∀ x ∈ stripWindow (c k),
    Φ (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) =
      (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
        I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ)
  hsγ : ∀ k, ∀ x ∈ stripWindow (c k), s ((c k).coordinates.symm (stripToFace (x, 0))) =
    Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)

attribute [instance] GlobalFirstPushInSetting.instFintype

omit [Fintype ι] in
open SurfacePushIn HolChartFamily HolChartFamily.ParametrixData in
/-- **The global CGO family of surface 1 from the global push-in setting.** Lemma 6 is applied
once; the local reading at every face point has `L.v` equal to this one family. -/
theorem GlobalFirstPushInSetting.nonempty_globalFirstCGO {hA : OrientedSurfaceCover c}
    {C₁ : SurfaceConductivityDensity c} {h₁ : C₁.IsSmooth c} {f g : M → ℝ}
    (P : GlobalFirstPushInSetting hA C₁ h₁ f g) : Nonempty (GlobalFirstCGO C₁ f g) := by
  classical
  -- Lemma 6 with amplitude `1`, applied once
  obtain ⟨u, ρ, ρY, hu, hρ, hus, -, heq, -, hgrad, hsup, hsm⟩ :=
    exists_surfaceCGO_interiorSlice hA P.hψ P.hinj P.hint P.hbij P.hor
      (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient) P.hU P.hQ P.hX P.hF P.hψX
      P.RS P.RT P.hΦ (aY := fun _ => (1 : ℂ)) (fun j => by
        show DifferentiableOn ℂ (fun _ => (1 : ℂ)) _
        exact differentiableOn_const _)
      P.hNs P.hNN P.hs P.hspos P.hC P.hS P.hSpos P.hSs
  -- the remainders, trivial for the parameters without smoothness
  let good : ℂ → Prop := fun κ => ∀ j,
    ContDiffOn ℝ ∞ (fun w => ρY κ ((P.F.chart j).symm w)) (P.F.interiorSlice P.X j)
  let ρY' : ℂ → ConformalOpen hA P.Q → ℂ := fun κ => if good κ then ρY κ else fun _ => 0
  have hgood : ∀ κ, good κ → ρY' κ = ρY κ := fun κ hκ => by simp only [ρY', hκ, ↓reduceIte]
  have hu' : ∀ κ, good κ → (fun p => cexp (κ * P.Φ (toY hA P.hU p)) *
      (1 + ρY' κ (toY hA P.hU p))) = u κ := fun κ hκ => funext fun p => by
    simp only [hgood κ hκ, hu, hρ]
  have hρd : ∀ κ j, ∀ z ∈ P.F.interiorSlice P.X j,
      DifferentiableAt ℝ (fun w => ρY' κ ((P.F.chart j).symm w)) z := by
    intro κ j z hz
    by_cases hκ : good κ
    · rw [hgood κ hκ]
      exact ((hκ j).contDiffAt ((P.F.isOpen_interiorSlice P.X j).mem_nhds hz)).differentiableAt
        (by simp)
    · have : ρY' κ = fun _ => 0 := by simp only [ρY', hκ, ↓reduceIte]
      rw [this]
      exact differentiableAt_const _
  have hsup' : ∀ ε > 0, ∀ᶠ κ in cobounded ℂ, ∀ j, ∀ z ∈ P.F.interiorSlice P.X j,
      ‖ρY' κ ((P.F.chart j).symm z)‖ ≤ ε := by
    intro ε hε
    filter_upwards [hsup ε hε, hsm] with κ hκ hκg
    rw [hgood κ hκg]
    exact hκ
  have hgrad' : ∀ j (K : Set ℂ), IsCompact K → K ⊆ P.F.interiorSlice P.X j → ∀ ε > 0,
      ∀ᶠ κ in cobounded ℂ, ∀ z ∈ K,
        ‖fderiv ℝ (fun w => ρY' κ ((P.F.chart j).symm w)) z‖ ≤ ε * ‖κ‖ := by
    intro j K hK hKX ε hε
    filter_upwards [hgrad j K hK hKX ε hε, hsm] with κ hκ hκg
    rw [hgood κ hκg]
    exact hκ
  have hus' : ∀ᶠ κ in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
      (fun p => cexp (κ * P.Φ (toY hA P.hU p)) * (1 + ρY' κ (toY hA P.hU p))) := by
    filter_upwards [hus, hsm] with κ hκ hκg
    rw [hu' κ hκg]
    exact hκ
  have heq' : ∀ᶠ κ in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector
        (fun y => (cexp (κ * P.Φ (toY hA P.hU y)) * (1 + ρY' κ (toY hA P.hU y))).re / P.s y)
          (c i) x) q = 0 ∧
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector
        (fun y => (cexp (κ * P.Φ (toY hA P.hU y)) * (1 + ρY' κ (toY hA P.hU y))).im / P.s y)
          (c i) x) q = 0 := by
    filter_upwards [heq, hsm] with κ hκ hκg
    have h := hu' κ hκg
    simp only [funext_iff] at h
    simp only [h]
    exact hκ
  -- the one global family
  refine ⟨⟨fun κ p => cexp (κ * P.Φ (toY hA P.hU p)) * (1 + ρY' κ (toY hA P.hU p)) /
    ((P.s p : ℝ) : ℂ), fun k x hx => ?_⟩⟩
  -- the chart of `Y` at the face point
  set b₀ := (c k).coordinates.symm (stripToFace (x, 0))
  obtain ⟨j, hj⟩ := mem_iUnion.1 (P.hF (interior_subset (P.hψX b₀)))
  -- the face reading and its conformality
  obtain ⟨O', hO', hx', hO'w, Φ₁, hΦ₁, hder, hdet, hinj₁, hread⟩ :=
    SurfacePushIn.exists_faceReading hA P.hψ P.hinj P.hbij P.hU j k hx
      (P.F.coreSet_subset_source j hj)
  have hP₁ : ∀ y ∈ O', chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (y, 0))) *
      normalizedDensity (C₁.coeff k (stripToFace (y, 0))) *
      (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (y, 0))))ᵀ =
    (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (y, 0)))).det • (1 : Mat₂) := by
    intro y hy
    rw [hder y hy]
    exact SurfacePushIn.faceReading_conformal hA P.hψ P.hinj P.hint P.hbij P.hor
      P.hU C₁ h₁ P.hQ j k (hO'w hy)
      ((hread y hy).self_of_nhdsWithin (face_mem_coordinateClosure k (hO'w hy))).1
  obtain ⟨L, hLu, hLs⟩ := exists_firstSurfaceChartCGO_of_global hA P.hU P.hΦ P.hψX P.hs P.hspos
    P.hS P.hSpos P.hSs hρd hsup' hgrad' hus' heq' (f := f) (g := g) j hj hO' hx' hO'w hΦ₁
    hdet hP₁ hinj₁ hread (fun y hy => P.hΦb k y (hO'w hy)) (fun y hy => P.hsγ k y (hO'w hy))
  obtain ⟨L', hL'⟩ := L.exists_localCGO_v
  refine ⟨L', ?_⟩
  rw [hL', hLu, hLs]

end PLaplaceGenus

#print axioms PLaplaceGenus.FirstSurfaceChartCGO.exists_localCGO_v
#print axioms PLaplaceGenus.SurfacePushIn.exists_firstSurfaceChartCGO_of_global
#print axioms PLaplaceGenus.GlobalFirstPushInSetting.nonempty_globalFirstCGO
