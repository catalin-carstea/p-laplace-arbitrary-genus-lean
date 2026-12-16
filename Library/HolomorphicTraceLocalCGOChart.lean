import HolomorphicTraceFirstAssembly

/-!
# Lemma 9, surface 1: the local CGO family from a CGO family on an enlarged surface, read in a chart

`FirstSurfaceLocalCGO` (the surface-1 input of Lemma 9 near a face parameter `x₀`) asks for a
phase `F`, a weight `sR` and remainders `ρ κ` on an open set `Ω ⊆ ℂ`, read through a `C¹` chart
reading `Φ₁`. Lemma 6 (`exists_surfaceCGO_of_flowRep`) produces instead, on an enlarged surface
`Y ⊇ ζ(M)` (there `ζ = toY` is the push-in):

* a phase `Φ : Y → ℂ`, a smooth positive factor `S : Y → ℝ` with `S ∘ ζ = s`,
* remainders `ρY κ : Y → ℂ`,
* solutions `u κ = e^{κ Φ∘ζ} (1 + ρY κ ∘ ζ)` on `M` with `re (u κ)/s`, `im (u κ)/s` solving the
  `C₁`-equation.

`FirstSurfaceChartCGO k C₁ f g x₀` records these data together with a holomorphic chart
`e : Y ⇀ ℂ` of `Y` near `ζ` of the face point and a `C¹` reading `Φ₁` of `e ∘ ζ` along the face,
with all analytic requirements (holomorphy, nondegeneracy, remainder bounds) stated in the chart
`e` on an open `Ω ⊆ e.target`.

* `FirstSurfaceChartCGO.toLocalCGO` : **`FirstSurfaceLocalCGO` from `FirstSurfaceChartCGO`**, with
  `F = Φ ∘ e⁻¹`, `sR = S ∘ e⁻¹`, `ρ κ = ρY κ ∘ e⁻¹`, `v κ = u κ / s`.
* `FirstSurfaceChartCGOPremise` : the residual premise in this form, and
  `firstSurfaceLocalCGOPremise_of_chartCGO`, `conformalRecoveryPremiseDN_of_chartCGO` : the
  callers.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex Bornology
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι]

/-- **Surface-1 input of Lemma 9 near the face parameter `x₀` of `c k`, as a CGO family on an
enlarged surface `Y` read in a holomorphic chart `e` of `Y`.** `ζ : M → Y` is the embedding
(the push-in `toY`), `Φ` the phase, `S` the conformal factor with `S ∘ ζ = s`, `ρY` the
remainders, `u κ = e^{κ Φ∘ζ}(1 + ρY κ ∘ ζ)` the solutions (`re (u κ)/s`, `im (u κ)/s` solve the
`C₁` equation). The chart reading `Φ₁` is globally `C¹` and agrees with `e ∘ ζ ∘ coordinates⁻¹`
near the face points of `O`. -/
structure FirstSurfaceChartCGO (k : ι) (C₁ : SurfaceConductivityDensity c) (f g : M → ℝ)
    (x₀ : ℝ) where
  O : Set ℝ
  hO : IsOpen O
  hx₀ : x₀ ∈ O
  hOw : O ⊆ stripWindow (c k)
  Φ₁ : E → ℂ
  hΦ₁ : ContDiff ℝ 1 Φ₁
  hdet₁ : ∀ x ∈ O, (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det ≠ 0
  hP₁ : ∀ x ∈ O, chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))) *
      normalizedDensity (C₁.coeff k (stripToFace (x, 0))) *
      (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))))ᵀ =
    (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det • (1 : Mat₂)
  hinj : InjOn (fun x => Φ₁ (stripToFace (x, 0))) O
  /-- The enlarged surface. -/
  Y : Type u
  [instTop : TopologicalSpace Y]
  /-- The embedding of `M`. -/
  ζ : M → Y
  /-- A chart of `Y`. -/
  e : OpenPartialHomeomorph Y ℂ
  Ω : Set ℂ
  hΩ : IsOpen Ω
  hΩc : IsPreconnected Ω
  hΩe : Ω ⊆ e.target
  hOΩ : ∀ x ∈ O, Φ₁ (stripToFace (x, 0)) ∈ Ω
  /-- `Φ₁` reads `e ∘ ζ` near the face points. -/
  hread : ∀ x ∈ O, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
    ζ ((c k).coordinates.symm y) ∈ e.source ∧ Φ₁ y = e (ζ ((c k).coordinates.symm y))
  /-- The phase. -/
  Φ : Y → ℂ
  hΦ : DifferentiableOn ℂ (fun z => Φ (e.symm z)) Ω
  hnc : ∃ z ∈ Ω, deriv (fun z => Φ (e.symm z)) z ≠ 0
  hΦb : ∀ x ∈ O, Φ (ζ ((c k).coordinates.symm (stripToFace (x, 0)))) =
    (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
      I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ)
  /-- The conformal factor. -/
  S : Y → ℝ
  hS : ContDiffOn ℝ 1 (fun z => S (e.symm z)) Ω
  hSpos : ∀ z ∈ Ω, 0 < S (e.symm z)
  s : M → ℝ
  hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s
  hspos : ∀ p, 0 < s p
  hSs : ∀ p, S (ζ p) = s p
  hsγ : ∀ x ∈ O, s ((c k).coordinates.symm (stripToFace (x, 0))) =
    Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)
  /-- The remainders. -/
  ρY : ℂ → Y → ℂ
  hρd : ∀ κ, ∀ z ∈ Ω, DifferentiableAt ℝ (fun w => ρY κ (e.symm w)) z
  hρ0 : ∀ K ⊆ Ω, IsCompact K → ∀ δ > 0, ∀ᶠ κ in cobounded ℂ, ∀ z ∈ K, ‖ρY κ (e.symm z)‖ ≤ δ
  hρ1 : ∀ K ⊆ Ω, IsCompact K → ∀ δ > 0, ∀ᶠ κ in cobounded ℂ, ∀ z ∈ K,
    ‖fderiv ℝ (fun w => ρY κ (e.symm w)) z‖ ≤ δ * ‖κ‖
  /-- The solutions. -/
  u : ℂ → M → ℂ
  hu : ∀ κ p, u κ p = cexp (κ * Φ (ζ p)) * (1 + ρY κ (ζ p))
  hus : ∀ᶠ κ in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (u κ)
  heq : ∀ᶠ κ in cobounded ℂ, ∀ i, ∀ q ∈ (c i).domain,
    chartDivergence (fun x => C₁.coeff i x *ᵥ
      surfaceChartCovector (fun y => (u κ y).re / s y) (c i) x) q = 0 ∧
    chartDivergence (fun x => C₁.coeff i x *ᵥ
      surfaceChartCovector (fun y => (u κ y).im / s y) (c i) x) q = 0

attribute [instance] FirstSurfaceChartCGO.instTop

omit [Fintype ι] in
/-- **`FirstSurfaceLocalCGO` from a CGO family on an enlarged surface read in a chart.** -/
theorem FirstSurfaceChartCGO.toLocalCGO {k : ι} {C₁ : SurfaceConductivityDensity c}
    {f g : M → ℝ} {x₀ : ℝ} (L : FirstSurfaceChartCGO k C₁ f g x₀) :
    Nonempty (FirstSurfaceLocalCGO k C₁ f g x₀) := by
  -- the reading at the face points themselves
  have hface : ∀ x ∈ L.O, L.ζ ((c k).coordinates.symm (stripToFace (x, 0))) ∈ L.e.source ∧
      L.Φ₁ (stripToFace (x, 0)) = L.e (L.ζ ((c k).coordinates.symm (stripToFace (x, 0)))) :=
    fun x hx => (L.hread x hx).self_of_nhdsWithin (face_mem_coordinateClosure k (L.hOw hx))
  have hsymm : ∀ x ∈ L.O, L.e.symm (L.Φ₁ (stripToFace (x, 0))) =
      L.ζ ((c k).coordinates.symm (stripToFace (x, 0))) := fun x hx => by
    rw [(hface x hx).2, L.e.left_inv (hface x hx).1]
  -- the solutions `u κ / s`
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
    hv := ?_ }⟩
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

/-- **Residual hypothesis (surface 1 of Lemma 9, enlarged-surface chart form).** In every
configuration of (C), at every face point of every chart, CGO families of surface 1 on an
enlarged surface read in a chart (`FirstSurfaceChartCGO`) for the claim for `F`
(`(f, g) = (l, h)`) and for the claim for `-iF` (`(f, g) = (-h, l)`). -/
def FirstSurfaceChartCGOPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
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
          Nonempty (FirstSurfaceChartCGO k C₁ l h x) ∧
          Nonempty (FirstSurfaceChartCGO k C₁ (fun z => -h z) l x)

/-- The local-CGO form of the surface-1 premise from the enlarged-surface chart form. -/
theorem firstSurfaceLocalCGOPremise_of_chartCGO [CompactSpace M] [ConnectedSpace M]
    (hP : FirstSurfaceChartCGOPremise c) : FirstSurfaceLocalCGOPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨⟨L⟩, ⟨L'⟩⟩ := hP hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  exact ⟨L.toLocalCGO, L'.toLocalCGO⟩

/-- **B5a caller from enlarged-surface CGO families of surface 1 read in a chart**, the surface-2
strip data with the weighted bound of Lemma 7, and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_chartCGO [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfaceChartCGOPremise c)
    (h2 : SecondSurfaceStripPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_localCGO hc horient root hroot
    (firstSurfaceLocalCGOPremise_of_chartCGO h1) h2

end PLaplaceGenus

#print axioms PLaplaceGenus.FirstSurfaceChartCGO.toLocalCGO
#print axioms PLaplaceGenus.firstSurfaceLocalCGOPremise_of_chartCGO
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_chartCGO
