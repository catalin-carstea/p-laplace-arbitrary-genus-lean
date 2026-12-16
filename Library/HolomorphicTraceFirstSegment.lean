import HolomorphicTraceSecondFace
import HolomorphicTraceFirstBound

/-!
# Lemma 9: assembling `HolomorphicTraceCGOSegment` from surface-1 data, surface-2 strip data
# and the weighted bound

The structure `HolomorphicTraceCGOSegment` (the chart-level data of Lemma 9 on one face segment)
splits into three groups of fields:

* **surface 1** (`FirstSurfaceSegmentData`): a complex chart reading `Φ₁` conformal for
  `normalizedDensity C₁` along the segment, the boundary arc `γ = Φ₁ ∘ S(·,0)`, the holomorphic `F`
  with boundary values `g + i f`, the weights `σ = s⁻¹`, `s = (det C₁)^{1/4}`, and the exponential
  solutions `σ e^{εtF}(1 + r)` whose real and imaginary parts are smooth `C₁`-solutions `u₁, w₁`;
* **surface 2, traces and currents** (`SecondSurfaceSegmentFields`, produced by
  `exists_secondSurface_segmentFields_ball` from the surface-1 data);
* **surface 2, strip chart** (`SecondSurfaceStripData`): a `C²` strip parametrization `Z` of a
  surface-2 complex chart with Beltrami coefficient `μ`, the harmonic conjugate trace `h̃`, the
  holomorphic `H = g + i g̃`, the conformal weight `sR`, and `C²` chart readings `v` of the
  surface-2 solutions with the derivatives of `v₂` on the arc, plus the weighted bound
  `StripWeightedBound` (the conclusion of Lemma 7 in the chart).

* `holomorphicTraceCGOSegment_of_data` : the segment structure from the three groups.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **Surface-1 data of Lemma 9 on the face segment `Icc a b` of the chart `c k`**, for the claim
`d(f|∂) = (⋆ dg)|∂`: a complex chart reading `Φ₁` of surface 1 (conformal for
`normalizedDensity C₁` along the face), the arc `γ = Φ₁ ∘ S(·,0)` with velocity
`γ' = DΦ₁ (S_* e_x)`, a holomorphic `F` on a preconnected `U ⊇ γ(Icc a b)` with nonvanishing
derivative somewhere and boundary values `F(γ x) = g(S(x,0)) + i f(S(x,0))`, the weights
`σ = s⁻¹` with `s(γ x) = (det C₁)^{1/4}`, and the exponential solutions `σ e^{εtF}(1 + r)` of
Lemma 6 (remainder asymptotics `hr0`, `hr1`) with real and imaginary parts the smooth
`C₁`-solutions `u₁ ε t`, `w₁ ε t` on `M`. -/
structure FirstSurfaceSegmentData (k : ι) (C₁ : SurfaceConductivityDensity c) (f g : M → ℝ)
    (a b : ℝ) where
  Φ₁ : E → ℂ
  D₁ : ℝ → E →L[ℝ] ℂ
  hΦ₁ : ∀ x ∈ Icc a b, HasFDerivAt Φ₁ (D₁ x) (stripToFace (x, 0))
  hdet₁ : ∀ x ∈ Icc a b, (chartComplexJacobian (D₁ x)).det ≠ 0
  hP₁ : ∀ x ∈ Icc a b, chartComplexJacobian (D₁ x) *
      normalizedDensity (C₁.coeff k (stripToFace (x, 0))) * (chartComplexJacobian (D₁ x))ᵀ =
    (chartComplexJacobian (D₁ x)).det • (1 : Mat₂)
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  hγ : Continuous γ
  hγΦ : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, γ y = Φ₁ (stripToFace (y, 0))
  hγ'D : ∀ x ∈ Icc a b, γ' x = D₁ x (EuclideanSpace.single 1 (-1))
  hγinj : InjOn γ (Ioo a b)
  hγ'0 : ∀ x ∈ Ioo a b, γ' x ≠ 0
  U : Set ℂ
  hU : IsPreconnected U
  F : ℂ → ℂ
  hFU : AnalyticOnNhd ℂ F U
  hnc : ∃ z ∈ U, deriv F z ≠ 0
  hγU : ∀ x ∈ Icc a b, γ x ∈ U
  hb₀ : Continuous fun x => deriv F (γ x) * γ' x
  hFb : ∀ x ∈ Icc a b, F (γ x) =
    (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
      I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ)
  σ : ℂ → ℂ
  s : ℂ → ℂ
  Lσ : ℂ → ℂ →L[ℝ] ℂ
  Mb : ℝ
  hMb : 0 ≤ Mb
  hσ : ∀ x ∈ Icc a b, HasFDerivAt σ (Lσ (γ x)) (γ x)
  hsσ : ∀ x ∈ Icc a b, s (γ x) * σ (γ x) = 1
  hbd : ∀ x ∈ Icc a b, ‖s (γ x)‖ ≤ Mb ∧ ‖Lσ (γ x)‖ ≤ Mb ∧ ‖deriv F (γ x)‖ ≤ Mb ∧ ‖γ' x‖ ≤ Mb
  hsγ : ∀ x ∈ Icc a b,
    s (γ x) = ((Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det) : ℝ) : ℂ)
  r : ℝ → ℝ → ℂ → ℂ
  hr : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (r ε t) (γ x)
  hr0 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
    ‖r ε t (γ x)‖ ≤ δ
  hr1 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
    ‖fderiv ℝ (r ε t) (γ x)‖ ≤ δ * t
  u₁ : ℝ → ℝ → M → ℝ
  w₁ : ℝ → ℝ → M → ℝ
  hu₁ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₁ ε t)
  hw₁ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ ε t)
  hdivu₁ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
    chartDivergence (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (u₁ ε t) (c k') x) q = 0
  hdivw₁ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
    chartDivergence (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (w₁ ε t) (c k') x) q = 0
  hread₁ : ∀ ε t, ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
    σ (Φ₁ y) * cexp (((ε * t : ℝ) : ℂ) * F (Φ₁ y)) * (1 + r ε t (Φ₁ y)) =
      (u₁ ε t ((c k).coordinates.symm y) : ℂ) + I * (w₁ ε t ((c k).coordinates.symm y) : ℂ)

namespace FirstSurfaceSegmentData

variable {k : ι} {C₁ : SurfaceConductivityDensity c} {f g : M → ℝ} {a b : ℝ}

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The arc derivative `γ' = DΦ₁ (S_* e_x)`. -/
theorem hasDerivAt_γ (D : FirstSurfaceSegmentData k C₁ f g a b) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivAt D.γ (D.γ' x) x := by
  have h := (D.hΦ₁ x hx).comp_hasDerivAt x (hasDerivAt_stripToFace_face x)
  rw [← D.hγ'D x hx] at h
  have hev : D.γ =ᶠ[𝓝 x] fun y => D.Φ₁ (stripToFace (y, 0)) := D.hγΦ x hx
  exact h.congr_of_eventuallyEq hev

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The surface-1 exponential solutions are real differentiable on the arc. -/
theorem differentiableAt_v₁ (D : FirstSurfaceSegmentData k C₁ f g a b) (ε t : ℝ) {x : ℝ}
    (hx : x ∈ Icc a b) :
    DifferentiableAt ℝ
      (fun z => D.σ z * cexp (((ε * t : ℝ) : ℂ) * D.F z) * (1 + D.r ε t z)) (D.γ x) := by
  have hF : DifferentiableAt ℝ D.F (D.γ x) :=
    ((D.hFU (D.γ x) (D.hγU x hx)).differentiableAt).restrictScalars ℝ
  have hE : DifferentiableAt ℝ (fun z => cexp (((ε * t : ℝ) : ℂ) * D.F z)) (D.γ x) :=
    (hF.const_mul _).cexp
  exact ((D.hσ x hx).differentiableAt.mul hE).mul
    ((differentiableAt_const _).add (D.hr ε t x hx))

end FirstSurfaceSegmentData

/-- **Named hypothesis (the weighted bound of Lemma 7 in the surface-2 strip chart).** On the
strip rectangle `Icc a b ×ˢ Icc 0 η`, for `ε = ±1` and all large `t`, the chart readings `v ε t`
of the surface-2 solutions satisfy `e^{-εt Re H(Z)} · sR(Z) · |Dv ε t (Z)| ≤ C₀ t`. -/
def StripWeightedBound (a b η : ℝ) (Z : ℝ × ℝ → ℂ) (H : ℂ → ℂ) (sR : ℂ → ℝ)
    (v : ℝ → ℝ → ℂ → ℂ) : Prop :=
  ∃ C₀ : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
    Real.exp (-((ε * t) * (H (Z p)).re)) * (sR (Z p) * ‖fderiv ℝ (v ε t) (Z p)‖) ≤ C₀ * t

/-- **Surface-2 strip chart data on the face segment** for the surface-2 arc `γ₂` (velocity
`γ₂'`), weights `s₂` and solutions `v₂` (as in `SecondSurfaceSegmentFields`), and the claim for
`g` with density `N`: a `C²` strip parametrization `Z : W → V` of an open set `V` of the surface-2
complex chart, with face values `Z(x,0) = γ₂ x`, `Z_x(x,0) = γ₂' x` and strip Beltrami coefficient
`μ` (`C¹`, `Im μ > 0` on the face, `Z_x μ = Z_y` near the rectangle); the boundary values `ht` of a
harmonic conjugate (`d(ht) = (⋆_N dg)(S_* e_x)`); `H` `C¹` on `V`, holomorphic on the closed
rectangle (`∂̄H = 0` on `Z(R)`), with
`H(γ₂ x) = g(S(x,0)) + i ht x`; the conformal weight `sR` (`C¹`, positive on `Z(R)`,
`sR(γ₂ x) = s₂ x`); and `C²` readings `v ε t` on `V` of the surface-2 solutions, solving
`div (sR² ∇v) = 0` on `Z(R)`, with the derivatives of `v₂ ε t` on the arc. -/
structure SecondSurfaceStripData (d : RelativelyCompactSurfaceChart M) (N : E → Mat₂)
    (g : M → ℝ) (a b : ℝ) (γ₂ γ₂' : ℝ → ℂ) (s₂ : ℝ → ℝ) (v₂ : ℝ → ℝ → ℂ → ℂ) where
  η : ℝ
  hη : 0 < η
  μ : ℝ × ℝ → ℂ
  hμ : ContDiff ℝ 1 μ
  hμim : ∀ x ∈ Icc a b, 0 < (μ (x, 0)).im
  ht : ℝ → ℝ
  hht : ContDiff ℝ 2 ht
  hstar : ∀ x ∈ Icc a b, HasDerivAt ht (faceTangentPairing (chartHodgeStar
    (N (stripToFace (x, 0))) (surfaceChartCovector g d (stripToFace (x, 0))))) x
  W : Set (ℝ × ℝ)
  V : Set ℂ
  hW : IsOpen W
  hV : IsOpen V
  hRW : Icc a b ×ˢ Icc 0 η ⊆ W
  Z : ℝ × ℝ → ℂ
  hZ : ContDiffOn ℝ 2 Z W
  hZV : MapsTo Z W V
  H : ℂ → ℂ
  hH : ContDiffOn ℝ 1 H V
  hHz : ∀ p ∈ Icc a b ×ˢ Icc 0 η, dzbar H (Z p) = 0
  sR : ℂ → ℝ
  hsR : ContDiffOn ℝ 1 sR V
  v : ℝ → ℝ → ℂ → ℂ
  hv : ∀ ε t, ContDiffOn ℝ 2 (v ε t) V
  hs0 : ∀ p ∈ Icc a b ×ˢ Icc 0 η, 0 < sR (Z p)
  hdiv : ∀ ε t, ∀ p ∈ Icc a b ×ˢ Icc 0 η, (sR (Z p) : ℂ) * Δ (v ε t) (Z p) +
    2 * ((fderiv ℝ sR (Z p) 1 : ℂ) * fderiv ℝ (v ε t) (Z p) 1 +
      (fderiv ℝ sR (Z p) I : ℂ) * fderiv ℝ (v ε t) (Z p) I) = 0
  hμZ : ∀ p ∈ Icc a b ×ˢ Icc 0 η, ∀ᶠ q in 𝓝 p,
    fderiv ℝ Z q (1, 0) * μ q = fderiv ℝ Z q (0, 1)
  hZ0 : ∀ x ∈ Icc a b, Z (x, 0) = γ₂ x
  hZx : ∀ x ∈ Icc a b, fderiv ℝ Z (x, 0) (1, 0) = γ₂' x
  hsγ : ∀ x ∈ Icc a b, sR (γ₂ x) = s₂ x
  hHγ : ∀ x ∈ Icc a b, H (γ₂ x) =
    (g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ)
  hvD : ∀ ε t, ∀ x ∈ Icc a b, fderiv ℝ (v ε t) (γ₂ x) = fderiv ℝ (v₂ ε t) (γ₂ x)

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- **Assembly of the segment data.** Surface-1 data, the surface-2 trace/current fields for
them, surface-2 strip chart data and the weighted bound give `HolomorphicTraceCGOSegment`. -/
theorem holomorphicTraceCGOSegment_of_data {k : ι} {C₁ C₂ : SurfaceConductivityDensity c}
    {N : E → Mat₂} {f g : M → ℝ} {a b : ℝ} {Φ₂ : E → ℂ}
    (D₁ : FirstSurfaceSegmentData k C₁ f g a b)
    (D₂ : SecondSurfaceSegmentFields k C₁ C₂ Φ₂ a b D₁.σ D₁.F D₁.s D₁.r D₁.γ D₁.γ')
    (S : SecondSurfaceStripData (c k) N g a b D₂.γ₂ D₂.γ₂' D₂.s₂ D₂.v₂)
    (hWb : StripWeightedBound a b S.η S.Z S.H S.sR S.v) :
    Nonempty (HolomorphicTraceCGOSegment (c k) N f g a b) := by
  obtain ⟨C₀, hWb⟩ := hWb
  obtain ⟨Cb, β, hβC, hβ, hbound⟩ := exists_segment_strip_coeff'' (d := c k) (g := g)
    S.hη.le S.hW S.hV S.hRW S.hZ S.hZV S.hH S.hHz S.hsR S.hv S.hs0 S.hdiv S.hμZ S.hZ0 S.hZx S.hsγ
    S.hHγ hWb
  refine ⟨⟨S.η, Cb, D₁.Mb, S.hη, D₁.hMb, S.μ, S.hμ, S.hμim, S.ht, S.hht, S.hstar, D₁.U, D₁.hU,
    D₁.F, D₁.σ, D₁.s, D₁.hFU, D₁.hnc, D₁.γ, D₁.γ', D₁.hγ, fun x hx => D₁.hasDerivAt_γ hx,
    D₁.hγU, D₁.hγinj, D₁.hγ'0, D₁.hb₀, D₁.Lσ, D₁.hσ, D₁.hsσ, D₁.hbd, D₁.hFb, D₁.r, D₁.hr,
    D₁.hr0, D₁.hr1, D₂.γ₂, D₂.γ₂', D₂.v₂, D₂.s₁, D₂.s₂, D₂.hγ₂, D₂.hsγ, D₂.hv₂, D₂.htrace,
    D₂.hcur, D₂.hs, D₂.hs0, β, hβC, ?_, hbound⟩⟩
  intro ε t x hx
  rw [hβ ε t x hx, S.hvD ε t x hx]

end PLaplaceGenus

#print axioms PLaplaceGenus.FirstSurfaceSegmentData.hasDerivAt_γ
#print axioms PLaplaceGenus.FirstSurfaceSegmentData.differentiableAt_v₁
#print axioms PLaplaceGenus.holomorphicTraceCGOSegment_of_data
