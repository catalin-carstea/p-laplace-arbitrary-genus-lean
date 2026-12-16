import HolomorphicTraceClaimSegment
import ConformalRecoveryAssemblyLemma9

/-!
# Claim (C) of Lemma 9 from exponential solutions on face segments

`HolomorphicTraceClaimPremise` (premise (C) of `conformalRecoveryPremiseDN_of_claim`) asks, in
the strip parameter `x` of every chart face, for

* `deriv (l ∘ S(·,0)) x = (⋆₂ dh)(S_* e_x)` (the claim `(⋆₂dh)|∂ = dw|∂` for `F`), and
* `deriv (-h ∘ S(·,0)) x = (⋆₂ dl)(S_* e_x)` (the claim for `-iF`).

Both are instances of `StripStarClaimAt d N f g x` : `deriv (f ∘ S(·,0)) x = (⋆_N dg)(S_* e_x)`.

This file reduces (C) to the chart-level data of `holomorphicTrace_boundary_claim_chart_of_cgo`
on face segments, with three steps done here:

1. **Covering.** Each face point needs only one nondegenerate segment `Icc a b` around it in the
   window; `exists_Icc_subset_of_mem_nhds` lets a producer shrink to any neighbourhood (e.g. a
   complex chart domain of the realization).
2. **Measured identity.** The hypothesis `hmeas` of the chart claim is derived from
   `hmeas_of_trace_current`: equal boundary traces `v₁|∂ = v₂|∂`, equal pulled-back currents and
   equal `s` on the boundary. The surface-1 solution `σ e^{εtF}(1+r)` is differentiable
   automatically.
3. **Global `C²` extension.** The chart claim requires `w ∈ C²(ℝ)`; the strip trace of `f` is only
   smooth on the window. `exists_contDiff_eventuallyEq_of_contDiffOn` replaces it by a global
   function agreeing near the segment, and the derivative is local.

Also the identity `h = u` on the boundary (hypothesis `hhu`) is automatic, since both the real
part of `F` on the arc and the boundary value of `Re H` are read from `g ∘ S(·,0)`.

* `HolomorphicTraceCGOSegment d N f g a b` : the remaining chart-level data on one segment.
* `HolomorphicTraceCGOSegment.claim` : the strip claim on the whole segment.
* `HolomorphicTraceCGOSegmentPremise c` : at every face point of every chart, segments with
  data for `(f, g) = (l, h)` and for `(f, g) = (-h, l)`.
* `holomorphicTraceClaimPremise_of_cgoSegments` : (C) from it.
-/

open Set Filter Metric Topology Complex
open scoped Manifold ContDiff

noncomputable section

namespace PLaplaceGenus

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The strip claim at the parameter `x` of the face of `d`:
`d/dx f(S(x,0)) = (⋆_N dg)(S_* e_x)`. -/
def StripStarClaimAt (d : RelativelyCompactSurfaceChart M) (N : ChartPlane → Mat₂)
    (f g : M → ℝ) (x : ℝ) : Prop :=
  deriv (fun x' => f (d.coordinates.symm (stripToFace (x', 0)))) x =
    faceTangentPairing (chartHodgeStar (N (stripToFace (x, 0)))
      (surfaceChartCovector g d (stripToFace (x, 0))))

/-- **Chart-level data of Lemma 9 on one face segment.** For the claim
`d(f|∂) = (⋆_N dg)|∂` on the strip segment `Icc a b` of the face of `d`. Here, in the notation of
`inverse-uniqueness.tex` (Lemma 9) and of `holomorphicTrace_boundary_claim_chart_of_cgo`:

* `γ, γ'` : the boundary arc in a complex chart of surface 1 and its velocity; `F` the
  holomorphic function there, analytic and nonconstant on the connected `U`, with boundary
  values `F(γ x) = g(S(x,0)) + i f(S(x,0))`;
* `σ = s₁⁻¹` (via `s σ = 1`) and `r` : the exponential solutions `v₁ = σ e^{εtF}(1 + r)` of
  Lemma 6 with the remainder asymptotics `hr0`, `hr1`;
* `γ₂, γ₂', v₂, s₂` : the same boundary arc in a complex chart of surface 2, the surface-2
  solutions with the same trace (`htrace`) and equal pulled-back currents (`hcur`), with
  `s₁ = s₂ ≠ 0` on the arc;
* `ht` : the boundary values of a harmonic conjugate `h̃` with `d(ht) = (⋆_N dg)(S_* e_x)`;
* `β` : the strip coefficients of `B_t = (εt)⁻¹ e^{-εtH} A₂`, `A₂ = s₂ ∂v₂`, `H = g + i h̃`,
  with the uniform bounds `hbound` of Lemma 7 (`|β| ≤ C` and the `d̄`-type bound with the
  Beltrami coefficient `μ` of the strip). -/
structure HolomorphicTraceCGOSegment (d : RelativelyCompactSurfaceChart M)
    (N : ChartPlane → Mat₂) (f g : M → ℝ) (a b : ℝ) where
  η : ℝ
  Cb : ℝ
  Mb : ℝ
  hη : 0 < η
  hMb : 0 ≤ Mb
  μ : ℝ × ℝ → ℂ
  hμ : ContDiff ℝ 1 μ
  hμim : ∀ x ∈ Icc a b, 0 < (μ (x, 0)).im
  ht : ℝ → ℝ
  hht : ContDiff ℝ 2 ht
  hstar : ∀ x ∈ Icc a b, HasDerivAt ht (faceTangentPairing (chartHodgeStar
    (N (stripToFace (x, 0))) (surfaceChartCovector g d (stripToFace (x, 0))))) x
  U : Set ℂ
  hU : IsPreconnected U
  F : ℂ → ℂ
  σ : ℂ → ℂ
  s : ℂ → ℂ
  hFU : AnalyticOnNhd ℂ F U
  hnc : ∃ z ∈ U, deriv F z ≠ 0
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  hγ : Continuous γ
  hγd : ∀ x ∈ Icc a b, HasDerivAt γ (γ' x) x
  hγU : ∀ x ∈ Icc a b, γ x ∈ U
  hγinj : InjOn γ (Ioo a b)
  hγ' : ∀ x ∈ Ioo a b, γ' x ≠ 0
  hb₀ : Continuous fun x => deriv F (γ x) * γ' x
  Lσ : ℂ → ℂ →L[ℝ] ℂ
  hσ : ∀ x ∈ Icc a b, HasFDerivAt σ (Lσ (γ x)) (γ x)
  hsσ : ∀ x ∈ Icc a b, s (γ x) * σ (γ x) = 1
  hbd : ∀ x ∈ Icc a b, ‖s (γ x)‖ ≤ Mb ∧ ‖Lσ (γ x)‖ ≤ Mb ∧ ‖deriv F (γ x)‖ ≤ Mb ∧ ‖γ' x‖ ≤ Mb
  hFb : ∀ x ∈ Icc a b, F (γ x) =
    (g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) +
      I * (f (d.coordinates.symm (stripToFace (x, 0))) : ℂ)
  r : ℝ → ℝ → ℂ → ℂ
  hr : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (r ε t) (γ x)
  hr0 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
    ‖r ε t (γ x)‖ ≤ δ
  hr1 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
    ‖fderiv ℝ (r ε t) (γ x)‖ ≤ δ * t
  γ₂ : ℝ → ℂ
  γ₂' : ℝ → ℂ
  v₂ : ℝ → ℝ → ℂ → ℂ
  s₁ : ℝ → ℝ
  s₂ : ℝ → ℝ
  hγ₂ : ∀ x ∈ Icc a b, HasDerivAt γ₂ (γ₂' x) x
  hsγ : ∀ x ∈ Icc a b, s (γ x) = (s₁ x : ℂ)
  hv₂ : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (v₂ ε t) (γ₂ x)
  htrace : ∀ ε t, ∀ x ∈ Icc a b,
    (fun y => σ (γ y) * cexp (((ε * t : ℝ) : ℂ) * F (γ y)) * (1 + r ε t (γ y))) =ᶠ[𝓝 x]
      fun y => v₂ ε t (γ₂ y)
  hcur : ∀ ε t, ∀ x ∈ Icc a b,
    (s₁ x : ℂ) ^ 2 * isoStar (fderiv ℝ
      (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x)) (γ' x) =
    (s₂ x : ℂ) ^ 2 * isoStar (fderiv ℝ (v₂ ε t) (γ₂ x)) (γ₂' x)
  hs : ∀ x ∈ Icc a b, s₁ x = s₂ x
  hs0 : ∀ x ∈ Icc a b, s₁ x ≠ 0
  β : ℝ → ℝ → ℝ × ℝ → ℂ
  hβC : ∀ ε t, ContDiff ℝ 1 (β ε t)
  hβ : ∀ ε t, ∀ x ∈ Icc a b, β ε t (x, 0) = ((ε * t : ℝ) : ℂ)⁻¹ *
    cexp (-((ε * t : ℝ) : ℂ) *
      ((g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ))) *
    ((s₂ x : ℂ) * wirtD (fderiv ℝ (v₂ ε t) (γ₂ x)) * γ₂' x)
  hbound : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
    ‖β ε t p‖ ≤ Cb ∧
      ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤ Cb

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The surface-1 exponential solution `σ e^{kF}(1 + r)` is real differentiable on the arc. -/
theorem HolomorphicTraceCGOSegment.differentiableAt_v₁ {d : RelativelyCompactSurfaceChart M}
    {N : ChartPlane → Mat₂} {f g : M → ℝ} {a b : ℝ} (D : HolomorphicTraceCGOSegment d N f g a b)
    (ε t : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    DifferentiableAt ℝ
      (fun z => D.σ z * cexp (((ε * t : ℝ) : ℂ) * D.F z) * (1 + D.r ε t z)) (D.γ x) := by
  have hF : DifferentiableAt ℝ D.F (D.γ x) :=
    ((D.hFU (D.γ x) (D.hγU x hx)).differentiableAt).restrictScalars ℝ
  have hE : DifferentiableAt ℝ (fun z => cexp (((ε * t : ℝ) : ℂ) * D.F z)) (D.γ x) :=
    (hF.const_mul _).cexp
  exact ((D.hσ x hx).differentiableAt.mul hE).mul
    ((differentiableAt_const _).add (D.hr ε t x hx))

omit [T2Space M] in
/-- **The strip claim on a face segment** from the chart-level data, through
`holomorphicTrace_boundary_claim_chart_of_cgo` (with `hmeas` from `hmeas_of_trace_current`). -/
theorem HolomorphicTraceCGOSegment.claim {d : RelativelyCompactSurfaceChart M}
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {N : ChartPlane → Mat₂} {f g : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (hab : a < b) (hwin : Icc a b ⊆ stripWindow d)
    (D : HolomorphicTraceCGOSegment d N f g a b) :
    ∀ x ∈ Icc a b, StripStarClaimAt d N f g x := by
  set L : ℝ → ℝ := fun x => f (d.coordinates.symm (stripToFace (x, 0))) with hL
  obtain ⟨w, hw, hwL⟩ := exists_contDiff_eventuallyEq_of_contDiffOn (n := 2)
    (isOpen_stripWindow d) ((contDiffOn_stripTrace d hd hf).of_le (by norm_cast)) hwin
  have hmeas := hmeas_of_trace_current (F := D.F) (σ := D.σ) (s := D.s) (r := D.r)
    (A₂ := fun ε t x => (D.s₂ x : ℂ) * wirtD (fderiv ℝ (D.v₂ ε t) (D.γ₂ x)) * D.γ₂' x)
    D.hγd D.hγ₂ D.hsγ (fun ε t x hx => D.differentiableAt_v₁ ε t hx) D.hv₂ D.htrace D.hcur
    D.hs D.hs0 (fun _ _ _ _ => rfl)
  have hmain := holomorphicTrace_boundary_claim_chart_of_cgo hab D.hη D.hMb D.hμ D.hμim
    (w := w) (u := fun x => g (d.coordinates.symm (stripToFace (x, 0))))
    (h := fun x => g (d.coordinates.symm (stripToFace (x, 0))))
    hw D.hht D.hstar D.hU D.hFU D.hnc D.hγ D.hγU D.hγinj D.hγ' D.hb₀ D.hσ D.hsσ D.hbd
    (fun x hx => by rw [D.hFb x hx, (hwL x hx).eq_of_nhds]) (fun _ _ => rfl)
    D.hr D.hr0 D.hr1 hmeas D.hβC D.hβ D.hbound
  intro x hx
  unfold StripStarClaimAt
  rw [← (hwL x hx).deriv_eq]
  exact hmain x hx

omit [T2Space M] in
/-- **Pointwise strip claim from segments (covering step).** If every point of the strip window
lies in some nondegenerate segment inside the window carrying the chart-level data, the strip
claim holds at every point of the window. -/
theorem stripStarClaim_of_cgoSegments {d : RelativelyCompactSurfaceChart M}
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {N : ChartPlane → Mat₂} {f g : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hseg : ∀ x ∈ stripWindow d, ∃ a b, a < b ∧ x ∈ Icc a b ∧ Icc a b ⊆ stripWindow d ∧
      Nonempty (HolomorphicTraceCGOSegment d N f g a b)) :
    ∀ x ∈ stripWindow d, StripStarClaimAt d N f g x := by
  intro x hx
  obtain ⟨a, b, hab, hxab, hsub, ⟨D⟩⟩ := hseg x hx
  exact D.claim hd hf hab hsub x hxab

variable {ι : Type*} [Fintype ι]

/-- **Residual of (C): chart-level data on face segments.** For every configuration of (C) and
every face point of every chart, a nondegenerate segment in the window around it carrying the
chart-level data of Lemma 9 for the claim for `F` (`(f, g) = (l, h)`), and one for the claim for
`-iF` (`(f, g) = (-h, l)`), with `N = normalizedDensity C₂`. -/
def HolomorphicTraceCGOSegmentPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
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
          (∃ a b, a < b ∧ x ∈ Icc a b ∧ Icc a b ⊆ stripWindow (c k) ∧
            Nonempty (HolomorphicTraceCGOSegment (c k)
              (fun q => normalizedDensity (C₂.coeff k q)) l h a b)) ∧
          (∃ a b, a < b ∧ x ∈ Icc a b ∧ Icc a b ⊆ stripWindow (c k) ∧
            Nonempty (HolomorphicTraceCGOSegment (c k)
              (fun q => normalizedDensity (C₂.coeff k q)) (fun z => -h z) l a b))

/-- **(C) from chart-level data on face segments.** -/
theorem holomorphicTraceClaimPremise_of_cgoSegments {c : ι → RelativelyCompactSurfaceChart M}
    [CompactSpace M] [ConnectedSpace M] (hP : HolomorphicTraceCGOSegmentPremise c) :
    HolomorphicTraceClaimPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr
  have hP' := hP hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr
  refine ⟨fun k x hx => ?_, fun k x hx => ?_⟩
  · exact stripStarClaim_of_cgoSegments (hA.mem_atlas k) hl
      (fun y hy => (hP' k y hy).1) x hx
  · exact stripStarClaim_of_cgoSegments (hA.mem_atlas k) hh.neg
      (fun y hy => (hP' k y hy).2) x hx

/-- **B5a from (R), (D), the segment data, and (S).** The frozen caller
`conformalRecoveryPremiseDN_of_claim` with (C) supplied by
`holomorphicTraceClaimPremise_of_cgoSegments`. -/
theorem conformalRecoveryPremiseDN_of_cgoSegments {c : ι → RelativelyCompactSurfaceChart M}
    [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hR : EnlargedRealizationPremise c) (hD : HarmonicTraceExtensionPremise c)
    (hP : HolomorphicTraceCGOSegmentPremise c) (hS : ConformalMapSmoothnessPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_claim hc horient hR hD
    (holomorphicTraceClaimPremise_of_cgoSegments hP) hS

end PLaplaceGenus

#print axioms PLaplaceGenus.HolomorphicTraceCGOSegment.differentiableAt_v₁
#print axioms PLaplaceGenus.HolomorphicTraceCGOSegment.claim
#print axioms PLaplaceGenus.stripStarClaim_of_cgoSegments
#print axioms PLaplaceGenus.holomorphicTraceClaimPremise_of_cgoSegments
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_cgoSegments
