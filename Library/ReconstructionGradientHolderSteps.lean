import ReconstructionGradientHolderPlanar

/-!
# The planar noncritical gradient Hölder premise: abstract flux and steps

`ReconstructionNoncriticalChartGradientHolderPremise p` (`ReconstructionGradientHolderPlanar`) is
the local `C¹ → C^{1,β}` step for a noncritical `C¹` solution of the weighted planar `p`-flux
equation with smooth Dirichlet data on a flat face. This module

* removes everything specific to the `p`-flux: `ReconstructionQuasilinearChartGradientHolderPremise`
  is the same statement for an abstract flux `P(q, ξ)`, smooth on `K × U` with `D_ξ P` positive
  definite there, `U` open and containing the gradient values;
  `reconstructionNoncriticalChartGradientHolderPremise_of_quasilinear` derives the `p`-specific
  premise through the structure conditions `rr_contDiffOn_weightedFlux` and
  `rr_weightedFlux_fderiv_pos`;
* splits the abstract premise into two steps (`reconstructionQuasilinearChartGradientHolderPremise_of_steps`):
  - `ReconstructionTangentialHolderStep`: the tangential derivative `∂₁u = v · 1` is Hölder on a
    smaller patch (difference quotients `v_h` in the tangential direction solve
    `∂ᵢ(B_hⁱʲ ∂ⱼ v_h + F_hⁱ) = 0` with `B_h` uniformly elliptic and **uniformly continuous**, uniformly
    in `h`, and a uniform `C^α` estimate passes to the limit);
  - `ReconstructionNormalHolderStep`: if moreover `∂₁u` is Hölder, the whole gradient is Hölder on
    a smaller patch (the normal derivative).

The coordinate `q 0` is the normal coordinate (the face is `q 0 = 0`), `q 1` is tangential.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace Metric
open scoped Manifold ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **Abstract quasilinear gradient Hölder premise.** For an abstract flux `P(q, ξ)` which is
smooth on `K × U` (`U` open) with `D_ξ P(q, ξ)` positive definite there: a function `u`
continuous on `K = rrClosedPatch q₀ r`, differentiable on the open patch with gradient `v`
continuous on `K` and with values in `U`, equal on the flat face to a function `ψ` smooth on `K`,
whose flux `P(q, v q)` is weakly divergence free against smooth tests supported in the open
patch, has a gradient which is Hölder on a smaller closed patch. -/
def ReconstructionQuasilinearChartGradientHolderPremise : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ),
    0 ≤ q₀ 0 → 0 < r → IsOpen U →
    ContDiffOn ℝ ∞ (fun z : ChartPlane × Covector => P z.1 z.2) (rrClosedPatch q₀ r ×ˢ U) →
    (∀ q ∈ rrClosedPatch q₀ r, ∀ ξ ∈ U, ∀ η : Covector, η ≠ 0 →
      0 < fderiv ℝ (P q) ξ η ⬝ᵥ η) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    ContinuousOn v (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, v q ∈ U) →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ φ q (WithLp.toLp 2 (P q (v q)))) = 0) →
    ∃ r' : ℝ, ∃ β K : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < β ∧
      HolderOnWith K β v (rrClosedPatch q₀ r')

/-- The abstract premise gives the `p`-specific planar premise, with `U = {ξ ≠ 0}`. -/
theorem reconstructionNoncriticalChartGradientHolderPremise_of_quasilinear {p : ℝ}
    (h : ReconstructionQuasilinearChartGradientHolderPremise) :
    ReconstructionNoncriticalChartGradientHolderPremise p := by
  intro hp G s u ψ v q₀ r hq₀ hr hG hGpos hs hspos hu hdu hvc hv0 hψ hface hweak
  refine h (fun q ξ => pChartFlux p (weightedPChartMatrix p (s q) (G q)) ξ) {ξ | ξ ≠ 0} u ψ v
    q₀ r hq₀ hr isOpen_ne ?_ ?_ hu hdu hvc hv0 hψ hface hweak
  · refine rr_contDiffOn_weightedFlux hp (S := rrClosedPatch q₀ r ×ˢ {ξ : Covector | ξ ≠ 0})
      (G := fun z => G z.1) (s := fun z => s z.1) (ξ := fun z => z.2)
      (fun k l => (hG k l).comp contDiffOn_fst fun z hz => hz.1) (fun z hz => hGpos z.1 hz.1)
      (hs.comp contDiffOn_fst fun z hz => hz.1) (fun z hz => hspos z.1 hz.1)
      (fun i => contDiffOn_pi.mp contDiffOn_snd i) (fun z hz => hz.2)
  · intro q hq ξ hξ η hη
    exact rr_weightedFlux_fderiv_pos hp (hspos q hq) (hGpos q hq) hξ hη

/-- The hypotheses of `ReconstructionQuasilinearChartGradientHolderPremise`, bundled. -/
structure RGHData (P : ChartPlane → Covector → Covector) (U : Set Covector)
    (u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) : Prop where
  hq₀ : 0 ≤ q₀ 0
  hr : 0 < r
  hU : IsOpen U
  hP : ContDiffOn ℝ ∞ (fun z : ChartPlane × Covector => P z.1 z.2) (rrClosedPatch q₀ r ×ˢ U)
  hPpos : ∀ q ∈ rrClosedPatch q₀ r, ∀ ξ ∈ U, ∀ η : Covector, η ≠ 0 →
    0 < fderiv ℝ (P q) ξ η ⬝ᵥ η
  hu : ContinuousOn u (rrClosedPatch q₀ r)
  hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q
  hvc : ContinuousOn v (rrClosedPatch q₀ r)
  hvU : ∀ q ∈ rrClosedPatch q₀ r, v q ∈ U
  hψ : ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r)
  hface : ∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q
  hweak : ∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
    (∫ q in rrPatch q₀ r, fderiv ℝ φ q (WithLp.toLp 2 (P q (v q)))) = 0

/-- The data restrict to every smaller patch. -/
theorem RGHData.mono {P : ChartPlane → Covector → Covector} {U : Set Covector}
    {u ψ : ChartPlane → ℝ} {v : ChartPlane → Covector} {q₀ : ChartPlane} {r : ℝ}
    (d : RGHData P U u ψ v q₀ r) {r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) :
    RGHData P U u ψ v q₀ r' where
  hq₀ := d.hq₀
  hr := hr'
  hU := d.hU
  hP := d.hP.mono (prod_mono (rrClosedPatch_mono q₀ h) subset_rfl)
  hPpos q hq := d.hPpos q (rrClosedPatch_mono q₀ h hq)
  hu := d.hu.mono (rrClosedPatch_mono q₀ h)
  hdu q hq := d.hdu q (rrPatch_mono q₀ h hq)
  hvc := d.hvc.mono (rrClosedPatch_mono q₀ h)
  hvU q hq := d.hvU q (rrClosedPatch_mono q₀ h hq)
  hψ := d.hψ.mono (rrClosedPatch_mono q₀ h)
  hface q hq := d.hface q (rrClosedPatch_mono q₀ h hq)
  hweak φ hφ hφs := by
    rw [← rr_setIntegral_patch_eq q₀ h φ hφs]
    exact d.hweak φ hφ (hφs.trans (rrPatch_mono q₀ h))

/-- **Tangential Hölder step** (ours, given the linear theory). The tangential derivative
`∂₁u = v · 1` is Hölder on a smaller closed patch. -/
def ReconstructionTangentialHolderStep : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ),
    RGHData P U u ψ v q₀ r →
    ∃ r' : ℝ, ∃ γ Kt : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < γ ∧
      HolderOnWith Kt γ (fun q => v q 1) (rrClosedPatch q₀ r')

/-- **Normal Hölder step** (ours, given the linear theory). If moreover the tangential
derivative `∂₁u` is Hölder on the patch, the whole gradient is Hölder on a smaller closed
patch. -/
def ReconstructionNormalHolderStep : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) (γ Kt : ℝ≥0),
    RGHData P U u ψ v q₀ r → 0 < γ →
    HolderOnWith Kt γ (fun q => v q 1) (rrClosedPatch q₀ r) →
    ∃ r' : ℝ, ∃ β K : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < β ∧
      HolderOnWith K β v (rrClosedPatch q₀ r')

/-- **Assembly**: the two steps give the abstract quasilinear gradient Hölder premise. -/
theorem reconstructionQuasilinearChartGradientHolderPremise_of_steps
    (htan : ReconstructionTangentialHolderStep) (hnor : ReconstructionNormalHolderStep) :
    ReconstructionQuasilinearChartGradientHolderPremise := by
  intro P U u ψ v q₀ r hq₀ hr hU hP hPpos hu hdu hvc hvU hψ hface hweak
  have d : RGHData P U u ψ v q₀ r :=
    ⟨hq₀, hr, hU, hP, hPpos, hu, hdu, hvc, hvU, hψ, hface, hweak⟩
  obtain ⟨r₁, γ, Kt, hr₁, hr₁r, hγ, h₁⟩ := htan P U u ψ v q₀ r d
  obtain ⟨r₂, β, K, hr₂, hr₂r, hβ, h₂⟩ := hnor P U u ψ v q₀ r₁ γ Kt (d.mono hr₁ hr₁r) hγ h₁
  exact ⟨r₂, β, K, hr₂, hr₂r.trans hr₁r, hβ, h₂⟩

/-- The planar `p`-specific premise from the two steps. -/
theorem reconstructionNoncriticalChartGradientHolderPremise_of_steps {p : ℝ}
    (htan : ReconstructionTangentialHolderStep) (hnor : ReconstructionNormalHolderStep) :
    ReconstructionNoncriticalChartGradientHolderPremise p :=
  reconstructionNoncriticalChartGradientHolderPremise_of_quasilinear
    (reconstructionQuasilinearChartGradientHolderPremise_of_steps htan hnor)

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionNoncriticalChartGradientHolderPremise_of_quasilinear
#print axioms PLaplaceGenus.RGHData.mono
#print axioms PLaplaceGenus.reconstructionQuasilinearChartGradientHolderPremise_of_steps
#print axioms PLaplaceGenus.reconstructionNoncriticalChartGradientHolderPremise_of_steps
