import ReconstructionRegularityDifferenceQuotient

/-!
# Reconstruction, task 2: the noncritical bootstrap, premises and assembly

This module splits `ReconstructionQuasilinearChartRegularityPremise` (the noncritical upgrade
of `prop:reg`, `inbox/p_Laplace_arbitrary_genus.tex`, lines 621–675, for an abstract flux) into

* two **general linear regularity theorems** absent from Mathlib, Tau Ceti and the paper tree,
  stated as typed premises with their textbook references:
  - `ReconstructionFlatDivergenceSchauderPremise`: the interior and flat-boundary `C^{1,β}`
    Schauder estimate for `C^{1,β}` weak solutions of linear divergence-form equations
    `∂ᵢ(aⁱʲ ∂ⱼ w + fⁱ) = 0` with Hölder coefficients and `C^{1,β}` Dirichlet data
    (Gilbarg–Trudinger, Theorems 8.32 and 8.33);
  - `ReconstructionFlatNondivergenceSchauderPremise`: higher interior and flat-boundary
    regularity `C^{k,γ}` coefficients and data `⇒ C^{k+2,γ}` for `C^{2,γ}` solutions of linear
    nondivergence equations (Gilbarg–Trudinger, Lemma 6.18, Theorem 6.19 and the flat-boundary
    form of their proof);
* three **application-specific steps** (ours), each a precisely typed statement about the
  quasilinear problem `RBQuasilinearData`:
  - `ReconstructionTangentialStep`: the tangential derivative `∂₁u` is `C^{1,γ}` up to the face
    (difference quotients, uniform Hölder bounds on `B_h`, `F_h`, the estimate, the limit);
  - `ReconstructionNormalStep`: then `∇u` is `C^{1,γ}` (the flux component `P₀(q, ∂u)` and the
    implicit function theorem);
  - `ReconstructionHolderBootstrapStep`: then `u` is `C^∞` at `q₀` (the classical equation and
    the Schauder bootstrap).

`reconstructionQuasilinearChartRegularityPremise_of_steps` assembles the three steps into
`ReconstructionQuasilinearChartRegularityPremise`. The steps are proved, or reduced further, in
the modules `ReconstructionBootstrap*`.

The coordinate `q 0` is the normal coordinate (the face is `q 0 = 0`), `q 1` is tangential.

Hölder spaces are `RBHolderC γ S k F f`: `f` is bounded on `S` and, for `k > 0`,
differentiable within `S` with `fderivWithin ℝ f S` in `RBHolderC γ S (k - 1)`; for `k = 0`,
`f` is bounded and `γ`-Hölder on `S`. On the convex closed patches used here, which have nonempty
interior, this is the usual `C^{k,γ}(S)`.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace Metric
open scoped Manifold ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus

/-- `C^{k,γ}` regularity on a set `S` of the chart plane, by recursion on `k` through
`fderivWithin`. -/
def RBHolderC (γ : ℝ≥0) (S : Set ChartPlane) :
    ℕ → (F : Type) → [NormedAddCommGroup F] → [NormedSpace ℝ F] → (ChartPlane → F) → Prop
  | 0, _, _, _, f => (∃ M : ℝ, ∀ x ∈ S, ‖f x‖ ≤ M) ∧ ∃ K : ℝ≥0, HolderOnWith K γ f S
  | k + 1, F, _, _, f => (∃ M : ℝ, ∀ x ∈ S, ‖f x‖ ≤ M) ∧
      (∀ x ∈ S, DifferentiableWithinAt ℝ f S x) ∧
      RBHolderC γ S k (ChartPlane →L[ℝ] F) (fderivWithin ℝ f S)

/-- **Interior and flat-boundary Schauder estimate for divergence-form equations**
(general linear regularity; Gilbarg–Trudinger, *Elliptic Partial Differential Equations of
Second Order*, Theorem 8.32 (interior) and Theorem 8.33 (boundary portion `T` of class
`C^{1,α}`), in two dimensions with a flat boundary portion). Absent from Mathlib and Tau Ceti,
which has only the interior estimate for `H¹` solutions
(`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`).

For `0 < β < 1`, an ellipticity constant `λ > 0`, a bound `Λ` and a radius `r` there is a
constant `C` such that: on `K = closedBall q₀ r ∩ {0 ≤ q 0}` with open part
`O = ball q₀ r ∩ {0 < q 0}`, let `a` be `λ`-elliptic, bounded by `Λ` and `β`-Hölder with constant
`Λ`, let `f` and the boundary datum `φ` (with gradient `φg` on `O`) be bounded by `M` in `C^{0,β}`
respectively `C^{1,β}`, let `w` be continuous on `K`, bounded by `M`, differentiable on `O` with
gradient `g` which is `β`-Hölder on `K` (with any constant: the a-priori regularity
`w ∈ C^{1,β}(O ∪ T)` of GT 8.33), equal to `φ` on the flat face, and a weak solution of
`∂ᵢ(aⁱʲ ∂ⱼ w + fⁱ) = 0` against smooth tests supported in `O`. Then on the half-size patch `g` is
bounded by `C M` and `β`-Hölder with constant `C M`. -/
def ReconstructionFlatDivergenceSchauderPremise : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (lam Lam r : ℝ), 0 < lam → 0 < r → ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g φg : ChartPlane → Covector) (w φ : ChartPlane → ℝ) (M Kg : ℝ≥0),
    0 ≤ q₀ 0 →
    (∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ a q η ⬝ᵥ η) →
    (∀ q ∈ rrClosedPatch q₀ r, ‖a q‖ ≤ Lam) →
    HolderOnWith Lam.toNNReal β a (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, ‖f q‖ ≤ M) → HolderOnWith M β f (rrClosedPatch q₀ r) →
    ContinuousOn φ (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ φ q ∧ chartDifferential φ q = φg q) →
    (∀ q ∈ rrClosedPatch q₀ r, |φ q| ≤ M ∧ ‖φg q‖ ≤ M) →
    HolderOnWith M β φg (rrClosedPatch q₀ r) →
    ContinuousOn w (rrClosedPatch q₀ r) → (∀ q ∈ rrClosedPatch q₀ r, |w q| ≤ M) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q) →
    HolderOnWith Kg β g (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → w q = φ q) →
    (∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q))) = 0) →
    (∀ q ∈ rrClosedPatch q₀ (r / 2), ‖g q‖ ≤ C * M) ∧
      HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ (r / 2))

/-- **Higher interior and flat-boundary Schauder regularity for nondivergence equations**
(general linear regularity; Gilbarg–Trudinger, Lemma 6.18 and Theorem 6.19, and the
flat-boundary version of the proof of Theorem 6.19 using Lemma 6.18, cf. GT §6.4 and Problem
6.2). Absent from Mathlib and Tau Ceti; the paper tree has only the a-priori boundary Hessian
estimate `exists_holderOnWith_dirichletDrift_hessian_flatHalfBall`.

For `k : ℕ` and `0 < γ < 1`: on `K = closedBall q₀ r ∩ {0 ≤ q 0}`, let the coefficients `aⁱʲ`
and the right side `f` be `C^{k,γ}(K)` with `a(q)` positive on nonzero covectors (only the
symmetric part of `a` enters the equation), let `u` be continuous on `K`, differentiable on `O`
with gradient `v ∈ C^{1,γ}(K)` (so `u ∈ C^{2,γ}`), equal on the flat face to a function `ψ`
smooth on `K`, and let `aⁱʲ ∂ᵢ∂ⱼ u = f` on `O`. Then `v ∈ C^{k+1,γ}` (so `u ∈ C^{k+2,γ}`) on some
smaller patch at `q₀`. -/
def ReconstructionFlatNondivergenceSchauderPremise : Prop :=
  ∀ (k : ℕ) (γ : ℝ≥0), 0 < γ → γ < 1 → ∀ (q₀ : ChartPlane) (r : ℝ), 0 ≤ q₀ 0 → 0 < r →
  ∀ (a : ChartPlane → Mat₂) (f u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector),
    (∀ i j, RBHolderC γ (rrClosedPatch q₀ r) k ℝ (fun q => a q i j)) →
    (∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, η ≠ 0 → 0 < η ⬝ᵥ a q *ᵥ η) →
    RBHolderC γ (rrClosedPatch q₀ r) k ℝ f →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ q ∈ rrPatch q₀ r, ∑ i, ∑ j,
      a q i j * fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ i) j = f q) →
    ∃ r' : ℝ, 0 < r' ∧ RBHolderC γ (rrClosedPatch q₀ r') (k + 1) Covector v

/-- The hypotheses of `ReconstructionQuasilinearChartRegularityPremise`, bundled. -/
structure RBQuasilinearData (P : ChartPlane → Covector → Covector) (U : Set Covector)
    (u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ)
    (β K : ℝ≥0) : Prop where
  hq₀ : 0 ≤ q₀ 0
  hr : 0 < r
  hβ : 0 < β
  hU : IsOpen U
  hP : ContDiffOn ℝ ∞ (fun z : ChartPlane × Covector => P z.1 z.2) (rrClosedPatch q₀ r ×ˢ U)
  hPpos : ∀ q ∈ rrClosedPatch q₀ r, ∀ ξ ∈ U, ∀ η : Covector, η ≠ 0 →
    0 < fderiv ℝ (P q) ξ η ⬝ᵥ η
  hu : ContinuousOn u (rrClosedPatch q₀ r)
  hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q
  hhol : HolderOnWith K β v (rrClosedPatch q₀ r)
  hvU : ∀ q ∈ rrClosedPatch q₀ r, v q ∈ U
  hψ : ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r)
  hface : ∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q
  hweak : ∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
    (∫ q in rrPatch q₀ r, fderiv ℝ φ q (WithLp.toLp 2 (P q (v q)))) = 0

theorem rrClosedPatch_mono (q₀ : ChartPlane) {r r' : ℝ} (h : r' ≤ r) :
    rrClosedPatch q₀ r' ⊆ rrClosedPatch q₀ r :=
  fun _ hq => ⟨closedBall_subset_closedBall h hq.1, hq.2⟩

theorem rrPatch_mono (q₀ : ChartPlane) {r r' : ℝ} (h : r' ≤ r) :
    rrPatch q₀ r' ⊆ rrPatch q₀ r :=
  fun _ hq => ⟨ball_subset_ball h hq.1, hq.2⟩

/-- The data restrict to every smaller patch. -/
theorem RBQuasilinearData.mono {P : ChartPlane → Covector → Covector} {U : Set Covector}
    {u ψ : ChartPlane → ℝ} {v : ChartPlane → Covector} {q₀ : ChartPlane} {r : ℝ} {β K : ℝ≥0}
    (d : RBQuasilinearData P U u ψ v q₀ r β K) {r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) :
    RBQuasilinearData P U u ψ v q₀ r' β K where
  hq₀ := d.hq₀
  hr := hr'
  hβ := d.hβ
  hU := d.hU
  hP := d.hP.mono (prod_mono (rrClosedPatch_mono q₀ h) subset_rfl)
  hPpos q hq := d.hPpos q (rrClosedPatch_mono q₀ h hq)
  hu := d.hu.mono (rrClosedPatch_mono q₀ h)
  hdu q hq := d.hdu q (rrPatch_mono q₀ h hq)
  hhol := d.hhol.mono (rrClosedPatch_mono q₀ h)
  hvU q hq := d.hvU q (rrClosedPatch_mono q₀ h hq)
  hψ := d.hψ.mono (rrClosedPatch_mono q₀ h)
  hface q hq := d.hface q (rrClosedPatch_mono q₀ h hq)
  hweak φ hφ hφs := by
    have hzero : ∀ q, q ∉ rrPatch q₀ r' → fderiv ℝ φ q (WithLp.toLp 2 (P q (v q))) = 0 :=
      fun q hq => by simp [fderiv_of_notMem_tsupport ℝ fun h' => hq (hφs h')]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := rrPatch q₀ r) fun q hq =>
        hzero q fun h' => hq (rrPatch_mono q₀ h h')]
    exact d.hweak φ hφ (hφs.trans (rrPatch_mono q₀ h))

/-- **Tangential step** (ours). The tangential derivative `∂₁u = v · 1` is `C^{1,γ}` up to the
face on some patch at `q₀`: the manuscript's difference quotients `v_h` in the tangential
direction, the uniform `C^{0,β}` bounds on `B_h` and `F_h`, the Schauder estimate and the limit
`h → 0` ("Passing to the limit gives the second derivatives involving the direction `e`"). -/
def ReconstructionTangentialStep : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) (β K : ℝ≥0),
    RBQuasilinearData P U u ψ v q₀ r β K →
    ∃ (γ : ℝ≥0) (r' : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < r' ∧ r' ≤ r ∧
      RBHolderC γ (rrClosedPatch q₀ r') 1 ℝ (fun q => v q 1)

/-- **Normal step** (ours). If moreover `∂₁u` is `C^{1,γ}`, then the whole gradient is
`C^{1,γ'}` on some patch at `q₀`: the manuscript's "the equation now gives
`∂₂P₂(q, ∂u) = -∂₁P₁(q, ∂u)` … the implicit function theorem expresses `∂₂u` smoothly in terms of
`q`, `∂₁u` and `P₂(q, ∂u)`" (with the normal coordinate here numbered `0`). -/
def ReconstructionNormalStep : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) (β K γ : ℝ≥0),
    RBQuasilinearData P U u ψ v q₀ r β K → 0 < γ → γ < 1 →
    RBHolderC γ (rrClosedPatch q₀ r) 1 ℝ (fun q => v q 1) →
    ∃ (γ' : ℝ≥0) (r' : ℝ), 0 < γ' ∧ γ' < 1 ∧ 0 < r' ∧ r' ≤ r ∧
      RBHolderC γ' (rrClosedPatch q₀ r') 1 Covector v

/-- **Hölder bootstrap step** (ours). If the gradient is `C^{1,γ}`, then `u` is `C^∞` within the
closed half plane at `q₀`: the manuscript's "We may now use the classical equation … and
bootstrap by the interior and boundary Schauder estimates". -/
def ReconstructionHolderBootstrapStep : Prop :=
  ∀ (P : ChartPlane → Covector → Covector) (U : Set Covector) (u ψ : ChartPlane → ℝ)
    (v : ChartPlane → Covector) (q₀ : ChartPlane) (r : ℝ) (β K γ : ℝ≥0),
    RBQuasilinearData P U u ψ v q₀ r β K → 0 < γ → γ < 1 →
    RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v →
    ContDiffWithinAt ℝ ∞ u {q | 0 ≤ q 0} q₀

/-- **Assembly**: the three steps give the quasilinear chart regularity premise. -/
theorem reconstructionQuasilinearChartRegularityPremise_of_steps
    (htan : ReconstructionTangentialStep) (hnor : ReconstructionNormalStep)
    (hboot : ReconstructionHolderBootstrapStep) :
    ReconstructionQuasilinearChartRegularityPremise := by
  intro P U u ψ v q₀ r β K hq₀ hr hβ hU hP hPpos hu hdu hhol hvU hψ hface hweak
  have d : RBQuasilinearData P U u ψ v q₀ r β K :=
    ⟨hq₀, hr, hβ, hU, hP, hPpos, hu, hdu, hhol, hvU, hψ, hface, hweak⟩
  obtain ⟨γ, r₁, hγ, hγ1, hr₁, hr₁r, h₁⟩ := htan P U u ψ v q₀ r β K d
  have d₁ := d.mono hr₁ hr₁r
  obtain ⟨γ', r₂, hγ', hγ'1, hr₂, hr₂r, h₂⟩ := hnor P U u ψ v q₀ r₁ β K γ d₁ hγ hγ1 h₁
  exact hboot P U u ψ v q₀ r₂ β K γ' (d₁.mono hr₂ hr₂r) hγ' hγ'1 h₂

end PLaplaceGenus

#print axioms PLaplaceGenus.RBQuasilinearData.mono
#print axioms PLaplaceGenus.reconstructionQuasilinearChartRegularityPremise_of_steps
