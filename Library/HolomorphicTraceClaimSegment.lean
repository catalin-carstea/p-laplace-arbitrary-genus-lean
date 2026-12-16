import HolomorphicTraceBridgeMeasured
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Claim (C) of Lemma 9: segments, extensions and the strip window

Elementary steps between the segment form of the chart claim
`holomorphicTrace_boundary_claim_chart_of_cgo` (a conclusion on `Icc a b` for a function
`w` that is `C²` on all of `ℝ`) and the pointwise strip form used by
`HolomorphicTraceClaimPremise` (a conclusion at every strip parameter `x` whose face point
`stripToFace (x, 0)` lies in the chart ball).

* `stripWindow d` : the open set of strip parameters whose face point lies in the chart ball.
* `exists_Icc_subset_of_mem_nhds` : every neighbourhood of `x` contains a nondegenerate
  segment with `x` in its interior (the covering step).
* `exists_contDiff_eventuallyEq_of_contDiffOn` : a function `C^n` on an open set agrees
  near a compact segment inside it with a globally `C^n` function (cutoff by a bump).
* `contDiffOn_stripTrace` : the strip trace `x ↦ f(S(x,0))` of a smooth `f` is smooth on
  the strip window.
* `eventually_atTop_of_cobounded` : `∀ᶠ k in cobounded ℂ` statements (the form of the
  exponential-solution asymptotics `exists_surfaceCGO`) give the `∀ ε = ±1, ∀ᶠ t in atTop`
  statements at `k = εt` used by the chart claim.
-/

open Set Filter Metric Topology Bornology
open scoped Manifold ContDiff

noncomputable section

namespace PLaplaceGenus

/-! ### Segments and global extensions on the line -/

/-- **Covering step.** Every neighbourhood of `x` contains a nondegenerate segment `Icc a b`
with `x ∈ Ioo a b`. -/
theorem exists_Icc_subset_of_mem_nhds {x : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 x) :
    ∃ a b, a < b ∧ x ∈ Ioo a b ∧ Icc a b ⊆ S := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨x - ε / 2, x + ε / 2, by linarith, ⟨by linarith, by linarith⟩, ?_⟩
  rw [← Real.closedBall_eq_Icc]
  exact (closedBall_subset_ball (half_lt_self hε)).trans hball

/-- **Global extension from a segment.** A function `C^n` on an open set `W` containing the
segment `Icc a b` agrees on a neighbourhood of each point of the segment with a function
`C^n` on all of `ℝ`. -/
theorem exists_contDiff_eventuallyEq_of_contDiffOn {n : ℕ∞} {W : Set ℝ} (hW : IsOpen W)
    {L : ℝ → ℝ} (hL : ContDiffOn ℝ n L W) {a b : ℝ} (hsub : Icc a b ⊆ W) :
    ∃ w : ℝ → ℝ, ContDiff ℝ n w ∧ ∀ x ∈ Icc a b, w =ᶠ[𝓝 x] L := by
  rcases lt_or_ge b a with hba | hab
  · exact ⟨fun _ => 0, contDiff_const, fun x hx => absurd (hx.1.trans hx.2) (not_le.2 hba)⟩
  set m := (a + b) / 2
  set r := (b - a) / 2 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hK : Icc a b = closedBall m r := Real.Icc_eq_closedBall a b
  obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc (a := a) (b := b)).exists_thickening_subset_open hW hsub
  rw [hK, thickening_closedBall hδ hr0] at hth
  let φ : ContDiffBump m := ⟨r + δ / 3, r + 2 * δ / 3, by positivity, by linarith⟩
  refine ⟨fun x => φ x * L x, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ ball m (δ + r)
    · have hLp : ContDiffAt ℝ n L p := hL.contDiffAt (hW.mem_nhds (hth hp))
      exact (φ.contDiff.contDiffAt).mul hLp
    · have hnot : p ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro hq
        apply hp
        rw [mem_ball]
        have : dist p m ≤ r + 2 * δ / 3 := hq
        linarith
      have h0 : (fun x => φ x * L x) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with x hx
        simp [hx]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · intro x hx
    rw [hK] at hx
    have hmem : ball m (r + δ / 3) ∈ 𝓝 x := isOpen_ball.mem_nhds (by
      rw [mem_ball]
      have : dist x m ≤ r := hx
      linarith)
    filter_upwards [hmem] with y hy
    rw [φ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]

/-! ### The strip window of a chart -/

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The strip parameters `x` whose face point `stripToFace (x, 0)` lies in the chart ball. -/
def stripWindow (d : RelativelyCompactSurfaceChart M) : Set ℝ :=
  {x | stripToFace (x, 0) ∈ ball d.center.val d.radius}

theorem contDiff_stripToFace_face : ContDiff ℝ ∞ fun x : ℝ => stripToFace (x, 0) :=
  chartProductCoordinates.symm.contDiff.comp (contDiff_const.prodMk contDiff_neg)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem isOpen_stripWindow (d : RelativelyCompactSurfaceChart M) : IsOpen (stripWindow d) :=
  isOpen_ball.preimage contDiff_stripToFace_face.continuous

omit [T2Space M] in
/-- The strip trace of a smooth function is smooth on the strip window. -/
theorem contDiffOn_stripTrace (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (fun x => f (d.coordinates.symm (stripToFace (x, 0)))) (stripWindow d) := by
  have h := contDiffOn_coordinateReading_target d hd hf
  refine h.comp contDiff_stripToFace_face.contDiffOn ?_
  intro x hx
  exact (faceTrace_mem d (y := -x) hx).1

/-! ### From `cobounded ℂ` to the two real rays -/

/-- A statement eventually true as `k → ∞` in `ℂ` holds at `k = εt` for `ε = ±1` and all
sufficiently large real `t`. -/
theorem eventually_atTop_of_cobounded {P : ℂ → Prop} (h : ∀ᶠ k in cobounded ℂ, P k)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ∀ᶠ t in atTop, P ((ε * t : ℝ) : ℂ) := by
  have hT : Tendsto (fun t : ℝ => ((ε * t : ℝ) : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have heq : (fun t : ℝ => ‖((ε * t : ℝ) : ℂ)‖) =ᶠ[atTop] fun t => t := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rcases hε with rfl | rfl <;> simp [abs_of_nonneg ht]
    exact tendsto_id.congr' heq.symm
  exact hT.eventually h

/-- **Remainder asymptotics in the form of the chart claim.** The exponential-solution
remainders of `exists_surfaceCGO` / `exists_surfaceCGO_of_flowRep` (read in a complex chart,
`ρ k`, with `‖ρ k‖ → 0` and `‖dρ k‖ = o(‖k‖)` uniformly on a compact `K` as `k → ∞` in `ℂ`)
give the hypotheses `hr0`, `hr1` of `holomorphicTrace_boundary_claim_chart_of_cgo` for
`r ε t = ρ (εt)` on an arc `γ` in `K`. -/
theorem cgo_remainder_atTop {ρ : ℂ → ℂ → ℂ} {K : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hγK : ∀ x ∈ Icc a b, γ x ∈ K)
    (h0 : ∀ δ > 0, ∀ᶠ k in cobounded ℂ, ∀ z ∈ K, ‖ρ k z‖ ≤ δ)
    (h1 : ∀ δ > 0, ∀ᶠ k in cobounded ℂ, ∀ z ∈ K, ‖fderiv ℝ (ρ k) z‖ ≤ δ * ‖k‖) :
    (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖ρ ((ε * t : ℝ) : ℂ) (γ x)‖ ≤ δ) ∧
    (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ x ∈ Icc a b,
      ‖fderiv ℝ (ρ ((ε * t : ℝ) : ℂ)) (γ x)‖ ≤ δ * t) := by
  refine ⟨fun ε hε δ hδ => ?_, fun ε hε δ hδ => ?_⟩
  · filter_upwards [eventually_atTop_of_cobounded (h0 δ hδ) ε hε] with t ht x hx
    exact ht _ (hγK x hx)
  · filter_upwards [eventually_atTop_of_cobounded (h1 δ hδ) ε hε, eventually_ge_atTop 0]
      with t ht ht0 x hx
    have hn : ‖((ε * t : ℝ) : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rcases hε with rfl | rfl <;> simp [abs_of_nonneg ht0]
    have := ht _ (hγK x hx)
    rwa [hn] at this

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Icc_subset_of_mem_nhds
#print axioms PLaplaceGenus.exists_contDiff_eventuallyEq_of_contDiffOn
#print axioms PLaplaceGenus.contDiffOn_stripTrace
#print axioms PLaplaceGenus.eventually_atTop_of_cobounded
#print axioms PLaplaceGenus.cgo_remainder_atTop
