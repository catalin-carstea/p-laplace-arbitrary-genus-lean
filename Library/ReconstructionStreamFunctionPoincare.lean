import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The Poincaré lemma for weakly divergence-free continuous planar fluxes

Let `U` be an open convex subset of the plane and `g : ℝ² → ℝ²` continuous, uniformly continuous
on `U`, and weakly divergence free on `U`: `∫_U ∇φ · g = 0` for every smooth `φ` with
`tsupport φ ⊆ U`. Then the rotated `1`-form `sfForm (g x) = g₀ dx₁ - g₁ dx₀` is exact on `U`:
`S b = ∫ᶜ x in [c, b], sfForm (g x)` (any `c ∈ U`) is continuous on the whole plane and has
derivative `sfForm (g b)` at every `b ∈ U` (`exists_stream_of_weak_divergence_free`).

Proof. Mollify `g` with a normed bump `ρ` of small radius: the components `ρ ⋆ gᵢ` are smooth,
and their divergence at `x` is `∫ ∇ρ(x - y) · g(y) dy = -∫ ∇φ · g` for the test function
`φ = ρ(x - ·)`, hence zero whenever `closedBall x ρ.rOut ⊆ U` (`sfMoll_div`). So the mollified
rotated form is closed near any triangle in `U`, and Mathlib's Poincaré lemma for closed forms on
convex sets (`Convex.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric`) gives the
triangle identity for it. Letting the radius tend to zero (uniform continuity of `g`) gives the
triangle identity for `sfForm ∘ g` itself (`sf_triangle`), and then the derivative of `S` follows
from `HasFDerivAt.curveIntegral_segment_source`.
-/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped ContDiff Topology Convolution

namespace PLaplaceGenus
namespace StreamFunction

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The rotated `1`-form of a flux `h`: `w ↦ h 0 * w 1 - h 1 * w 0`. Its components in the
standard basis are `(-h 1, h 0)`. -/
def sfForm (h : Fin 2 → ℝ) : E2 →L[ℝ] ℝ :=
  h 0 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) - h 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)

theorem sfForm_apply (h : Fin 2 → ℝ) (w : E2) : sfForm h w = h 0 * w 1 - h 1 * w 0 := by
  simp [sfForm]

theorem continuous_sfForm : Continuous sfForm := by
  unfold sfForm
  fun_prop

theorem clm_apply_eq (L : E2 →L[ℝ] ℝ) (w : E2) : L w = w 0 * L (e 0) + w 1 * L (e 1) := by
  have hw : w = w 0 • e 0 + w 1 • e 1 := by
    ext i; fin_cases i <;> simp
  calc L w = L (w 0 • e 0 + w 1 • e 1) := by rw [← hw]
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem norm_sfForm_sub_le (h h' : Fin 2 → ℝ) : ‖sfForm h - sfForm h'‖ ≤ 2 * ‖h - h'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [show (sfForm h - sfForm h') w = sfForm h w - sfForm h' w from rfl, sfForm_apply,
    sfForm_apply, Real.norm_eq_abs]
  have h0 : |h 0 - h' 0| ≤ ‖h - h'‖ := by simpa using norm_le_pi_norm (h - h') 0
  have h1 : |h 1 - h' 1| ≤ ‖h - h'‖ := by simpa using norm_le_pi_norm (h - h') 1
  have w0 : |w 0| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w 0
  have w1 : |w 1| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w 1
  calc |h 0 * w 1 - h 1 * w 0 - (h' 0 * w 1 - h' 1 * w 0)|
      = |(h 0 - h' 0) * w 1 - (h 1 - h' 1) * w 0| := by congr 1; ring
    _ ≤ |(h 0 - h' 0) * w 1| + |(h 1 - h' 1) * w 0| := abs_sub _ _
    _ = |h 0 - h' 0| * |w 1| + |h 1 - h' 1| * |w 0| := by rw [abs_mul, abs_mul]
    _ ≤ ‖h - h'‖ * ‖w‖ + ‖h - h'‖ * ‖w‖ := by gcongr
    _ = 2 * ‖h - h'‖ * ‖w‖ := by ring

/-- The bilinear map `(u, v) ↦ D₀ u * v 1 - D₁ u * v 0` (the derivative of the rotated form of a
`C¹` flux with differential components `D₀, D₁`) is symmetric when the divergence vanishes. -/
theorem sf_symm (D0 D1 : E2 →L[ℝ] ℝ) (hdiv : D0 (e 0) + D1 (e 1) = 0) (u v : E2) :
    D0 u * v 1 - D1 u * v 0 = D0 v * u 1 - D1 v * u 0 := by
  rw [clm_apply_eq D0 u, clm_apply_eq D1 u, clm_apply_eq D0 v, clm_apply_eq D1 v]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hdiv

/-- The mollified components of a flux. -/
def sfMoll (ρ : ContDiffBump (0 : E2)) (g : E2 → Fin 2 → ℝ) (i : Fin 2) : E2 → ℝ :=
  ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => g z i

theorem contDiff_sfMoll (ρ : ContDiffBump (0 : E2)) {g : E2 → Fin 2 → ℝ} (hg : Continuous g)
    (i : Fin 2) : ContDiff ℝ 1 (sfMoll ρ g i) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
    ((continuous_apply i).comp hg).locallyIntegrable

theorem fderiv_sfMoll_apply (ρ : ContDiffBump (0 : E2)) {g : E2 → Fin 2 → ℝ}
    (hg : Continuous g) (i : Fin 2) (x w : E2) :
    Integrable (fun t => fderiv ℝ (ρ.normed volume) t w * g (x - t) i) ∧
      fderiv ℝ (sfMoll ρ g i) x w = ∫ t, fderiv ℝ (ρ.normed volume) t w * g (x - t) i := by
  have hgi : Continuous fun z => g z i := (continuous_apply i).comp hg
  have hρs : HasCompactSupport (ρ.normed (volume : Measure E2)) := ρ.hasCompactSupport_normed
  have hρd : ContDiff ℝ 1 (ρ.normed (volume : Measure E2)) := ρ.contDiff_normed
  have hD := hρs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hρd
    (hgi.locallyIntegrable (μ := volume)) x
  have hint := (hρs.fderiv (𝕜 := ℝ)).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL E2) (hρd.continuous_fderiv one_ne_zero)
    (hgi.locallyIntegrable (μ := volume)) x
  refine ⟨by simpa using hint.apply_continuousLinearMap w, ?_⟩
  rw [sfMoll, hD.fderiv, convolution_def, ContinuousLinearMap.integral_apply hint]
  simp

/-- **Divergence of the mollified flux.** If `closedBall x ρ.rOut ⊆ U` and `g` is weakly
divergence free on `U`, then the mollified flux is divergence free at `x`. -/
theorem sfMoll_div (ρ : ContDiffBump (0 : E2)) {U : Set E2} {g : E2 → Fin 2 → ℝ}
    (hg : Continuous g) (x : E2) (hx : closedBall x ρ.rOut ⊆ U)
    (hweak : ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      (∫ q in U, fderiv ℝ φ q (WithLp.toLp 2 (g q))) = 0) :
    fderiv ℝ (sfMoll ρ g 0) x (e 0) + fderiv ℝ (sfMoll ρ g 1) x (e 1) = 0 := by
  set ρn := ρ.normed (volume : Measure E2) with hρn
  set F : E2 → ℝ := fun y =>
    fderiv ℝ ρn (x - y) (e 0) * g y 0 + fderiv ℝ ρn (x - y) (e 1) * g y 1 with hF
  set φ : E2 → ℝ := fun y => ρn (x - y) with hφdef
  have hρsm : ContDiff ℝ ∞ ρn := ρ.contDiff_normed
  have hφ : ContDiff ℝ ∞ φ := hρsm.comp (contDiff_const.sub contDiff_id)
  have hφd : ∀ y w, fderiv ℝ φ y w = -(fderiv ℝ ρn (x - y) w) := by
    intro y w
    have h1 : HasFDerivAt ρn (fderiv ℝ ρn (x - y)) (x - y) :=
      ((hρsm.differentiable (by simp)) (x - y)).hasFDerivAt
    have h2 := h1.comp y ((hasFDerivAt_id y).const_sub x)
    rw [show φ = ρn ∘ HSub.hSub x from rfl, h2.fderiv]
    simp
  have hφs : tsupport φ ⊆ U := by
    refine (closure_minimal ?_ isClosed_closedBall).trans hx
    intro y hy
    have hy' : x - y ∈ Function.support ρn := hy
    rw [ρ.support_normed_eq, mem_ball, dist_zero_right] at hy'
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hy'.le
  have h1 := hweak φ hφ hφs
  have hpt : ∀ y, fderiv ℝ φ y (WithLp.toLp 2 (g y)) = -F y := by
    intro y
    rw [hφd, clm_apply_eq (fderiv ℝ ρn (x - y))]
    simp [hF]
    ring
  simp_rw [hpt, integral_neg, neg_eq_zero] at h1
  have hFU : ∀ y, y ∉ U → F y = 0 := by
    intro y hy
    have : x - y ∉ tsupport ρn := by
      rw [ρ.tsupport_normed_eq, mem_closedBall, dist_zero_right]
      intro h
      exact hy (hx (by rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h))
    simp [hF, fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
  have hint : ∫ y, F y = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFU]
    exact h1
  obtain ⟨i0, h0⟩ := fderiv_sfMoll_apply ρ hg 0 x (e 0)
  obtain ⟨i1, h1'⟩ := fderiv_sfMoll_apply ρ hg 1 x (e 1)
  rw [h0, h1', ← integral_add i0 i1]
  have : (fun t => fderiv ℝ (ρ.normed volume) t (e 0) * g (x - t) 0 +
      fderiv ℝ (ρ.normed volume) t (e 1) * g (x - t) 1) = fun t => F (x - t) := by
    funext t
    simp [hF, hρn]
  rw [this, integral_sub_left_eq_self F volume x]
  exact hint

/-- The mollified components converge uniformly where `g` is uniformly close on the bump's
support. -/
theorem norm_sfMoll_sub_le (ρ : ContDiffBump (0 : E2)) {g : E2 → Fin 2 → ℝ}
    (hg : Continuous g) {z : E2} {η : ℝ} (hη : 0 ≤ η)
    (hz : ∀ y ∈ ball z ρ.rOut, dist (g y) (g z) ≤ η) :
    ‖(fun i => sfMoll ρ g i z) - g z‖ ≤ η := by
  refine (pi_norm_le_iff_of_nonneg hη).2 fun i => ?_
  have := ρ.dist_normed_convolution_le (μ := volume) (x₀ := z)
    (((continuous_apply i).comp hg).aestronglyMeasurable)
    (fun y hy => (dist_le_pi_dist (g y) (g z) i).trans (hz y hy))
  simpa [sfMoll, dist_eq_norm, Function.comp_def] using this

/-- **Triangle identity.** For a continuous flux, uniformly continuous and weakly divergence free
on an open convex set `U`, the integrals of the rotated form along the sides of any triangle with
vertices in `U` add up. -/
theorem sf_triangle {U : Set E2} (hU : IsOpen U) (hUc : Convex ℝ U) {g : E2 → Fin 2 → ℝ}
    (hg : Continuous g) (hgu : UniformContinuousOn g U)
    (hweak : ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      (∫ q in U, fderiv ℝ φ q (WithLp.toLp 2 (g q))) = 0)
    {a b c : E2} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) :
    (∫ᶜ x in .segment a b, sfForm (g x)) + (∫ᶜ x in .segment b c, sfForm (g x)) =
      ∫ᶜ x in .segment a c, sfForm (g x) := by
  set T : Set E2 := convexHull ℝ {a, b, c} with hT
  have hfin : ({a, b, c} : Set E2).Finite := Set.toFinite _
  have hTc : IsCompact T := hfin.isCompact_convexHull ℝ
  have hTconv : Convex ℝ T := convex_convexHull ℝ _
  have hTU : T ⊆ U := convexHull_min (by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc) hUc
  have haT : a ∈ T := subset_convexHull ℝ _ (by simp)
  have hbT : b ∈ T := subset_convexHull ℝ _ (by simp)
  have hcT : c ∈ T := subset_convexHull ℝ _ (by simp)
  obtain ⟨δ, hδ, hδU⟩ := hTc.exists_cthickening_subset_open hU hTU
  set om : E2 → E2 →L[ℝ] ℝ := fun x => sfForm (g x) with hom
  have homc : Continuous om := continuous_sfForm.comp hg
  set Dft : ℝ := (∫ᶜ x in .segment a b, om x) + (∫ᶜ x in .segment b c, om x) -
    ∫ᶜ x in .segment a c, om x with hDft
  suffices hsmall : ∀ η > 0, ‖Dft‖ ≤ η by
    have : Dft = 0 := by
      by_contra hne
      have hpos : 0 < ‖Dft‖ := norm_pos_iff.2 hne
      have := hsmall (‖Dft‖ / 2) (by positivity)
      linarith
    exact sub_eq_zero.1 this
  intro η hη
  set L : ℝ := ‖b - a‖ + ‖c - b‖ + ‖c - a‖ with hL
  have hL0 : 0 ≤ L := by positivity
  set ε' : ℝ := η / (2 * (L + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨δ', hδ', hgδ'⟩ := Metric.uniformContinuousOn_iff.1 hgu ε' hε'0
  set R : ℝ := min δ δ' / 2 with hR
  have hR0 : 0 < R := by positivity
  have hRδ : R ≤ δ := by
    have := min_le_left δ δ'
    linarith
  have hRδ' : R < δ' := by
    have := min_le_right δ δ'
    linarith
  let ρ : ContDiffBump (0 : E2) := ⟨R / 2, R, by positivity, by linarith⟩
  have hρR : ρ.rOut = R := rfl
  have hball : ∀ x ∈ T, closedBall x ρ.rOut ⊆ U := fun x hx =>
    ((closedBall_subset_closedBall hRδ).trans (closedBall_subset_cthickening hx δ)).trans hδU
  -- the mollified form
  set m : Fin 2 → E2 → ℝ := fun i => sfMoll ρ g i with hm
  set omε : E2 → E2 →L[ℝ] ℝ := fun x =>
    m 0 x • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) -
      m 1 x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) with homε
  have homε_eq : ∀ x, omε x = sfForm (fun i => m i x) := fun x => rfl
  have hmd : ∀ i, Differentiable ℝ (m i) := fun i =>
    (contDiff_sfMoll ρ hg i).differentiable one_ne_zero
  set D : E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ := fun x =>
    (fderiv ℝ (m 0) x).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) -
      (fderiv ℝ (m 1) x).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) with hD
  have homεD : ∀ x, HasFDerivAt omε (D x) x := fun x =>
    ((hmd 0 x).hasFDerivAt.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).sub
      ((hmd 1 x).hasFDerivAt.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
  have hDsymm : ∀ x ∈ T, ∀ u v, D x u v = D x v u := by
    intro x hx u v
    have hdiv := sfMoll_div ρ hg x (hball x hx) hweak
    have := sf_symm (fderiv ℝ (m 0) x) (fderiv ℝ (m 1) x) hdiv u v
    simpa [hD] using this
  have hTε := hTconv.curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
    (fun x _ => (homεD x).hasFDerivWithinAt)
    (fun x hx u _ v _ => hDsymm x hx u v) haT hbT hcT
  -- uniform closeness of the forms on `T`
  have homεc : Continuous omε := by
    have h0 : Continuous (m 0) := (hmd 0).continuous
    have h1 : Continuous (m 1) := (hmd 1).continuous
    rw [homε]
    fun_prop
  have hclose : ∀ z ∈ T, ‖om z - omε z‖ ≤ 2 * ε' := by
    intro z hz
    have hzU : z ∈ U := hTU hz
    have hmz : ‖(fun i => m i z) - g z‖ ≤ ε' := by
      refine norm_sfMoll_sub_le ρ hg hε'0.le fun y hy => ?_
      have hyU : y ∈ U := hball z hz (ball_subset_closedBall hy)
      have hyz : dist y z < δ' := lt_of_lt_of_le (mem_ball.1 hy) (by rw [hρR]; exact hRδ'.le)
      exact (hgδ' y hyU z hzU hyz).le
    rw [homε_eq, hom]
    calc ‖sfForm (g z) - sfForm (fun i => m i z)‖ ≤ 2 * ‖g z - fun i => m i z‖ :=
          norm_sfForm_sub_le _ _
      _ ≤ 2 * ε' := by rw [norm_sub_rev]; gcongr
  have hseg : ∀ p ∈ T, ∀ q ∈ T,
      ‖(∫ᶜ x in .segment p q, om x) - ∫ᶜ x in .segment p q, omε x‖ ≤ 2 * ε' * ‖q - p‖ := by
    intro p hp q hq
    have hint : ∀ ν : E2 → E2 →L[ℝ] ℝ, Continuous ν → CurveIntegrable ν (.segment p q) := by
      intro ν hν
      rw [curveIntegrable_segment]
      exact (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [← curveIntegral_fun_sub (hint om homc) (hint omε homεc)]
    refine norm_curveIntegral_segment_le fun z hz => hclose z ?_
    exact hTconv.segment_subset hp hq hz
  have h1 := hseg a haT b hbT
  have h2 := hseg b hbT c hcT
  have h3 := hseg a haT c hcT
  have hDft : Dft = ((∫ᶜ x in .segment a b, om x) - ∫ᶜ x in .segment a b, omε x) +
      ((∫ᶜ x in .segment b c, om x) - ∫ᶜ x in .segment b c, omε x) -
      ((∫ᶜ x in .segment a c, om x) - ∫ᶜ x in .segment a c, omε x) := by
    rw [hDft, ← hTε]; ring
  rw [hDft]
  calc _ ≤ ‖((∫ᶜ x in .segment a b, om x) - ∫ᶜ x in .segment a b, omε x) +
        ((∫ᶜ x in .segment b c, om x) - ∫ᶜ x in .segment b c, omε x)‖ +
        ‖(∫ᶜ x in .segment a c, om x) - ∫ᶜ x in .segment a c, omε x‖ := norm_sub_le _ _
    _ ≤ (2 * ε' * ‖b - a‖ + 2 * ε' * ‖c - b‖) + 2 * ε' * ‖c - a‖ := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = 2 * ε' * L := by rw [hL]; ring
    _ ≤ η := by
        rw [hε']
        rw [show 2 * (η / (2 * (L + 1))) * L = η * (L / (L + 1)) by field_simp]
        have : L / (L + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        nlinarith

/-- **Poincaré lemma for weakly divergence-free continuous fluxes on convex open sets.** -/
theorem exists_stream_of_weak_divergence_free {U : Set E2} (hU : IsOpen U) (hUc : Convex ℝ U)
    (hne : U.Nonempty) {g : E2 → Fin 2 → ℝ} (hg : Continuous g)
    (hgu : UniformContinuousOn g U)
    (hweak : ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ U →
      (∫ q in U, fderiv ℝ φ q (WithLp.toLp 2 (g q))) = 0) :
    ∃ S : E2 → ℝ, Continuous S ∧ ∀ b ∈ U, HasFDerivAt S (sfForm (g b)) b := by
  obtain ⟨c, hc⟩ := hne
  have hωc : Continuous fun x => sfForm (g x) := continuous_sfForm.comp hg
  refine ⟨fun b => ∫ᶜ x in .segment c b, sfForm (g x), ?_, ?_⟩
  · simp_rw [curveIntegral_segment, AffineMap.lineMap_apply_module]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    change Continuous fun p : E2 × ℝ => sfForm (g ((1 - p.2) • c + p.2 • p.1)) (p.1 - c)
    exact (continuous_sfForm.comp (hg.comp (by fun_prop))).clm_apply (by fun_prop)
  · intro b hb
    have hd := (HasFDerivAt.curveIntegral_segment_source (a := b) hωc).const_add
      (∫ᶜ x in .segment c b, sfForm (g x))
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hb] with y hy
    exact (sf_triangle hU hUc hg hgu hweak hc hb hy).symm

end StreamFunction
end PLaplaceGenus

#print axioms PLaplaceGenus.StreamFunction.sfMoll_div
#print axioms PLaplaceGenus.StreamFunction.sf_triangle
#print axioms PLaplaceGenus.StreamFunction.exists_stream_of_weak_divergence_free
