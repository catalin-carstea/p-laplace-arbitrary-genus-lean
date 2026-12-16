import WeakClusterFilter
import IntegratedBregmanCoercivity
import L2CutoffDensity
import Mathlib.Tactic.Linarith

open Filter Matrix MeasureTheory NormedSpace Set
open scoped ENNReal Topology InnerProductSpace

namespace PLaplaceGenus

/-- Vanishing masked mass forces the same mask of the weak limit to vanish. -/
theorem ae_zero_on_of_weak_tendsto_of_mask_integral_tendsto_zero
    {X I E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {l : Filter I} [NeBot l]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤)
    {s : Set X} (hs : MeasurableSet s) {b : I → Lp E p μ} {b₀ : Lp E p μ}
    (hb : Tendsto (toWeakSpace ℝ (Lp E p μ) ∘ b) l (𝓝 (toWeakSpace ℝ (Lp E p μ) b₀)))
    (hzero : Tendsto (fun t => ∫ x in s, ‖b t x‖ ^ p.toReal ∂μ) l (𝓝 0)) :
    ∀ᵐ x ∂μ, x ∈ s → b₀ x = 0 := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ hpTop
  have hstrong : Tendsto (fun t => lpMaskL hs (b t)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hpow := ((Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).tendsto 0).comp hzero
    simp only [Real.zero_rpow (inv_ne_zero hp.ne')] at hpow
    apply hpow.congr
    intro t
    rw [Function.comp_apply, ← norm_lpMaskL_rpow hs hp₀ hpTop,
      ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  have hweak := weak_tendsto_clm_comp hb (lpMaskL hs)
  have hweakZero := ((toWeakSpaceCLM ℝ (Lp E p μ)).continuous.tendsto 0).comp hstrong
  have heq : toWeakSpace ℝ (Lp E p μ) (lpMaskL hs b₀) =
      toWeakSpace ℝ (Lp E p μ) 0 := tendsto_nhds_unique hweak hweakZero
  exact (lpMaskL_eq_zero_iff hs b₀).mp ((toWeakSpace ℝ (Lp E p μ)).injective heq)

/-- A strongly convergent family of continuous linear tests can be paired
with a bounded weakly convergent family. -/
theorem tendsto_dual_apply_of_strong_weak
    {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter I} {v : I → V} {v₀ : V} {J : I → StrongDual ℝ V} {J₀ : StrongDual ℝ V}
    (hv : Tendsto (toWeakSpace ℝ V ∘ v) l (𝓝 (toWeakSpace ℝ V v₀)))
    {C : ℝ} (hC : ∀ᶠ i in l, ‖v i‖ ≤ C) (hJ : Tendsto J l (𝓝 J₀)) :
    Tendsto (fun t => J t (v t)) l (𝓝 (J₀ v₀)) := by
  have hC' : ∀ᶠ i in l, ‖v i‖ ≤ max C 0 := hC.mono fun i hi => hi.trans (le_max_left _ _)
  have hdiff : Tendsto (fun t => (J t - J₀) (v t)) l (𝓝 0) := by
    have hh : Tendsto (fun t => ‖J t - J₀‖ * max C 0) l (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hJ).mul_const (max C 0))
    apply squeeze_zero_norm' _ hh
    filter_upwards [hC'] with t ht
    exact ((J t - J₀).le_opNorm (v t)).trans
      (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
  have hvalue := tendsto_strongDual_apply_of_weak_tendsto hv J₀
  have hsum := hdiff.add hvalue
  simpa only [_root_.sub_apply, sub_add_cancel, zero_add] using hsum

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An integrated affine support yields a lower bound along a bounded weakly
convergent family when the test functional converges in operator norm. -/
theorem eventually_lt_of_weak_scaledBregman_support
    {X I : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter I}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (a c : Lp Plane p μ) (b : I → Lp Plane p μ) (b₀ : Lp Plane p μ)
    (t : I → ℝ) (ht : ∀ᶠ i in l, t i ≠ 0)
    (hb : Tendsto (toWeakSpace ℝ (Lp Plane p μ) ∘ b) l (𝓝 (toWeakSpace ℝ (Lp Plane p μ) b₀)))
    {C : ℝ} (hbound : ∀ᶠ i in l, ‖b i‖ ≤ C)
    (J : I → StrongDual ℝ (Lp Plane p μ)) (J₀ : StrongDual ℝ (Lp Plane p μ))
    (hJ : Tendsto J l (𝓝 J₀))
    (hpair : ∀ᶠ i in l, ∃ F : X → ℝ, Integrable F μ ∧ J i (b i - c) = ∫ x, F x ∂μ ∧
      ∀ᵐ x ∂μ, ((WithLp.ofLp (b i x)) - WithLp.ofLp (c x)) ⬝ᵥ
        ((t i)⁻¹ • (fluxVector p.toReal 1 (WithLp.ofLp (a x) + t i • WithLp.ofLp (c x)) -
          fluxVector p.toReal 1 (WithLp.ofLp (a x)))) = F x)
    (q : ℝ) (hq : Tendsto (fun i => ∫ x, scaledBregman p.toReal 1
      (WithLp.ofLp (a x)) (WithLp.ofLp (c x)) (t i) ∂μ) l (𝓝 q)) :
    ∀ d < q + 2 * J₀ (b₀ - c), ∀ᶠ i in l,
      d < ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b i x)) (t i) ∂μ := by
  intro d hd
  have hpairLimit : Tendsto (fun i => J i (b i - c)) l (𝓝 (J₀ (b₀ - c))) := by
    have hb' : Tendsto (toWeakSpace ℝ (Lp Plane p μ) ∘ fun i => b i - c)
        l (𝓝 (toWeakSpace ℝ (Lp Plane p μ) (b₀ - c))) := by
      have hc : Tendsto (fun _ : I => toWeakSpace ℝ (Lp Plane p μ) c) l
          (𝓝 (toWeakSpace ℝ (Lp Plane p μ) c)) := tendsto_const_nhds
      simpa only [Function.comp_def, map_sub] using hb.sub hc
    have hbC : ∀ᶠ i in l, ‖b i - c‖ ≤ C + ‖c‖ := hbound.mono fun i hi =>
      (norm_sub_le _ _).trans (add_le_add hi le_rfl)
    exact tendsto_dual_apply_of_strong_weak hb' hbC hJ
  have hlt := (hq.add (hpairLimit.const_mul 2)).eventually (Ioi_mem_nhds hd)
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  filter_upwards [ht, hpair, hlt] with i hti hFi hi
  obtain ⟨F, hF, hJF, hFx⟩ := hFi
  have h1 := integrable_scaledBregman_flat hp hpTop a c (t i)
  have h2 := integrable_scaledBregman_flat hp hpTop a (b i) (t i)
  have hle : ∀ᵐ x ∂μ, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (c x)) (t i) +
      2 * F x ≤ scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b i x)) (t i) := by
    filter_upwards [hFx] with x hx
    rw [← hx]
    exact scaledBregman_support hpR hti Matrix.PosDef.one _ _ _
  have hI := integral_mono_ae (h1.add (hF.const_mul 2)) h2 hle
  simp only [Pi.add_apply] at hI
  rw [integral_add h1 (hF.const_mul 2), integral_const_mul, ← hJF] at hI
  exact hi.trans_le hI

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_dual_apply_of_strong_weak
#print axioms PLaplaceGenus.ae_zero_on_of_weak_tendsto_of_mask_integral_tendsto_zero
#print axioms PLaplaceGenus.eventually_lt_of_weak_scaledBregman_support
