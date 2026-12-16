import FiniteBregmanSupport
import FlatCutoffDual
import QuadraticMovingMinima
import QuadraticTraceProjection

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace BigOperators

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : ι → Measure X)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev ChartFields (r : ℝ≥0∞) := ∀ i, Lp Plane r (μ i)
local notation "Fields" => ChartFields μ p
local notation "H" => PiLp 2 (fun i => Lp Plane 2 (μ i))

omit [Fact (1 ≤ p)] in
private theorem separatedBackgroundTest_support {ν : Measure X} [IsFiniteMeasure ν]
    (h₂ : 2 < p) (hpTop : p ≠ ⊤) (a : Lp Plane p ν) (z : Lp Plane 2 ν)
    (hz : IsSeparatedBackgroundTest a z) :
      ∃ (c : Lp Plane p ν) (U : ℝ → Lp Plane 2 ν),
        (∀ᵐ x ∂ν, conductivityFactorCLM p.toReal 1 (WithLp.ofLp (a x)) (c x) = z x) ∧
        Tendsto U (𝓝[≠] 0) (𝓝 z) ∧
        ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ b : Lp Plane p ν, ∀ᵐ x ∂ν,
          ((WithLp.ofLp (b x)) - WithLp.ofLp (c x)) ⬝ᵥ
            (t⁻¹ • (fluxVector p.toReal 1 (WithLp.ofLp (a x) + t • WithLp.ofLp (c x)) -
              fluxVector p.toReal 1 (WithLp.ofLp (a x)))) =
            ⟪U t x, conductivityFactorCLM p.toReal 1 (WithLp.ofLp (a x)) (b x) - z x⟫_ℝ := by
  obtain ⟨δ, hδ, C, hC⟩ := hz
  obtain ⟨c, A, hA, hc, hcz, hlim, hpair⟩ := exists_flatCutoff_dual h₂ hpTop a z hδ hC
  let cLp := hc.toLp c
  let U (t : ℝ) := (hA t).toLp (A t)
  have hcz' : ∀ᵐ x ∂ν, conductivityFactorCLM p.toReal 1 (WithLp.ofLp (a x)) (cLp x) = z x := by
    filter_upwards [hcz, MemLp.coeFn_toLp hc] with x hx hc'
    apply WithLp.ofLp_injective 2
    change conductivityFactor p.toReal 1 (WithLp.ofLp (a x)) *ᵥ WithLp.ofLp (cLp x) =
      WithLp.ofLp (z x)
    rw [hc', hx]
  refine ⟨cLp, U, hcz', hlim, Eventually.of_forall fun t b => ?_⟩
  filter_upwards [hcz, MemLp.coeFn_toLp hc, MemLp.coeFn_toLp (hA t)] with x hx hc' hA'
  have hb := hpair t x (b x)
  have hcx := hpair t x (c x)
  let g := conductivityFactor p.toReal 1 (WithLp.ofLp (a x))
  let v := t⁻¹ • (fluxVector p.toReal 1 (WithLp.ofLp (a x) + t • WithLp.ofLp (c x)) -
    fluxVector p.toReal 1 (WithLp.ofLp (a x)))
  have hq : WithLp.ofLp (flatFluxQuotient p.toReal t (a x) (c x)) = v := by
    rfl
  rw [hq] at hb hcx
  rw [hc', hA', EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub]
  change ((WithLp.ofLp (b x)) - WithLp.ofLp (c x)) ⬝ᵥ v =
    (g *ᵥ WithLp.ofLp (b x) - WithLp.ofLp (z x)) ⬝ᵥ WithLp.ofLp (A t x)
  rw [sub_dotProduct, sub_dotProduct, ← hx, hb, hcx]

set_option maxHeartbeats 2700000 in
/-- The superquadratic trace-fiber minima converge using cutoff affine supports in the weighted gradient spaces. -/
theorem exists_tendsto_finiteScaledBregman_minima
    {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (h₂ : 2 < p) (hpTop : p ≠ ⊤) (hfinite : ∀ i, IsFiniteMeasure (μ i))
    (T : V →L[ℝ] B) (R : B →L[ℝ] V) (hR : ∀ k, T (R k) = k)
    (D : V →L[ℝ] Fields) (a : Fields)
    (ha : ∀ i, ∃ M : ℝ, ∀ᵐ x ∂μ i, ‖a i x‖ ≤ M)
    :
    let Q (w : V) := ∑ i, ∫ x, (WithLp.ofLp (D w i x)) ⬝ᵥ conductivity p.toReal 1
      (WithLp.ofLp (a i x)) *ᵥ (WithLp.ofLp (D w i x)) ∂μ i
    ∃ q : QuadraticForm ℝ B, (∀ k, IsGLB (Q '' {w | T w = k}) (q k)) ∧
      ∀ (k : B) (w : ℝ → V),
        (∀ᶠ t in 𝓝[≠] (0 : ℝ), T (w t) = k ∧ ∀ v : V, T v = k →
          finiteScaledBregman μ a (D (w t)) t ≤ finiteScaledBregman μ a (D v) t) →
        Tendsto (fun t => finiteScaledBregman μ a (D (w t)) t) (𝓝[≠] 0) (𝓝 (q k)) := by
  intro Q
  classical
  have hp : 1 < p := (by norm_num : (1 : ℝ≥0∞) < 2).trans h₂
  have hpr : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hpTop h₂
  have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
  choose M hM using ha
  have hex (i : ι) := by
    let := hfinite i
    exact exists_weightedLpConductivity h₂ hpTop hG (a i) (hM i)
  choose L hLae hLnorm using hex
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun i => Lp Plane 2 (μ i))
  let A : Fields →L[ℝ] H := e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj i))
  let G : V →L[ℝ] H := A.comp D
  have hA (b : Fields) (i : ι) : A b i = L i (b i) := rfl
  have hAnorm (b : Fields) : ‖A b‖ ^ 2 = ∑ i, ∫ x, (WithLp.ofLp (b i x)) ⬝ᵥ
      conductivity p.toReal 1 (WithLp.ofLp (a i x)) *ᵥ (WithLp.ofLp (b i x)) ∂μ i := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl (fun i _ => by rw [hA, hLnorm])
  have hfixed (b : Fields) :
      Tendsto (finiteScaledBregman μ a b) (𝓝[≠] 0) (𝓝 (‖A b‖ ^ 2)) := by
    rw [hAnorm]
    exact tendsto_finiteScaledBregman μ hp hpTop h₂ a b
  obtain ⟨q, P, hval, hclos, hglb, hpair⟩ := exists_quadraticTraceProjection T R hR G
  have hnorm (v : V) : ‖G v‖ ^ 2 = Q v := hAnorm (D v)
  refine ⟨q, (fun k => by simpa only [hnorm] using hglb k), ?_⟩
  intro k w hw
  let Y (t : ℝ) := G (w t)
  let E (t : ℝ) (v : V) := finiteScaledBregman μ a (D v) t
  let m (t : ℝ) := E t (w t)
  let U : Set V := {v | T v = k}
  let S : Set H := {z | ∀ i, IsSeparatedBackgroundTest (a i) (z i)}
  have hPzero (i : ι) : ∀ᵐ x ∂μ i, a i x = 0 → P k i x = 0 := by
    let Z : Set X := {x | ‖a i x‖ = 0}
    have hZ : MeasurableSet Z := measurableSet_eq_fun
      (Lp.stronglyMeasurable (a i)).norm.measurable measurable_const
    let eval : H →L[ℝ] Lp Plane 2 (μ i) := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    let mask : H →L[ℝ] Lp Plane 2 (μ i) := (l2MaskL hZ).comp eval
    have hImage : G '' U ⊆ mask.ker := by
      rintro _ ⟨v, hv, rfl⟩
      change l2MaskL hZ (A (D v) i) = 0
      rw [hA, l2MaskL_eq_zero_iff]
      filter_upwards [hLae i (D v i)] with x hx hxZ
      have hz : a i x = 0 := norm_eq_zero.mp hxZ
      simp [hx, hz, conductivityFactorCLM_zero hpr]
    have hK : P k ∈ mask.ker := closure_minimal hImage mask.isClosed_ker (hclos k)
    change l2MaskL hZ (P k i) = 0 at hK
    exact ((l2MaskL_eq_zero_iff hZ (P k i)).mp hK).mono fun x hx hzero =>
      hx (norm_eq_zero.mpr hzero)
  have hPS : P k ∈ closure S := mem_closure_separatedBackgroundTests μ a (P k) hPzero
  obtain ⟨C, hC, hCbound⟩ := exists_uniform_integral_scaledBregman_conductivity_bound_flat h₂ hpTop
  have hbound (t : ℝ) (ht : t ≠ 0) : ‖Y t‖ ^ 2 ≤ C * m t := by
    rw [show Y t = A (D (w t)) from rfl, hAnorm]
    unfold m E finiteScaledBregman
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hCbound (a i) (D (w t) i) ht)
  let M₀ : ℝ := ‖G (R k)‖ ^ 2 + 1
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  let M₁ : ℝ := C * M₀ + 1
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hbounded : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖Y t‖ ≤ M₁ := by
    have hf := hfixed (D (R k))
    have hf' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), E t (R k) < M₀ :=
      hf.eventually (Iio_mem_nhds (by dsimp [M₀, G]; linarith))
    filter_upwards [hw, hf', self_mem_nhdsWithin] with t htw htf ht
    have hb := (hbound t ht).trans (mul_le_mul_of_nonneg_left
      ((htw.2 (R k) (hR k)).trans htf.le) hC.le)
    dsimp [M₁]
    nlinarith [norm_nonneg (Y t), mul_nonneg hC.le hM₀]
  have hAff : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ⟪P k, Y t⟫_ℝ = ‖P k‖ ^ 2 := by
    filter_upwards [hw] with t ht
    simpa only [Y, ht.1, hval] using hpair (w t)
  have hsup : ∀ z ∈ S, ∃ (U' : ℝ → H) (b' : ℝ → ℝ),
      Tendsto U' (𝓝[≠] 0) (𝓝 z) ∧ Tendsto b' (𝓝[≠] 0) (𝓝 (‖z‖ ^ 2)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), 2 * ⟪U' t, Y t⟫_ℝ - b' t ≤ m t := by
    intro z hz
    have htests (i : ι) := by
      let := hfinite i
      exact separatedBackgroundTest_support h₂ hpTop (a i) (z i) (hz i)
    choose c U' hcz hUlim hquot using htests
    let W (t : ℝ) : H := e.symm (fun i => U' i t)
    have hWapply (t : ℝ) (i : ι) : W t i = U' i t := rfl
    have hW : Tendsto W (𝓝[≠] 0) (𝓝 z) := by
      have hpi := tendsto_pi_nhds.2 (fun i => hUlim i)
      simpa only [W, Function.comp_def, e.symm_apply_apply] using
        e.symm.continuous.continuousAt.tendsto.comp (show Tendsto (fun t i => U' i t) _ (𝓝 (e z)) from hpi)
    have hcA : A c = z := by
      ext i : 1
      apply Lp.ext
      exact (hLae i (c i)).trans (hcz i)
    have hcLim : Tendsto (finiteScaledBregman μ a c) (𝓝[≠] 0) (𝓝 (‖z‖ ^ 2)) := hcA ▸ hfixed c
    let b' (t : ℝ) := 2 * ⟪W t, z⟫_ℝ - finiteScaledBregman μ a c t
    have hb' : Tendsto b' (𝓝[≠] 0) (𝓝 (‖z‖ ^ 2)) := by
      have hh := ((hW.inner (tendsto_const_nhds (x := z))).const_mul 2).sub hcLim
      simpa only [b', real_inner_self_eq_norm_sq, two_mul, add_sub_cancel_right] using hh
    refine ⟨W, b', hW, hb', ?_⟩
    have hall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ i, ∀ b : Lp Plane p (μ i), ∀ᵐ x ∂μ i,
        ((WithLp.ofLp (b x)) - WithLp.ofLp (c i x)) ⬝ᵥ
          (t⁻¹ • (fluxVector p.toReal 1 (WithLp.ofLp (a i x) + t • WithLp.ofLp (c i x)) -
            fluxVector p.toReal 1 (WithLp.ofLp (a i x)))) =
          ⟪U' i t x, conductivityFactorCLM p.toReal 1 (WithLp.ofLp (a i x)) (b x) - z i x⟫_ℝ :=
      eventually_all.mpr hquot
    filter_upwards [hall, self_mem_nhdsWithin] with t ht ht₀
    have h := finiteScaledBregman_support μ hp hpTop a (D (w t)) c ht₀ (W t) (Y t) z (by
      intro i
      filter_upwards [ht i (D (w t) i), hLae i (D (w t) i)] with x hx hf
      change _ = ⟪W t i x, A (D (w t)) i x - z i x⟫_ℝ
      rw [hWapply, hA, hf]
      exact hx)
    dsimp only [m, E, b']
    linarith only [h]
  have hrelax : ‖P k‖ ^ 2 ∈ closure ((fun v => ‖G v‖ ^ 2) '' U) := by
    have h := image_closure_subset_closure_image (continuous_norm.pow 2)
      ⟨P k, hclos k, rfl⟩
    rwa [image_image] at h
  rw [hval]
  exact tendsto_quadratic_of_moving_minima hPS hM₁ hbounded hAff hsup
    (E := E) (F := G) (U := U) (fun v _ => hfixed (D v))
    (fun v hv => hw.mono fun t ht => ht.2 v hv) hrelax

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_tendsto_finiteScaledBregman_minima
