import TauCeti.Analysis.Sobolev.W1p.Localization
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import SurfaceCharts
import AtlasPoincare

open MeasureTheory Set TopologicalSpace Topology TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

abbrev NormalPlane := WithLp 2 (ℝ × ℝ)

/-- Coordinates with the first axis normal to the flat boundary. -/
noncomputable def chartToNormalPlane : ChartPlane ≃ₗᵢ[ℝ] NormalPlane where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    ((LinearEquiv.finTwoArrow ℝ ℝ).trans (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]

@[simp] theorem chartToNormalPlane_fst (x : ChartPlane) :
    (chartToNormalPlane x).fst = x 0 := rfl

/-- A Euclidean ball cut by the normal half-space through its center. -/
noncomputable def normalHalfBall (z : NormalPlane) (r : ℝ) : Opens NormalPlane :=
  normalHalfSpace z.fst ⊓ ⟨Metric.ball z r, Metric.isOpen_ball⟩

set_option maxHeartbeats 500000 in
/-- After localization by a cutoff, the trace on the flat part of a
half-ball is given by the half-space trace. The action on any continuous
representative is the usual cutoff boundary restriction. -/
theorem exists_localizedHalfBallTrace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (z : NormalPlane) {r : ℝ} (hr : 0 < r) :
    ∃ χ : NormalPlane → ℝ, χ z = 1 ∧ Continuous χ ∧ tsupport χ ⊆ Metric.ball z r ∧
      ∃ T : W1p (volume : Measure NormalPlane) (normalHalfBall z r) p →L[ℝ] Lp ℝ p (volume : Measure ℝ),
        ∀ (u : W1p (volume : Measure NormalPlane) (normalHalfBall z r) p) (f : NormalPlane → ℝ),
          Continuous f → (W1p.value u =ᵐ[volume.restrict (normalHalfBall z r : Set NormalPlane)] f) →
          ∀ᵐ y ∂(volume : Measure ℝ),
            T u y = χ (WithLp.toLp 2 (z.fst, y)) * f (WithLp.toLp 2 (z.fst, y)) := by
  let U := normalHalfBall z r
  let H := normalHalfSpace (E := ℝ) z.fst
  obtain ⟨χ, hsupp, hcompact, hχ, _, hz⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Metric.ball_mem_nhds z hr)
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨B, hB, hχB, hgradB⟩ := hχ₁.exists_abs_le_and_norm_gradient_le hcompact
  have hUH : U ≤ H := inf_le_left
  have hsupport : (H : Set NormalPlane) ∩ tsupport χ ⊆ U :=
    fun _ hx => ⟨hx.1, hsupp hx.2⟩
  let L : W1p (volume : Measure NormalPlane) U p →L[ℝ] W1p (volume : Measure NormalPlane) H p :=
    W1p.localizeL hUH χ hχ hB (fun x _ => hχB x) (fun x _ => hgradB x) hsupport
  let T : W1p (volume : Measure NormalPlane) U p →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
    (W1p.halfSpaceTrace (E := ℝ) hp_top z.fst).comp L
  refine ⟨χ, hz, hχ.continuous, hsupp, T, ?_⟩
  intro u f hf huf
  have hloc : W1p.value (L u) =ᵐ[volume.restrict (H : Set NormalPlane)]
      (U : Set NormalPlane).indicator (fun x => χ x • W1p.value u x) :=
    W1p.value_localizeL_ae hUH hχ hB (fun x _ => hχB x) (fun x _ => hgradB x) hsupport u
  have huf' := (ae_restrict_iff' U.isOpen.measurableSet).1 huf
  have huv : W1p.value (L u) =ᵐ[volume.restrict (H : Set NormalPlane)] fun x => χ x * f x := by
    refine hloc.trans ?_
    filter_upwards [ae_restrict_of_ae huf', ae_restrict_mem H.isOpen.measurableSet] with x hfx hx
    by_cases hU : x ∈ U
    · rw [indicator_of_mem hU, hfx hU, smul_eq_mul]
    · rw [indicator_of_notMem hU, image_eq_zero_of_notMem_tsupport
        (fun hxs => hU ⟨hx, hsupp hxs⟩), zero_mul]
  have hhalf := W1p.halfSpaceTrace_apply_ae_of_continuousOn
    (E := ℝ) (u := L u) (f := fun x => χ x * f x) hp_top z.fst
    (hχ.continuous.mul hf).continuousOn huv
  simpa only [T, ContinuousLinearMap.comp_apply] using hhalf

set_option maxHeartbeats 1600000 in
/-- A boundary-centered surface chart admits a localized flat trace to
boundary Lp that detects the constant one. -/
theorem exists_surfaceChart_boundaryNormalization {M : Type*} [TopologicalSpace M]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (c : RelativelyCompactSurfaceChart M)
    (hc : c.center.val 0 = 0) :
    letI := SobolevChartFamily.isFiniteMeasure_restrict_chart c.bounded_domain
    ∃ T : W1p volume c.domain p →L[ℝ] Lp ℝ p (volume : Measure ℝ), T (W1p.const 1) ≠ 0 := by
  let := SobolevChartFamily.isFiniteMeasure_restrict_chart c.bounded_domain
  let e := chartToNormalPlane
  let z := e c.center.val
  let U := normalHalfBall z c.radius
  let g := e.symm.toAffineIsometryEquiv
  have hz : z.fst = 0 := hc
  have hU : (U : Set NormalPlane) = g ⁻¹' (c.domain : Set ChartPlane) := by
    ext x
    have hfst : (e.symm x) 0 = x.fst := by
      rw [← chartToNormalPlane_fst (e.symm x)]
      exact congrArg WithLp.fst (e.apply_symm_apply x)
    have hdist : dist (e.symm x) c.center.val = dist x z := by
      rw [← e.dist_map, e.apply_symm_apply]
    change z.fst < x.fst ∧ dist x z < c.radius ↔
      dist (e.symm x) c.center.val < c.radius ∧ 0 < (e.symm x) 0
    rw [hz, hfst, hdist, and_comm]
  obtain ⟨χ, hχ, hχcont, _, T, hT⟩ := exists_localizedHalfBallTrace (p := p) hp_top z c.radius_pos
  let P : W1p volume c.domain p →L[ℝ] W1p (volume : Measure NormalPlane) U p := W1p.compAffineIsometryEquivL g hU
  refine ⟨T.comp P, ?_⟩
  let u : W1p volume c.domain p := W1p.const 1
  have heq : W1p.value u =ᵐ[volume.restrict (c.domain : Set ChartPlane)] fun _ => 1 := by
    rw [W1p.value_const]
    exact Lp.coeFn_const _ _ _
  have hmp : MeasurePreserving g (volume.restrict (U : Set NormalPlane))
      (volume.restrict (c.domain : Set ChartPlane)) :=
    hU ▸ g.measurePreserving.restrict_preimage c.domain.isOpen.measurableSet
  have hpull : W1p.value (P u) =ᵐ[volume.restrict (U : Set NormalPlane)] fun _ => 1 :=
    (W1p.value_compAffineIsometryEquivL_ae g hU u).trans
      (hmp.quasiMeasurePreserving.ae heq)
  have htrace : T (P u) =ᵐ[volume] fun y => χ (WithLp.toLp 2 (z.fst, y)) := by
    filter_upwards [hT (P u) (fun _ => 1) continuous_const hpull] with y hy
    simpa only [mul_one] using hy
  intro hzero
  change T (P u) = 0 at hzero
  rw [hzero] at htrace
  have hvae := htrace.symm.trans (Lp.coeFn_zero ℝ p (volume : Measure ℝ))
  have hcont : Continuous (fun y => χ (WithLp.toLp 2 (z.fst, y))) := by
    exact hχcont.comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
      (continuous_const.prodMk continuous_id))
  have hident := (Continuous.ae_eq_iff_eq (volume : Measure ℝ) hcont continuous_const).1 hvae
  have hbad := congrFun hident z.snd
  have hcoord : WithLp.toLp 2 (z.fst, z.snd) = z := by
    cases z
    rfl
  rw [hcoord, hχ] at hbad
  exact one_ne_zero hbad

/-- The retained boundary chart supplies the normalization required
by the surface Dirichlet minimization theorem. -/
theorem exists_surfaceBoundaryPoint_normalization
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) (∞ : ℕ∞ω) M] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ c.chart.source) (hcenter : c.center = c.chart x)
    (hb : (𝓡∂ 2).IsBoundaryPoint x) :
    letI := SobolevChartFamily.isFiniteMeasure_restrict_chart c.bounded_domain
    ∃ T : W1p volume c.domain p →L[ℝ] Lp ℝ p (volume : Measure ℝ), T (W1p.const 1) ≠ 0 :=
  exists_surfaceChart_boundaryNormalization hp_top c (c.center_on_model_boundary hc hx hcenter hb)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_localizedHalfBallTrace

#print axioms PLaplaceGenus.exists_surfaceChart_boundaryNormalization

#print axioms PLaplaceGenus.exists_surfaceBoundaryPoint_normalization
