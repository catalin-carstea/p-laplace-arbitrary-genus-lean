import SurfaceChartBoundaryFlux
import FluxVectorContinuity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Filter Function MeasureTheory Set Metric TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

private abbrev Plane := ℝ × ℝ

private theorem local_continuous_le_zero_of_smooth_pairings
    (U : Set ℝ) (hU : IsOpen U) (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * f y ∂volume) = 0) :
    ∀ y ∈ U, f y ≤ 0 := by
  intro y hy
  by_contra! hy'
  have hopen : IsOpen (U ∩ {z | 0 < f z}) := hU.inter (isOpen_lt continuous_const hf)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen y ⟨hy, hy'⟩
  let b : ContDiffBump y := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbSub : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show b.rOut < r by dsimp [b]; linarith)).trans
      (hball.trans inter_subset_left)
  have hnonneg (z : ℝ) : 0 ≤ b z * f z := by
    by_cases hz : z ∈ ball y r
    · exact mul_nonneg (b.nonneg' z) (show 0 < f z from (hball hz).2).le
    · have hz' : r ≤ dist z y := le_of_not_gt (fun h => hz (Metric.mem_ball.mpr h))
      rw [b.zero_of_le_dist (show b.rOut ≤ dist z y from le_trans (by dsimp [b]; linarith) hz'),
        zero_mul]
  have hby : b y = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]
    dsimp [b]
    positivity)
  have hpos : 0 < ∫ z : ℝ, b z * f z := by
    apply (b.continuous.mul hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := y) (b.hasCompactSupport.mono (Function.support_mul_subset_left _ _)) hnonneg
    change b y * f y ≠ 0
    simpa only [hby, one_mul] using hy'.ne'
  have hzero : ∀ᵐ z : ℝ ∂volume, z ∉ U → b z * f z = 0 := by
    apply Eventually.of_forall
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hbSub h)), zero_mul]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero, h b b.contDiff hbSub] at hpos
  exact (lt_irrefl 0) hpos

private theorem local_continuous_eq_zero_of_smooth_pairings
    (U : Set ℝ) (hU : IsOpen U) (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U →
      (∫ y in U, ψ y * f y ∂volume) = 0) :
    ∀ y ∈ U, f y = 0 := by
  intro y hy
  have hneg (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ U) :
      (∫ y in U, ψ y * (-f y) ∂volume) = 0 := by
    simp only [mul_neg, integral_neg, h ψ hψ hψs, neg_zero]
  exact le_antisymm (local_continuous_le_zero_of_smooth_pairings U hU f hf h y hy)
    (neg_nonpos.mp (local_continuous_le_zero_of_smooth_pairings U hU (-f) hf.neg hneg y hy))

private theorem exists_rectangle_boundary_test {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {c : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle c) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ r.face) :
    ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ r.ambient ∧ ∀ y, φ (0, y) = ψ y := by
  let b : ContDiffBump (0 : ℝ) :=
    ⟨r.R / 4, r.R / 2, by have h := r.R_pos; positivity, by linarith [r.R_pos]⟩
  let φ : Plane → ℝ := fun z => b z.1 * ψ z.2
  refine ⟨φ, (b.contDiff.comp contDiff_fst).mul (hψ.comp contDiff_snd), ?_, ?_⟩
  · have hsub : tsupport φ ⊆ (tsupport b) ×ˢ (tsupport ψ) := by
      apply closure_minimal _ ((isClosed_tsupport b).prod (isClosed_tsupport ψ))
      intro z hz
      refine ⟨?_, ?_⟩
      · by_contra hn
        exact hz (by simp [φ, image_eq_zero_of_notMem_tsupport hn])
      · by_contra hn
        exact hz (by simp [φ, image_eq_zero_of_notMem_tsupport hn])
    intro z hz
    have hb := (hsub hz).1
    rw [b.tsupport_eq, mem_closedBall, Real.dist_eq, sub_zero] at hb
    have h : |z.1| ≤ r.R / 2 := hb
    rw [abs_le] at h
    exact ⟨⟨by linarith [h.1, r.R_pos], by linarith [h.2, r.R_pos]⟩, hψs (hsub hz).2⟩
  · intro y
    have hb : b 0 = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_self]
      exact (div_pos r.R_pos (by norm_num)).le)
    simp [φ, hb]

private theorem boundary_density_continuous_extension {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {c : RelativelyCompactSurfaceChart M}
    (r : SurfaceBoundaryRectangle c) (J : Plane → Plane)
    (hJ : ContinuousOn J r.closedPositive) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ y ∈ r.face, F y = (J (0, y)).1 := by
  let τ (y : ℝ) : ℝ := max r.lo (min r.hi y)
  let e (y : ℝ) : Plane := (0, τ y)
  have he : Continuous e := continuous_const.prodMk (continuous_const.max (continuous_const.min continuous_id))
  have hmaps : MapsTo e univ r.closedPositive := by
    intro y _
    exact ⟨⟨le_rfl, r.R_pos.le⟩,
      ⟨le_max_left _ _, max_le r.lo_lt_hi.le (min_le_left _ _)⟩⟩
  refine ⟨fun y => (J (e y)).1, continuous_fst.comp (continuousOn_univ.mp (hJ.comp he.continuousOn hmaps)),
    fun y hy => ?_⟩
  change (J (0, max r.lo (min r.hi y))).1 = _
  rw [min_eq_right hy.2.le, max_eq_right hy.1.le]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- Two weak boundary maps which agree on smooth traces localized to a
common chart see the same outward normal density on its flat face. -/
theorem surfaceBoundaryCurrent_eq_normalComponent_of_agree_on_rectangle
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀₀ : ∀ x, 0 ≤ σ₀ x) (hσ₁₀ : ∀ x, 0 ≤ σ₁ x)
    (ρ₀ ρ₁ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ₀ : ρ₀.IsSubordinate (fun i => (c i).source))
    (hρ₁ : ρ₁.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (Λ₀ Λ₁ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ)
    (hΛ₀ : let part := surfaceWeightedPartition c hc horient g₀ σ₀ ρ₀ hρ₀
      ∀ w : V, Λ₀ (T w) = (a).metricFluxIntegral part.metric part.weighted u₀.val w.val)
    (hΛ₁ : let part := surfaceWeightedPartition c hc horient g₁ σ₁ ρ₁ hρ₁
      ∀ w : V, Λ₁ (T w) = (a).metricFluxIntegral part.metric part.weighted u₁.val w.val)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (v₀ v₁ : ChartPlane → Covector)
    (hv₀ : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₀.val j) q) = v₀ q)
    (hv₁ : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₁.val j) q) = v₁ q)
    (hJ₀ : ContinuousOn (surfaceChartFluxVector p.toReal g₀ σ₀ j v₀) r.closedPositive)
    (hJ₁ : ContinuousOn (surfaceChartFluxVector p.toReal g₁ σ₁ j v₁) r.closedPositive)
    (hagree : ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ r.ambient → ∀ w : V,
      (∀ i, W1p.value (w.val i) =ᵐ[(a).chartMeasure i]
        surfaceRectangleTest (c := c) j φ ∘ (c i).coordinates.symm) →
      Λ₀ (T w) = Λ₁ (T w)) :
    ∀ y ∈ r.face, -(surfaceChartFluxVector p.toReal g₀ σ₀ j v₀ (0, y)).1 =
      -(surfaceChartFluxVector p.toReal g₁ σ₁ j v₁ (0, y)).1 := by
  let J₀ := surfaceChartFluxVector p.toReal g₀ σ₀ j v₀
  let J₁ := surfaceChartFluxVector p.toReal g₁ σ₁ j v₁
  obtain ⟨F₀, hF₀, hEq₀⟩ := boundary_density_continuous_extension r J₀ hJ₀
  obtain ⟨F₁, hF₁, hEq₁⟩ := boundary_density_continuous_extension r J₁ hJ₁
  have htest (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ r.face) :
      (∫ y in r.face, ψ y * (F₀ y - F₁ y) ∂volume) = 0 := by
    obtain ⟨φ, hφ, hφs, hφ₀⟩ := exists_rectangle_boundary_test r ψ hψ hψs
    obtain ⟨w₀, hw₀, hpair₀⟩ := exists_surfaceBoundaryCurrent_rectangle_pairing hc horient hp hpTop
      g₀ σ₀ hσ₀ hσ₀₀ ρ₀ hρ₀ u₀ Λ₀ hΛ₀ j r v₀ hv₀ hJ₀ φ hφ hφs
    obtain ⟨w₁, hw₁, hpair₁⟩ := exists_surfaceBoundaryCurrent_rectangle_pairing hc horient hp hpTop
      g₁ σ₁ hσ₁ hσ₁₀ ρ₁ hρ₁ u₁ Λ₁ hΛ₁ j r v₁ hv₁ hJ₁ φ hφ hφs
    have hw : w₀ = w₁ := by
      apply Subtype.ext
      funext i
      exact W1p.ext_value (Lp.ext ((hw₀ i).trans (hw₁ i).symm))
    have hΛ₁w : Λ₁ (T w₀) = -(∫ y in r.face, φ (0, y) * (J₁ (0, y)).1) :=
      (congrArg (fun w : V => Λ₁ (T w)) hw).trans hpair₁
    have hpair : (∫ y in r.face, φ (0, y) * (J₀ (0, y)).1) =
        ∫ y in r.face, φ (0, y) * (J₁ (0, y)).1 :=
      neg_injective (hpair₀.symm.trans ((hagree φ hφ hφs w₀ hw₀).trans hΛ₁w))
    have heq₀ : (∫ y in r.face, φ (0, y) * (J₀ (0, y)).1) =
        ∫ y in r.face, ψ y * F₀ y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
      rw [hφ₀ y, hEq₀ y hy]
    have heq₁ : (∫ y in r.face, φ (0, y) * (J₁ (0, y)).1) =
        ∫ y in r.face, ψ y * F₁ y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
      rw [hφ₀ y, hEq₁ y hy]
    have hψc : HasCompactSupport ψ :=
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self))
    have hi (F : ℝ → ℝ) (hF : Continuous F) : IntegrableOn (fun y => ψ y * F y) r.face :=
      ((hψ.continuous.mul hF).integrable_of_hasCompactSupport
        (hψc.mono (Function.support_mul_subset_left _ _))).integrableOn
    simp_rw [mul_sub]
    rw [integral_sub (hi F₀ hF₀) (hi F₁ hF₁), ← heq₀, ← heq₁, hpair, sub_self]
  have hK := local_continuous_eq_zero_of_smooth_pairings r.face isOpen_Ioo (F₀ - F₁)
    (hF₀.sub hF₁) htest
  intro y hy
  have hy' : F₀ y = F₁ y := sub_eq_zero.mp (hK y hy)
  exact congrArg Neg.neg ((hEq₀ y hy).symm.trans (hy'.trans (hEq₁ y hy)))

set_option maxHeartbeats 4600000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- With continuous background differential representatives, equality of
the weak currents identifies the normal flux everywhere on an inner window,
including points where the background differential vanishes. -/
theorem surfaceBoundaryCurrent_eq_normalComponent_on_innerWindow
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀₀ : ∀ x, 0 ≤ σ₀ x) (hσ₁₀ : ∀ x, 0 ≤ σ₁ x)
    (ρ₀ ρ₁ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ₀ : ρ₀.IsSubordinate (fun i => (c i).source))
    (hρ₁ : ρ₁.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ)
    (hΛ₀ : let part := surfaceWeightedPartition c hc horient g₀ σ₀ ρ₀ hρ₀
      ∀ w : V, Λ (T w) = (a).metricFluxIntegral part.metric part.weighted u₀.val w.val)
    (hΛ₁ : let part := surfaceWeightedPartition c hc horient g₁ σ₁ ρ₁ hρ₁
      ∀ w : V, Λ (T w) = (a).metricFluxIntegral part.metric part.weighted u₁.val w.val)
    (j : ι) (v₀ v₁ : ChartPlane → Covector)
    (hv₀ : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₀.val j) q) = v₀ q)
    (hv₁ : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u₁.val j) q) = v₁ q)
    (hvc₀ : ContinuousOn v₀ (c j).coordinateClosure)
    (hvc₁ : ContinuousOn v₁ (c j).coordinateClosure) :
    ∀ y ∈ (c j).innerBoundaryWindow, -(surfaceChartFluxVector p.toReal g₀ σ₀ j v₀ (0, y)).1 =
      -(surfaceChartFluxVector p.toReal g₁ σ₁ j v₁ (0, y)).1 := by
  intro y hy
  obtain ⟨r, hr, _⟩ := SurfaceBoundaryRectangle.exists_face_mem_innerBoundaryWindow hy
  have hp' : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  have hcont (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
      (v : ChartPlane → Covector) (hv : ContinuousOn v (c j).coordinateClosure) :
      ContinuousOn (surfaceChartFluxVector p.toReal g σ j v) r.closedPositive := by
    let k := chartProductCoordinates.symm
    have hk : MapsTo k r.closedPositive (c j).coordinateClosure :=
      r.inverse_maps_closedPositive_coordinateClosure
    have hf : ContinuousOn (fun q => fluxVector p.toReal (g.coeff j q) (v q)) (c j).coordinateClosure :=
      continuousOn_fluxVector_of_gt_one hp' (g.continuousOn j) hv (g.posDef j)
    have hj := hf.comp k.continuous.continuousOn hk
    have hs := (hσ.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).comp
      k.continuous.continuousOn hk
    exact (hs.mul ((continuous_apply (0 : Fin 2)).comp_continuousOn hj)).prodMk
      (hs.mul ((continuous_apply (1 : Fin 2)).comp_continuousOn hj))
  exact surfaceBoundaryCurrent_eq_normalComponent_of_agree_on_rectangle hc horient hp hpTop
    g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ hσ₀₀ hσ₁₀ ρ₀ ρ₁ hρ₀ hρ₁ u₀ u₁ Λ Λ hΛ₀ hΛ₁ j r v₀ v₁ hv₀ hv₁
    (hcont g₀ σ₀ hσ₀ v₀ hvc₀) (hcont g₁ σ₁ hσ₁ v₁ hvc₁) (fun _ _ _ _ _ => rfl) y hr

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceBoundaryCurrent_eq_normalComponent_of_agree_on_rectangle
#print axioms PLaplaceGenus.surfaceBoundaryCurrent_eq_normalComponent_on_innerWindow
