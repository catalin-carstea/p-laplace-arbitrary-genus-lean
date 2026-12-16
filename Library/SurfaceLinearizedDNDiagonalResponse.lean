import SurfaceLinearizedDNQuadraticMinimum
import SurfaceSuperquadraticResponse
import SurfaceSubquadraticResponse
import SurfaceExponentFibers
import SurfaceBackgroundGradientBound

noncomputable section

open Set Filter Function MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff BigOperators Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_twoE : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_finite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem two_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_finite
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop
local notation "T₂" => surfaceBoundaryTraceL c hc ho one_lt_twoE two_finite
local notation "X₂" => BoundaryTraceSpace (p := 2) c hc

set_option maxHeartbeats 12500000 in
set_option synthInstance.maxHeartbeats 260000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the common smooth boundary direction, the nonlinear symmetric
second response is the diagonal of the genuine linearized DN map.
Both exponent ranges use the same full quadratic trace fiber. -/
theorem surfaceLinearizedDN_diagonal_is_secondResponse
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) {F : M → ℝ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F)
    (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F x ≠ 0)
    (hvalue : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm)
    (hweak : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0)
    (z : V) (z₂ : V₂) (ψ : M → ℝ)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      ψ ∘ (c i).coordinates.symm)
    (hz₂ : ∀ i, (W1p.value (z₂.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      ψ ∘ (c i).coordinates.symm)
    (Λ : X₂ →L[ℝ] X₂ →L[ℝ] ℝ) :
    let hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    let v := NoncriticalCovectors.ofC1Representative hc ho F hF hnc
    let C := SurfaceConductivityDensity.linearized hc ho hpR g σ hσ hσpos v
    let Q (w : V₂) := surfaceDensityFlux hc ho C ρ w.1 w.1
    let E := surfaceReducedEnergy hp hpTop c hc ho g σ ρ hρ
    Continuous Q → (IsLeast (Q '' {w | T₂ w = T₂ z₂}) (Λ (T₂ z₂) (T₂ z₂))) →
    Tendsto (symmetricSecondQuotient E (T u) (T z)) (𝓝[≠] 0) (𝓝 (Λ (T₂ z₂) (T₂ z₂))) := by
  intro hpR v C Q E hQc hleast
  let A i q := conductivity p.toReal (g.coeff i q) (v.value i q)
  let part := surfaceWeightedPartition c hc ho g σ ρ hρ
  let K (w : V₂) i q := part.weighted i q *
    (WithLp.ofLp (W1p.gradient (w.1 i) q) ⬝ᵥ A i q *ᵥ WithLp.ofLp (W1p.gradient (w.1 i) q))
  have hQ (w : V₂) : Q w = ∑ i, ∫ q, K w i q ∂(a).chartMeasure i := by
    unfold Q surfaceDensityFlux
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    refine Eventually.of_forall fun q => ?_
    dsimp only [K, part, surfaceWeightedPartition, A, C, SurfaceConductivityDensity.linearized,
      linearizedChartDensity]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  have hread := weakSection_closedChartCovectors hc ho hpTop u hF hvalue
  have hgrad (i : ι) : ∀ᵐ q ∂(a).chartMeasure i,
      WithLp.ofLp (W1p.gradient (u.1 i) q) = v.value i q := (hread i).2
  let : ∀ i, IsFiniteMeasure (volume.restrict ((a).domain i : Set ChartPlane)) :=
    fun i => SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
  rcases lt_or_gt_of_ne hp₂ with hp_lt | hp_gt
  · let J := (a).compatibleExponent hpTop two_finite hp_lt.le
    have hJ : J z₂ = z := compatibleExponent_eq_of_common_values c hc ho hpTop two_finite hp_lt.le
      z z₂ ψ hz hz₂
    have hA (i : ι) : ContinuousOn (A i) (c i).coordinateClosure :=
      continuousOn_conductivity_comp p.toReal (g.continuousOn i) (v.continuousOn i)
        (g.posDef i) (v.ne_zero i)
    have hApos (i : ι) (q : ChartPlane) (hq : q ∈ (c i).coordinateClosure) :
        (A i q).PosDef ∨ A i q = 0 :=
      Or.inl (conductivity_posDef hpR (g.posDef i q hq) (v.ne_zero i q hq))
    obtain ⟨fields, hfields⟩ := exists_surfaceWeightedConductivityFields hc ho A hA hApos σ
      hσ (fun x => (hσpos x).le) ρ
    let S (w : V₂) i q := part.weighted i q *
      (WithLp.ofLp (W1p.gradient (w.1 i) q) ⬝ᵥ conductivity p.toReal (part.metric i q)
        (WithLp.ofLp (W1p.gradient (u.1 i) q)) *ᵥ WithLp.ofLp (W1p.gradient (w.1 i) q))
    have hS (w : V₂) (i : ι) : S w i =ᵐ[(a).chartMeasure i] K w i := by
      filter_upwards [hgrad i] with q hq
      change _ * (_ ⬝ᵥ conductivity p.toReal (g.coeff i q) _ *ᵥ _) =
        _ * (_ ⬝ᵥ conductivity p.toReal (g.coeff i q) (v.value i q) *ᵥ _)
      rw [hq]
    have hnonzero (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, W1p.gradient (u.1 i) q ≠ 0 := by
      filter_upwards [hgrad i, ae_restrict_mem (c i).domain.isOpen.measurableSet] with q hq hqd h0
      exact v.ne_zero i q ((c i).domain_subset_coordinateClosure (hc i) hqd)
        (hq.symm.trans (by rw [h0]; rfl))
    have hfin (w : V₂) (i : ι) : Integrable (S w i) ((a).chartMeasure i) := by
      let f := lpFieldMap (fields.field i) (fields.measurable_field i) (fields.upper i)
        (fields.bound i) (W1p.gradient (w.1 i))
      have hf := (Lp.memLp f).integrable_norm_rpow two_ne_zero two_finite
      rw [ENNReal.toReal_ofNat] at hf
      simp only [Real.rpow_two] at hf
      apply hf.congr
      filter_upwards [hS w i, lpFieldMap_ae (fields.field i) (fields.measurable_field i)
        (fields.upper i) (fields.bound i) (W1p.gradient (w.1 i)),
        ae_restrict_mem (c i).domain.isOpen.measurableSet] with q hs hfield hqd
      change ‖f q‖ ^ (2 : ℕ) = S w i q
      rw [hs, hfield]
      exact hfields i q ((c i).domain_subset_coordinateClosure (hc i) hqd) _
    let D : Set V₂ := {w | T₂ w = T₂ z₂ ∧
      (∀ i, ∀ᵐ q ∂(a).chartMeasure i, W1p.gradient (u.1 i) q = 0 → W1p.gradient (w.1 i) q = 0) ∧
      ∀ i, Integrable (S w i) ((a).chartMeasure i)}
    have hD : D = {w | T₂ w = T₂ z₂} := by
      ext w
      refine ⟨fun h => h.1, fun h => ⟨h, ?_, hfin w⟩⟩
      intro i
      exact (hnonzero i).mono fun _ hn h0 => (hn h0).elim
    have hQS (w : V₂) : (∑ i, ∫ q, S w i q ∂(a).chartMeasure i) = Q w := by
      rw [hQ]
      exact Finset.sum_congr rfl (fun i _ => integral_congr_ae (hS w i))
    obtain ⟨R, hR, hRbound⟩ :=
      exists_bound_chartMetricGradient hc ho hpTop g v.value v.continuousOn u hgrad
    obtain ⟨m, hm, _, hlim⟩ := exists_surfaceSubquadraticSecondVariation hc ho hp hp_lt
      hinner root hroot g σ hσ hσpos ρ hρ u hR hRbound hweak z₂
      (show z₂ ∈ D by rw [hD]; rfl)
    have hm' : IsGLB ((fun w : V₂ => ∑ i, ∫ q, S w i q ∂(a).chartMeasure i) '' D) m := hm
    have hmQ : IsGLB (Q '' {w | T₂ w = T₂ z₂}) m := by
      simpa only [hD, hQS] using hm'
    have hmq := hmQ.unique hleast.isGLB
    change Tendsto (symmetricSecondQuotient E (T u) (T (J z₂))) (𝓝[≠] 0) (𝓝 m) at hlim
    rwa [hJ, hmq] at hlim
  · let J := (a).compatibleExponent two_finite hpTop hp_gt.le
    have hJ : J z = z₂ := compatibleExponent_eq_of_common_values c hc ho two_finite hpTop hp_gt.le
      z₂ z ψ hz₂ hz
    let Qp (w : V) := ∑ i, ∫ q, part.weighted i q *
      (WithLp.ofLp (W1p.gradient (w.1 i) q) ⬝ᵥ A i q *ᵥ
        WithLp.ofLp (W1p.gradient (w.1 i) q)) ∂(a).chartMeasure i
    have hQp (w : V) : Q (J w) = Qp w := by
      rw [hQ]
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [(a).compatibleExponent_gradient two_finite hpTop hp_gt.le w i] with q hq
      change _ * (WithLp.ofLp (W1p.gradient ((J w).1 i) q) ⬝ᵥ _ *ᵥ
        WithLp.ofLp (W1p.gradient ((J w).1 i) q)) = _
      rw [hq]
    obtain ⟨q, hq, _, hlim⟩ := exists_surfaceSuperquadraticSecondVariation hc ho hp hpTop
      hinner root hroot hp_gt g σ hσ hσpos ρ hρ v.value v.continuousOn u hgrad hweak
    have hq' : IsGLB (Qp '' {w | T w = T z}) (q (T z)) := hq (T z)
    let S : Set V := {w | T w = T z}
    let S₂ : Set V₂ := {w | T₂ w = T₂ z₂}
    have hsubset : J '' S ⊆ S₂ := by
      rintro _ ⟨w, hw, rfl⟩
      exact exponentFiber_subset c hc ho hinner one_lt_twoE hp two_finite hpTop hp_gt.le z₂ z hJ w hw
    have hdense : S₂ ⊆ closure (J '' S) :=
      fun w hw => exponentFiber_dense c hc ho hinner one_lt_twoE hp two_finite hpTop hp_gt.le z₂ z hJ w hw
    have hset : Qp '' S = Q '' (J '' S) := by
      rw [Set.image_image]
      exact congrArg (fun f : V → ℝ => f '' S) (funext fun w => (hQp w).symm)
    rw [hset] at hq'
    have hlow : q (T z) ∈ lowerBounds (Q '' S₂) := by
      rintro _ ⟨w, hw, rfl⟩
      have hclosed : IsClosed {w : V₂ | q (T z) ≤ Q w} := isClosed_le continuous_const hQc
      have hsubset' : J '' S ⊆ {w : V₂ | q (T z) ≤ Q w} := fun _ hy =>
        hq'.1 (mem_image_of_mem Q hy)
      exact closure_minimal hsubset' hclosed (hdense hw)
    have hup : Λ (T₂ z₂) (T₂ z₂) ∈ lowerBounds (Q '' (J '' S)) :=
      fun _ ⟨w, hw, hq⟩ => hq ▸ hleast.2 (mem_image_of_mem Q (hsubset hw))
    have heq : q (T z) = Λ (T₂ z₂) (T₂ z₂) :=
      le_antisymm (hleast.isGLB.2 hlow) (hq'.2 hup)
    have ht := hlim (T z)
    rwa [heq] at ht

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceLinearizedDN_diagonal_is_secondResponse
