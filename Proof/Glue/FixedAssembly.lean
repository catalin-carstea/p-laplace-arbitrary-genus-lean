import Proof.Glue.FixedEncoder

/-!
# Theorem 1.4 (`th:fixed`, TeX lines 294–309): assembly

The reference's arbitrary admissible family `c` is used directly: the development's
general-atlas strong branch `exists_surfaceFlatFixedTrace_strongBranch` (any admissible `c`) is
applied with one auxiliary partition `ρ₀`; its strong solution does not depend on the partition,
and `nonempty_surfaceFlatFixedTraceSolution_of_strong` produces the variational solution for the
given partition `ρ`.  The `C¹` metric `g` at finite `C^{1,α}` distance is encoded as a coefficient
field by `FixedEncoder`.  The norms are compared by `FixedNorms`, the gradient floor by
`FixedGradient`.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix Metric
open scoped Manifold ContDiff ENNReal Topology NNReal

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart DirichletHolder
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 1.4.**  Fix the finite atlas `c` defining the norms, a smooth immersion
`κ : M → ℝ²`, a constant positive definite `G₀`, `a ≠ 0`, `0 < α < 1` and a compact interval
`[p₀, p₁] ⊂ (1, ∞)`.  Let `g₀ = κ^* G₀` (characterised by `hg₀`), `ℓ = a · κ` and
`s₀ = (aᵀ G₀⁻¹ a)^{1/2}`.  There are `ε, C > 0` such that for every `p ∈ [p₀, p₁]` and every
`C¹` metric `g` with `‖g - g₀‖_{C^{1,α}} < ε` (hence a `C^{1,α}` metric), the variational solution `u` of `eq:dir` with
trace `ℓ|∂M` has a `C²` representative `U` with `‖U - ℓ‖_{C^{2,α}} ≤ C ‖g - g₀‖_{C^{1,α}}` and
`|dU|_{g₀} ≥ s₀ / 2` everywhere on `M`. -/
theorem Glue.theorem_1_4
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (κ : M → SurfacePlane) (hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ)
    (hκimm : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) κ x))
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (hG₀ : G₀.PosDef) (a : Fin 2 → ℝ) (ha : a ≠ 0)
    (g₀ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (hg₀ : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x), g₀.inner x v w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x v) ⬝ᵥ
        G₀ *ᵥ WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x w))
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1) {p₀ p₁ : ℝ} (hp₀ : 1 < p₀) (hp₀₁ : p₀ ≤ p₁) :
    let ℓ : M → ℝ := fun x => a ⬝ᵥ WithLp.ofLp (κ x)
    let s₀ : ℝ := Real.sqrt (a ⬝ᵥ G₀⁻¹ *ᵥ a)
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (p : ℝ) (hpI : p ∈ Set.Icc p₀ p₁)
        (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)),
        let δ := atlasMetricHolderDist c 1 α
          (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric).coeff
          (SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric).coeff
        δ < ENNReal.ofReal ε →
        ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
          (hρ : ρ.IsSubordinate (fun i => (c i).source)),
          haveI : Fact (1 ≤ ENNReal.ofReal p) :=
            ⟨(ENNReal.one_lt_ofReal.mpr (lt_of_lt_of_le hp₀ hpI.1)).le⟩
          let A := toSobolevChartFamily c hc horient
          let V := SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal p) A
            ENNReal.ofReal_ne_top
          let T := surfaceBoundaryTraceL c hc horient
            (ENNReal.one_lt_ofReal.mpr (lt_of_lt_of_le hp₀ hpI.1)) ENNReal.ofReal_ne_top
          let bulk := surfaceBulk ENNReal.ofReal_ne_top c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric)
            (fun _ => 1) ρ hρ
          ∃ (z u : V) (U : M → ℝ),
            (∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i]
              ℓ ∘ (c i).coordinates.symm) ∧
            T u = T z ∧ (∀ w : V, T w = T z → bulk u ≤ bulk w) ∧
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 U ∧
            (∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[A.chartMeasure i]
              U ∘ (c i).coordinates.symm) ∧
            atlasHolderNorm c 2 α (fun x => U x - ℓ x) ≤ ENNReal.ofReal C * δ ∧
            ∀ x : M, ∃ v : TangentSpace (𝓡∂ 2) x,
              g₀.inner x v v ≤ 1 ∧ s₀ / 2 ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x v := by
  intro ℓ s₀
  -- exponents and the auxiliary partition
  set α' : ℝ≥0 := ⟨α, hα.le⟩ with hα'def
  have hα'0 : 0 < α' := hα
  have hα'1 : α' < 1 := hα₁
  have hα'c : (α' : ℝ) = α := rfl
  have hI : IsCompact (Icc p₀ p₁) := isCompact_Icc
  have hI₁ : Icc p₀ p₁ ⊆ Ioi 1 := fun p hp => lt_of_lt_of_le hp₀ hp.1
  have hsrc : (⋃ i, (c i).source) = univ := by
    refine eq_univ_of_univ_subset fun x _ => ?_
    have hx : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  obtain ⟨ρ₀, hρ₀⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by rw [hsrc])
  -- the development's strong branch in the reference atlas
  obtain ⟨A₀, hA₀, z₀, ε, K, hε, hK, hA₀read, hRead, hbranch⟩ :=
    exists_surfaceFlatFixedTrace_strongBranch c hc horient (α := α') hα'0 hα'1 hcover
      root hroot ρ₀ hρ₀ κ hκ G₀ hG₀ a ha hκimm hI hI₁
  set g₀d := surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hκimm G₀ hG₀ with hg₀d
  have hℓ : (fun x => innerSL ℝ (WithLp.toLp 2 a) (κ x)) = ℓ := by
    funext x
    show innerSL ℝ (WithLp.toLp 2 a) (κ x) = a ⬝ᵥ WithLp.ofLp (κ x)
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have hRead' : ∀ i (x : (c i).coordinateClosure),
      surfaceJetChartValue c z₀ i x = ℓ ((c i).coordinates.symm x) := fun i x => by
    rw [hRead i x, ← hℓ]
  have hg₀chart (i : ι) (q : SurfacePlane) :
      (SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric).coeff i q =
        g₀d.coeff i q :=
    intrinsicChartPlaneMetric_eq_of_flat κ hκ G₀ g₀ hg₀ (c i) q
  refine ⟨ε / 4, 16 * K, by positivity, by positivity, ?_⟩
  intro p hpI g δ hδ ρ hρ
  have hp1 : 1 < p := hI₁ hpI
  -- the coefficient field of `g` and its distance to the flat one
  have hδtop : δ ≠ ⊤ := ne_top_of_lt hδ
  obtain ⟨Ag, hAg⟩ := exists_metricCoefficient_of_holderDist c hc hα'0 hα'1.le
    (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric)
    (SurfaceMetricInCharts.ofIntrinsic c hc g₀.toContinuousRiemannianMetric)
    (fun i a b => ((contDiffOn_intrinsicChartPlaneMetric_entry_of_C1 g (c i) (hc i) a b).mono
      (c i).coordinateClosure_subset_extendedTarget).differentiableOn one_ne_zero)
    (fun i a b => differentiableOn_intrinsicChartPlaneMetric_entry_of_smooth g₀ (c i) (hc i) a b)
    A₀ (fun i x => (hA₀read i x).trans (hg₀chart i x).symm) hδtop
  have hdist : dist Ag A₀ ≤ 4 * δ.toReal :=
    dist_metricCoefficient_le c hc hα'1.le Ag A₀ _ _ hAg
      (fun i x => (hA₀read i x).trans (hg₀chart i x).symm) hδtop
  have hδε : δ.toReal < ε / 4 := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hδ
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hball : Ag ∈ ball A₀ ε := by rw [mem_ball]; linarith
  have hbr := hbranch p hpI Ag hball
  obtain ⟨z, hzz⟩ := hbr
  have hDist := hzz.1
  have hStrong := hzz.2
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨(ENNReal.one_lt_ofReal.mpr hp1).le⟩
  obtain ⟨u⟩ := nonempty_surfaceFlatFixedTraceSolution_of_strong c hc horient hα'1.le hcover
    root hroot ρ hρ p hp1 hRead' hStrong
  have hlow : ∀ i (x : (c i).coordinateClosure), lengthSq G₀ a / 4 <
      lengthSq ((surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hκimm G₀ hG₀).coeff
        i x) (surfaceJetCovector c z i x) := fun i x => by
    have h := hStrong.2.1 i x
    have hr : (surfaceMetricOfCoefficientJets c α' A₀ hA₀).coeff i x =
        (surfaceMetricInCharts_of_injectiveMfderiv c hc horient κ hκ hκimm G₀ hG₀).coeff i x :=
      hA₀read i x
    rwa [hr] at h
  have hz : ‖z - z₀‖ ≤ K * (4 * δ.toReal) := hDist.trans (mul_le_mul_of_nonneg_left hdist hK.le)
  intro A V T bulk
  exact ⟨u.lift, u.weakSolution, u.value, u.lift_value, u.trace_eq,
    fun w hw => u.bulk_le c hc horient _ hAg w hw, u.contMDiff_two c hc horient hcover,
    u.section_value,
    (u.atlasHolderNorm_sub_le c hc horient (fun i x => (hRead' i x).symm)).trans
      (four_nnnorm_le_ofReal_mul (z - z₀) hδtop hK.le hz),
    u.exists_gradient_floor c hc horient hcover κ hκ hκimm G₀ hG₀ a ha g₀ hg₀ hlow⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_1_4
