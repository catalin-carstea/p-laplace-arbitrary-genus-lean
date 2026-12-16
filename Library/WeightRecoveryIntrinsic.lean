import WeightRecoveryEffective
import SurfaceEffectiveMetricRigidity

/-!
# Theorem 1.3 (`th:weight`), `p ≠ 2`: intrinsic form

The intrinsic statement of the geometric part of Theorem 1.3 for `p ≠ 2`.

* `wr_metricPullback_of_preserves` : an orientation-preserving smooth diffeomorphism `Φ` with
  `PreservesIntrinsicMetric Φ g h` satisfies the chart identity `Jᵀ h(Φ x) J = g(x)`
  (`MetricPullbackInCharts`) for the chart readings `SurfaceMetricInCharts.ofIntrinsic`.
* `eq_id_and_weight_eq_of_preserves_effectiveMetric` : for a smooth intrinsic metric `g`,
  `p ≠ 2`, a smooth boundary-fixing orientation-preserving `Φ` with
  `Φ^* (σ₂^{2/(2-p)} g) = σ₁^{2/(2-p)} g` is the identity and `σ₁ = σ₂`.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] [Fintype ι] in
/-- Chain rule for the inverse charts: `D(coords_j⁻¹) ∘ D(F) = DΦ ∘ D(coords_i⁻¹)`, where
`F = coords_j ∘ Φ ∘ coords_i⁻¹` is the chart reading of `Φ`. -/
theorem wr_inverseChart_chain (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {Φ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ) {i j : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hj : Φ x ∈ (c j).chart.source)
    (hint : x ∈ (𝓡∂ 2).interior M) (hΦint : Φ x ∈ (𝓡∂ 2).interior M) :
    (mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) (c j).coordinates.symm ((c j).coordinates (Φ x))) ∘L
        fderiv ℝ ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm) ((c i).coordinates x) =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x) ∘L
        mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) (c i).coordinates.symm ((c i).coordinates x) := by
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  let z := (c i).coordinates x
  have hzx : (c i).coordinates.symm z = x := (c i).chart.extend_left_inv hx
  have hFz : F z = (c j).coordinates (Φ x) := by
    simp only [F, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hx]
  have hFd : DifferentiableAt ℝ F z :=
    chartReading_differentiableAt hΦ (hc i) (hc j) hx hj hint
  have hBd : MDifferentiableAt (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) (c j).coordinates.symm (F z) := by
    rw [hFz]; exact mdifferentiableAt_surfaceInverseChart (c j) (hc j) hj hΦint
  have hAd : MDifferentiableAt (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) (c i).coordinates.symm z :=
    mdifferentiableAt_surfaceInverseChart (c i) (hc i) hx hint
  have hΦd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) Φ ((c i).coordinates.symm z) := by
    rw [hzx]; exact (hΦ x).mdifferentiableAt (by simp)
  have hev : (c j).coordinates.symm ∘ F =ᶠ[𝓝 z] Φ ∘ (c i).coordinates.symm := by
    have hcont : ContinuousAt (Φ ∘ (c i).coordinates.symm) z :=
      (hΦ.continuous.continuousAt).comp ((c i).chart.continuousAt_extend_symm hx)
    have hval : (Φ ∘ (c i).coordinates.symm) z = Φ x := by
      simp only [Function.comp_apply]; rw [hzx]
    have hnhds : (c j).chart.source ∈ 𝓝 ((Φ ∘ (c i).coordinates.symm) z) := by
      rw [hval]; exact (c j).chart.open_source.mem_nhds hj
    filter_upwards [hcont.preimage_mem_nhds hnhds] with w hw
    simp only [F, Function.comp_apply]
    exact (c j).chart.extend_left_inv (I := 𝓡∂ 2) hw
  have h1 := mfderiv_comp z hBd hFd.mdifferentiableAt
  have h2 := mfderiv_comp z hΦd hAd
  rw [hev.mfderiv_eq, h2, mfderiv_eq_fderiv] at h1
  rw [hzx] at h1
  rw [← hFz]
  exact h1.symm

set_option backward.isDefEq.respectTransparency false in
omit [Fintype ι] in
/-- An orientation-preserving isometry `Φ^* h = g` of intrinsic metrics gives the chart
identity `Jᵀ h(Φ x) J = g(x)` of their chart readings. -/
theorem wr_metricPullback_of_preserves (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (gM gN : IntrinsicMetric M)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph gM gN)
    (hor : SurfaceOrientationPreserving c Φ) :
    MetricPullbackInCharts c Φ (SurfaceMetricInCharts.ofIntrinsic c hc gM)
      (SurfaceMetricInCharts.ofIntrinsic c hc gN) := by
  intro i j x hx hj hint
  refine ⟨hor i j x hx hj hint, ?_⟩
  have hxs := (c i).source_subset hx
  have hjs := (c j).source_subset hj
  have hΦint : Φ x ∈ (𝓡∂ 2).interior M := by
    have hI : Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M = (𝓡∂ 2).interior M :=
      Φ.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
    change x ∈ Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M
    rw [hI]; exact hint
  have hΦ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  change (surfaceMapJacobian c Φ i j x)ᵀ * intrinsicChartPlaneMetric gN (c j)
      ((c j).coordinates (Φ x)) * surfaceMapJacobian c Φ i j x =
    intrinsicChartPlaneMetric gM (c i) ((c i).coordinates x)
  rw [intrinsicChartPlaneMetric_toMatrix gN (c j) (hc j) hjs hΦint,
    intrinsicChartPlaneMetric_toMatrix gM (c i) (hc i) hxs hint]
  have hchain := wr_inverseChart_chain hc hΦ1 hxs hjs hint hΦint
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let B := (mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) (c j).coordinates.symm
    ((c j).coordinates (Φ x))).toLinearMap
  let A := (mfderiv (𝓘(ℝ, SurfacePlane)) (𝓡∂ 2) (c i).coordinates.symm
    ((c i).coordinates x)).toLinearMap
  let D := (fderiv ℝ ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm)
    ((c i).coordinates x)).toLinearMap
  have h := LinearMap.toMatrix₂_compl₁₂ b b b b ((gN.inner (Φ x)).toBilinForm.comp B B) D D
  change (LinearMap.toMatrix b b D)ᵀ *
      LinearMap.toMatrix₂ b b ((gN.inner (Φ x)).toBilinForm.comp B B) * LinearMap.toMatrix b b D =
    LinearMap.toMatrix₂ b b ((gM.inner x).toBilinForm.comp A A)
  rw [← h]
  congr 1
  apply LinearMap.ext₂
  intro v w
  change gN.inner (Φ x) (B (D v)) (B (D w)) = gM.inner x (A v) (A w)
  have hv' : B (D v) = (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x) (A v) :=
    congrArg (fun L : SurfacePlane →L[ℝ] TangentSpace (𝓡∂ 2) (Φ x) => L v) hchain
  have hw' : B (D w) = (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x) (A w) :=
    congrArg (fun L : SurfacePlane →L[ℝ] TangentSpace (𝓡∂ 2) (Φ x) => L w) hchain
  have hh := hiso x (A v) (A w)
  rw [Diffeomorph.coe_toHomeomorph] at hh
  rw [hv', hw']
  exact hh

omit [Fintype ι] in
/-- **Theorem 1.3, `p ≠ 2`, geometric part, intrinsic form (unconditional).** On a compact
connected bordered surface with nonempty boundary, let `g` be an intrinsic metric with smooth
chart readings, `p ≠ 2` and `σ₁, σ₂` continuous positive weights. A smooth boundary-fixing
orientation-preserving diffeomorphism `Φ` with `Φ^* (σ₂^{2/(2-p)} g) = σ₁^{2/(2-p)} g` is the
identity, and `σ₁ = σ₂`. -/
theorem eq_id_and_weight_eq_of_preserves_effectiveMetric [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : IntrinsicMetric M) (hg : (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth)
    {p : ℝ} (hp : p ≠ 2)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hor : SurfaceOrientationPreserving c Φ)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ : M → M) = id ∧ σ₁ = σ₂ := by
  have h := wr_metricPullback_of_preserves hc Φ _ _ hiso hor
  rw [ofIntrinsic_effectiveMetric, ofIntrinsic_effectiveMetric] at h
  exact eq_id_and_weight_eq_of_effectiveMetricPullback hc horient hcover hbd _ hg hp σ₁ σ₂
    hσ₁ hσ₂ hσ₁pos hσ₂pos Φ hfix h

end PLaplaceGenus

#print axioms PLaplaceGenus.wr_inverseChart_chain
#print axioms PLaplaceGenus.wr_metricPullback_of_preserves
#print axioms PLaplaceGenus.eq_id_and_weight_eq_of_preserves_effectiveMetric
