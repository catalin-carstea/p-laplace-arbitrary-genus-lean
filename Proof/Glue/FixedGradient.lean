import Proof.Glue.FixedNorms
import SurfaceFlatImmersionRank
import SurfaceFlatTraceSolutionRegularity
import WolffSurfaceSobolevManifoldC1

/-!
# Theorem 1.4 glue: chart readings, regularity and the gradient floor

* `contMDiff_of_contDiffOn_coordinateClosure`: chart readings of class `C^n` on the closed cores
  of a covering family give a `C^n` function on the surface.
* `surfaceChartCovector_eq_fderivWithin_of_contDiffOn`: for a `C²` function the intrinsic chart
  covector is its one-sided derivative within the closed core.
* `ofLp_mfderiv_inverseChart`: the developing Jacobian of an immersion is its chart differential.
* `intrinsicChartPlaneMetric_eq_of_flat`: the chart coefficients of `κ^* G₀` are `Jᵀ G₀ J`.
* `exists_unit_tangent_of_lengthSq`: the dual-norm bound in chart coefficients gives a
  `g₀`-unit tangent vector on which `dU` is at least the bound.
-/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix Metric
open scoped Manifold ContDiff ENNReal Topology NNReal

set_option autoImplicit false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-! ## Chart neighbourhoods and the chart criterion -/

theorem RelativelyCompactSurfaceChart.ball_inter_range_subset_coordinateClosure [T2Space M]
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) :
    ball c.center.val c.radius ∩ range (𝓡∂ 2) ⊆ c.coordinateClosure := by
  rw [c.coordinateClosure_eq_closure_domain hc]
  let K := closedBall c.center.val c.radius ∩ range (𝓡∂ 2)
  have hKi : interior K = (c.domain : Set _) := by
    dsimp only [K]
    rw [interior_inter, interior_closedBall _ c.radius_pos.ne',
      interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hKconv : Convex ℝ K := (convex_closedBall _ _).inter (𝓡∂ 2).convex_range
  have hKcl : K ⊆ closure (c.domain : Set _) := by
    have hne : (interior K).Nonempty := hKi ▸ c.domain_nonempty
    rw [← hKi, hKconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  exact fun z hz => hKcl ⟨ball_subset_closedBall hz.1, hz.2⟩

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem RelativelyCompactSurfaceChart.coordinates_mem_ball_of_mem_innerSource
    (c : RelativelyCompactSurfaceChart M) {x : M} (hx : x ∈ c.innerSource) :
    c.coordinates x ∈ ball c.center.val c.radius := by
  have h := (c.mem_innerSource_iff.mp hx).2
  have h' : dist (c.coordinates x) c.center.val < c.radius / 2 := h
  exact lt_of_lt_of_le h' (half_le_self c.radius_pos.le)

theorem RelativelyCompactSurfaceChart.coordinateClosure_mem_nhdsWithin [T2Space M]
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ c.innerSource) :
    c.coordinateClosure ∈ 𝓝[range (𝓡∂ 2)] (c.coordinates x) :=
  mem_nhdsWithin.2 ⟨ball c.center.val c.radius, isOpen_ball,
    c.coordinates_mem_ball_of_mem_innerSource hx,
    fun _ hz => c.ball_inter_range_subset_coordinateClosure hc hz⟩

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem RelativelyCompactSurfaceChart.coordinates_mem_coordinateClosure
    (c : RelativelyCompactSurfaceChart M) {x : M} (hx : x ∈ c.source) :
    c.coordinates x ∈ c.coordinateClosure :=
  ⟨x, subset_closure hx, rfl⟩

/-- **Chart criterion.** If the readings of `f` in a covering family are `C^n` on the closed
cores (`n ≤ ∞` finite), then `f` is `C^n` on the bordered surface. -/
theorem contMDiff_of_contDiffOn_coordinateClosure [T2Space M] {ι : Type}
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) {n : ℕ} {f : M → ℝ}
    (h : ∀ i, ContDiffOn ℝ n (f ∘ (c i).coordinates.symm) (c i).coordinateClosure) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) n f := by
  intro x
  have hx : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hsrc : x ∈ (c i).chart.source := ((c i).mem_innerSource_iff.mp hi).1
  have hmax : (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) (n : WithTop ℕ∞) M :=
    IsManifold.subset_maximalAtlas (hc i)
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    hmax hsrc, contMDiffWithinAt_iff_contDiffWithinAt]
  simp only [preimage_univ, univ_inter]
  exact ((h i) _ ((c i).coordinates_mem_coordinateClosure
    ((c i).innerSource_subset_source hi))).mono_of_mem_nhdsWithin
    ((c i).coordinateClosure_mem_nhdsWithin (hc i) hi)

/-! ## Chart covectors -/

/-- For a `C²` surface function with `C¹` closed-core reading, the intrinsic chart covector is
the one-sided derivative of the reading within the closed core. -/
theorem surfaceChartCovector_eq_fderivWithin_of_contDiffOn [T2Space M]
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f)
    (hF : ContDiffOn ℝ 1 (f ∘ c.coordinates.symm) c.coordinateClosure)
    {q : SurfacePlane} (hq : q ∈ c.coordinateClosure) :
    surfaceChartCovector f c q = fun l => fderivWithin ℝ (f ∘ c.coordinates.symm)
      c.coordinateClosure q (EuclideanSpace.basisFun (Fin 2) ℝ l) := by
  have hK := c.coordinateClosure_eq_closure_domain hc
  have hKi := c.interior_coordinateClosure_eq_domain hc
  have hKu : UniqueDiffOn ℝ c.coordinateClosure :=
    uniqueDiffOn_convex (hK ▸ c.convex_domain.closure) (hKi ▸ c.domain_nonempty)
  have h1 := Wolff.surfaceChartCovector_continuousOn_one f hf c hc
  have h2 : ContinuousOn (fun q => fun l => fderivWithin ℝ (f ∘ c.coordinates.symm)
      c.coordinateClosure q (EuclideanSpace.basisFun (Fin 2) ℝ l)) c.coordinateClosure :=
    continuousOn_pi.2 fun l =>
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ l)).continuous.comp_continuousOn
        (hF.continuousOn_fderivWithin hKu le_rfl)
  have heq : EqOn (surfaceChartCovector f c) (fun q => fun l => fderivWithin ℝ
      (f ∘ c.coordinates.symm) c.coordinateClosure q (EuclideanSpace.basisFun (Fin 2) ℝ l))
      (c.domain : Set SurfacePlane) := by
    intro q hq
    have hn : c.coordinateClosure ∈ 𝓝 q :=
      mem_of_superset (c.domain.isOpen.mem_nhds hq) (c.domain_subset_coordinateClosure hc)
    funext l
    show surfaceChartDifferential f c q (EuclideanSpace.basisFun (Fin 2) ℝ l) =
      fderivWithin ℝ (f ∘ c.coordinates.symm) c.coordinateClosure q
        (EuclideanSpace.basisFun (Fin 2) ℝ l)
    rw [fderivWithin_of_mem_nhds hn,
      Wolff.fderiv_coordinateWeight_eq_surfaceChartDifferential_one c hc hf hq]
  exact heq.of_subset_closure h1 h2 (c.domain_subset_coordinateClosure hc) hK.le hq

/-- A real linear form on the plane is the dot product with its values on the basis. -/
theorem clm_apply_eq_dotProduct (L : SurfacePlane →L[ℝ] ℝ) (w : SurfacePlane) :
    L w = (fun l => L (EuclideanSpace.basisFun (Fin 2) ℝ l)) ⬝ᵥ WithLp.ofLp w := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.sum_repr w]
  simp [dotProduct, mul_comm]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The developing Jacobian of `κ` in the chart `c` is the matrix of the chart differential of
`κ`. -/
theorem ofLp_mfderiv_inverseChart (κ : M → SurfacePlane) (hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ)
    (c : RelativelyCompactSurfaceChart M) (q w : SurfacePlane) :
    WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ (c.chart.symm ((𝓡∂ 2).symm q))
        (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm q) w)) =
      surfaceDevelopingJacobian κ c q *ᵥ WithLp.ofLp w := by
  funext k
  let x := c.chart.symm ((𝓡∂ 2).symm q)
  let pr : SurfacePlane →L[ℝ] ℝ := EuclideanSpace.proj k
  have hderiv := mfderiv_comp x pr.differentiableAt.mdifferentiableAt
    ((hκ x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, pr.fderiv] at hderiv
  have hSCD : surfaceChartDifferential (fun x => κ x k) c q w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm q) w)) k := by
    unfold surfaceChartDifferential
    change (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (pr ∘ κ) x).comp (intrinsicInverseChartDeriv c _) w = _
    rw [hderiv]
    rfl
  rw [← hSCD, clm_apply_eq_dotProduct]
  rfl

theorem flat_quadratic_identity (J G : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) :
    (J *ᵥ a) ⬝ᵥ (G *ᵥ (J *ᵥ b)) = a ⬝ᵥ ((Jᵀ * G * J) *ᵥ b) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a Jᵀ,
    Matrix.vecMul_transpose]

/-- The chart coefficients of the pulled back flat metric `g₀ = κ^* G₀` are `Jᵀ G₀ J`. -/
theorem intrinsicChartPlaneMetric_eq_of_flat (κ : M → SurfacePlane)
    (hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ) (G₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (hg₀ : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x), g₀.inner x v w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x v) ⬝ᵥ
        G₀ *ᵥ WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x w))
    (c : RelativelyCompactSurfaceChart M) (q : SurfacePlane) :
    intrinsicChartPlaneMetric g₀.toContinuousRiemannianMetric c q =
      (surfaceDevelopingJacobian κ c q)ᵀ * G₀ * surfaceDevelopingJacobian κ c q := by
  ext k l
  change g₀.inner _ _ _ = _
  rw [hg₀, ofLp_mfderiv_inverseChart κ hκ c q, ofLp_mfderiv_inverseChart κ hκ c q,
    flat_quadratic_identity]
  simp

/-- **Unit tangent vector from the dual-norm bound.** If `s` is at most the `G`-dual length of
the chart covector of `U`, where `G = Jᵀ G₀ J` is the chart reading of `g₀ = κ^* G₀`, then some
tangent vector of `g₀`-length at most one is mapped by `dU` to at least `s`. -/
theorem exists_unit_tangent_of_lengthSq (κ : M → SurfacePlane)
    (hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ) (G₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (g₀ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (hg₀ : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x), g₀.inner x v w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x v) ⬝ᵥ
        G₀ *ᵥ WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x w))
    (U : M → ℝ) (c : RelativelyCompactSurfaceChart M) (q : SurfacePlane) {s : ℝ}
    (hG : ((surfaceDevelopingJacobian κ c q)ᵀ * G₀ * surfaceDevelopingJacobian κ c q).det ≠ 0)
    (hs : s ≤ Real.sqrt (lengthSq ((surfaceDevelopingJacobian κ c q)ᵀ * G₀ *
      surfaceDevelopingJacobian κ c q) (surfaceChartCovector U c q))) :
    ∃ v : TangentSpace (𝓡∂ 2) (c.chart.symm ((𝓡∂ 2).symm q)),
      g₀.inner _ v v ≤ 1 ∧ s ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U (c.chart.symm ((𝓡∂ 2).symm q)) v := by
  set J := surfaceDevelopingJacobian κ c q
  set G := Jᵀ * G₀ * J with hGdef
  set ξ := surfaceChartCovector U c q
  set L := lengthSq G ξ with hLdef
  have hdU (w : SurfacePlane) : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U (c.chart.symm ((𝓡∂ 2).symm q))
      (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm q) w) = ξ ⬝ᵥ WithLp.ofLp w :=
    clm_apply_eq_dotProduct (surfaceChartDifferential U c q) w
  have hg (w : SurfacePlane) : g₀.inner _ (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm q) w)
      (intrinsicInverseChartDeriv c ((𝓡∂ 2).symm q) w) = WithLp.ofLp w ⬝ᵥ (G *ᵥ WithLp.ofLp w) := by
    rw [hg₀, ofLp_mfderiv_inverseChart κ hκ c q, flat_quadratic_identity]
  by_cases hL : L ≤ 0
  · refine ⟨0, ?_, ?_⟩
    · simp
    · rw [map_zero]
      rw [Real.sqrt_eq_zero'.mpr hL] at hs
      exact hs
  · have hL' : 0 < L := lt_of_not_ge hL
    set r := Real.sqrt L with hrdef
    have hr : 0 < r := Real.sqrt_pos.mpr hL'
    have hr2 : r * r = L := Real.mul_self_sqrt hL'.le
    set u : Fin 2 → ℝ := G⁻¹ *ᵥ ξ with hudef
    have hGu : G *ᵥ u = ξ := by
      rw [hudef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),
        Matrix.one_mulVec]
    have huξ : u ⬝ᵥ ξ = L := by rw [dotProduct_comm]; rfl
    have hξu : ξ ⬝ᵥ u = L := rfl
    refine ⟨intrinsicInverseChartDeriv c ((𝓡∂ 2).symm q) (WithLp.toLp 2 (r⁻¹ • u)), ?_, ?_⟩
    · rw [hg, WithLp.ofLp_toLp, Matrix.mulVec_smul, hGu, smul_dotProduct, dotProduct_smul, huξ,
        smul_eq_mul, smul_eq_mul, ← hr2]
      field_simp
      rfl
    · rw [hdU, WithLp.ofLp_toLp, dotProduct_smul, hξu, smul_eq_mul, ← hr2]
      refine hs.trans (le_of_eq ?_)
      field_simp

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiff_of_contDiffOn_coordinateClosure
#print axioms PLaplaceGenus.surfaceChartCovector_eq_fderivWithin_of_contDiffOn
#print axioms PLaplaceGenus.intrinsicChartPlaneMetric_eq_of_flat
#print axioms PLaplaceGenus.exists_unit_tangent_of_lengthSq
