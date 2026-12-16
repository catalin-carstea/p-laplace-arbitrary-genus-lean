import SurfaceIntrinsicMetric
import SmoothSurfaceMetricExistence
import Mathlib.Topology.PartitionOfUnity

/-!
# Realizing a chart metric as an intrinsic metric

A coordinate-compatible chart metric `g : SurfaceMetricInCharts c` on a covering family of
trimmed atlas charts is the chart reading of a continuous intrinsic Riemannian metric.

The intrinsic metric is glued with a continuous partition of unity `ρ` subordinate to the chart
sources: `G_x(v, w) = ∑ᵢ ρᵢ(x) · (Dκᵢ v)ᵀ gᵢ(κᵢ x) (Dκᵢ w)`, `κᵢ` the extended chart. At an
interior point every term with `ρᵢ(x) ≠ 0` reads, in any chart `c j`, as `gⱼ` by the transition
law of `g`, so the reading of `G` agrees with `g` on every chart domain and, by continuity, on
every closed chart core. No compatibility at boundary points is required.
-/

noncomputable section

open Set Bundle Matrix Filter Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-- The bilinear form of a `2 × 2` matrix on the Euclidean plane. -/
def realizeMatBil (A : Mat₂) : SurfacePlane →L[ℝ] SurfacePlane →L[ℝ] ℝ :=
  ∑ k : Fin 2, ∑ l : Fin 2, A k l •
    (EuclideanSpace.proj k : SurfacePlane →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj l : SurfacePlane →L[ℝ] ℝ)

theorem realizeMatBil_apply (A : Mat₂) (v w : SurfacePlane) :
    realizeMatBil A v w = ∑ k : Fin 2, ∑ l : Fin 2, A k l * (v k * w l) := by
  simp [realizeMatBil]

theorem realizeMatBil_continuousOn {X : Type*} [TopologicalSpace X] {f : X → Mat₂} {s : Set X}
    (hf : ContinuousOn f s) : ContinuousOn (fun x => realizeMatBil (f x)) s := by
  refine continuousOn_clm_apply.2 fun v => continuousOn_clm_apply.2 fun w => ?_
  simp only [realizeMatBil_apply]
  have he : ∀ k l : Fin 2, ContinuousOn (fun x => f x k l) s := fun k l =>
    (continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hf)
  fun_prop

/-- The basis read of a pulled-back matrix form is the congruent matrix. -/
theorem realizeMatBil_comp_basis (A : Mat₂) (L : SurfacePlane →L[ℝ] SurfacePlane) (k l : Fin 2) :
    realizeMatBil A (L (EuclideanSpace.basisFun (Fin 2) ℝ k))
        (L (EuclideanSpace.basisFun (Fin 2) ℝ l)) =
      ((euclideanJacobian L)ᵀ * A * euclideanJacobian L) k l := by
  rw [realizeMatBil_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, euclideanJacobian_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Pull a bilinear form back along a linear map. -/
def realizePull {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    (Q : SurfacePlane →L[ℝ] SurfacePlane →L[ℝ] ℝ) (C : X →L[ℝ] SurfacePlane) :
    X →L[ℝ] X →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ C).comp (Q.comp C)

theorem realizePull_apply {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    (Q : SurfacePlane →L[ℝ] SurfacePlane →L[ℝ] ℝ) (C : X →L[ℝ] SurfacePlane) (v w : X) :
    realizePull Q C v w = Q (C v) (C w) := rfl

theorem realizeMatBil_symm {A : Mat₂} (hA : A.IsHermitian) (v w : SurfacePlane) :
    realizeMatBil A v w = realizeMatBil A w v := by
  rw [realizeMatBil_apply, realizeMatBil_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have h : A l k = A k l := by simpa using hA.apply k l
  rw [h]
  ring

theorem realizeMatBil_pos {A : Mat₂} (hA : A.PosDef) {v : SurfacePlane} (hv : v ≠ 0) :
    0 < realizeMatBil A v v := by
  have hv' : (WithLp.ofLp v : Fin 2 → ℝ) ≠ 0 := by
    intro h
    exact hv (by simpa using congrArg (WithLp.toLp 2) h)
  have h := hA.dotProduct_mulVec_pos hv'
  rw [realizeMatBil_apply]
  convert h using 1
  simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A positive definite continuous bilinear form on the plane has a bounded unit sublevel set. -/
theorem realize_isVonNBounded {B : SurfacePlane →L[ℝ] SurfacePlane →L[ℝ] ℝ}
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : Bornology.IsVonNBounded ℝ {v : SurfacePlane | B v v < 1} := by
  rw [NormedSpace.isVonNBounded_iff]
  have hK : IsCompact (Metric.sphere (0 : SurfacePlane) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : SurfacePlane) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hcont : Continuous fun v : SurfacePlane => B v v := by fun_prop
  obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
  have hv₀ne : v₀ ≠ 0 := by
    intro h
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv₀
    exact zero_ne_one hv₀
  set lam := B v₀ v₀ with hlam
  have hlampos : 0 < lam := hB v₀ hv₀ne
  have hlow : ∀ v : SurfacePlane, lam * ‖v‖ ^ 2 ≤ B v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : SurfacePlane) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 : lam ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hu
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : B v v = ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) := by
        field_simp
      rw [h2]
      exact mul_comm lam _ ▸ mul_le_mul_of_nonneg_left h1 (by positivity)
  refine (Metric.isBounded_ball (x := (0 : SurfacePlane)) (r := Real.sqrt (1 / lam) + 1)).subset ?_
  intro v hv
  rw [mem_ball_zero_iff]
  have hv' : lam * ‖v‖ ^ 2 < 1 := lt_of_le_of_lt (hlow v) hv
  have hsq : ‖v‖ ^ 2 < 1 / lam := by rw [lt_div_iff₀ hlampos]; linarith
  have : ‖v‖ < Real.sqrt (1 / lam) := by
    rw [show ‖v‖ = Real.sqrt (‖v‖ ^ 2) from (Real.sqrt_sq (norm_nonneg v)).symm]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  linarith

section Manifold

local notation "HS" => (𝓡∂ 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold HS ∞ M]

/-- The derivative of the extended chart. -/
def realizeChartDeriv (c : RelativelyCompactSurfaceChart M) (x : M) :
    TangentSpace HS x →L[ℝ] SurfacePlane :=
  mfderiv HS 𝓘(ℝ, SurfacePlane) c.coordinates x

theorem realize_contMDiffAt_coordinates (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ c.chart.source) :
    ContMDiffAt HS 𝓘(ℝ, SurfacePlane) ∞ c.coordinates x :=
  c.chart.contMDiffAt_extend (I := HS) (n := ∞) (IsManifold.subset_maximalAtlas hc) hx

set_option backward.isDefEq.respectTransparency false in
theorem realizeChartDeriv_injective (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ c.chart.source) :
    Function.Injective (realizeChartDeriv c x) := by
  have hI := ((HS).contMDiff (n := ∞) (c.chart x)).mdifferentiableAt
    (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hch : MDifferentiableAt HS HS c.chart x :=
    (mdifferentiable_of_mem_atlas hc).mdifferentiableAt hx
  have hcomp := mfderiv_comp x hI hch
  have hco : (c.coordinates : M → SurfacePlane) = HS ∘ c.chart := by
    simp only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_coe]
  have h : realizeChartDeriv c x = mfderiv HS HS c.chart x := by
    rw [realizeChartDeriv, hco, hcomp, mfderiv_surfaceModel]
    rfl
  rw [h]
  exact (mdifferentiable_of_mem_atlas hc).mfderiv_injective hx

variable {ι : Type*} [Fintype ι] {c : ι → RelativelyCompactSurfaceChart M}

/-- The chart-`i` term `(Dκᵢ v)ᵀ gᵢ(κᵢ x) (Dκᵢ w)` of the glued metric. -/
def realizeChartForm (d : RelativelyCompactSurfaceChart M) (G : SurfacePlane → Mat₂) (x : M) :
    TangentSpace HS x →L[ℝ] TangentSpace HS x →L[ℝ] ℝ :=
  realizePull (realizeMatBil (G (d.coordinates x))) (realizeChartDeriv d x)

/-- The glued fibre form `∑ᵢ ρᵢ(x) (Dκᵢ v)ᵀ gᵢ(κᵢ x) (Dκᵢ w)`. -/
def realizeInner (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ) (x : M) :
    TangentSpace HS x →L[ℝ] TangentSpace HS x →L[ℝ] ℝ :=
  ∑ i, ρ i x • realizeChartForm (c i) (g.coeff i) x

omit [IsManifold HS ∞ M] in
theorem realizeInner_apply (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ) (x : M)
    (v w : TangentSpace HS x) :
    realizeInner g ρ x v w = ∑ i, ρ i x *
      realizeMatBil (g.coeff i ((c i).coordinates x)) (realizeChartDeriv (c i) x v)
        (realizeChartDeriv (c i) x w) := by
  simp [realizeInner, realizeChartForm, realizePull_apply]

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M] [Fintype ι] in
theorem realize_coordinates_mem_closure {i : ι} {x : M}
    (hx : x ∈ (c i).source) : ((c i).coordinates x) ∈ (c i).coordinateClosure :=
  ⟨x, subset_closure hx, rfl⟩

omit [Fintype ι] [IsManifold HS ∞ M] in
theorem realizeInner_nonneg (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) (x : M) (i : ι) (v : TangentSpace HS x) :
    0 ≤ ρ i x * realizeMatBil (g.coeff i ((c i).coordinates x)) (realizeChartDeriv (c i) x v)
        (realizeChartDeriv (c i) x v) := by
  by_cases h : ρ i x = 0
  · simp [h]
  have hx : x ∈ (c i).source := hρ i (subset_tsupport _ h)
  refine mul_nonneg (ρ.nonneg i x) ?_
  by_cases hv : realizeChartDeriv (c i) x v = 0
  · rw [hv]; simp
  · exact (realizeMatBil_pos (g.posDef i _ (realize_coordinates_mem_closure hx)) hv).le

theorem realizeInner_pos (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) (x : M) (v : TangentSpace HS x) (hv : v ≠ 0) :
    0 < realizeInner g ρ x v v := by
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ x)
  have hx : x ∈ (c i).source := hρ i (subset_tsupport _ hi.ne')
  rw [realizeInner_apply]
  refine Finset.sum_pos' (fun j _ => realizeInner_nonneg g ρ hρ x j v)
    ⟨i, Finset.mem_univ _, mul_pos hi ?_⟩
  refine realizeMatBil_pos (g.posDef i _ (realize_coordinates_mem_closure hx)) ?_
  intro h0
  exact hv (realizeChartDeriv_injective (c i) (hc i) ((c i).source_subset hx)
    (h0.trans (map_zero _).symm))

omit [IsManifold HS ∞ M] in
theorem realizeInner_symm (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) (x : M) (v w : TangentSpace HS x) :
    realizeInner g ρ x v w = realizeInner g ρ x w v := by
  rw [realizeInner_apply, realizeInner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ρ i x = 0
  · simp [h]
  have hx : x ∈ (c i).source := hρ i (subset_tsupport _ h)
  rw [realizeMatBil_symm (g.posDef i _ (realize_coordinates_mem_closure hx)).1]

set_option backward.isDefEq.respectTransparency false in
theorem realizeInner_continuous (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) :
    Continuous (fun x : M => TotalSpace.mk' (SurfacePlane →L[ℝ] SurfacePlane →L[ℝ] ℝ) x
      (realizeInner g ρ x)) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  have hb₀ : b₀ ∈ (trivializationAt SurfacePlane (TangentSpace HS : M → Type _) b₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' b₀
  let K : ι → M → SurfacePlane →L[ℝ] SurfacePlane := fun i =>
    inTangentCoordinates HS 𝓘(ℝ, SurfacePlane) id (c i).coordinates
      (fun y => mfderiv HS 𝓘(ℝ, SurfacePlane) (c i).coordinates y) b₀
  have hK : ∀ i x, x ∈ (trivializationAt SurfacePlane (TangentSpace HS : M → Type _) b₀).baseSet →
      ∀ u, K i x u = realizeChartDeriv (c i) x
        ((trivializationAt SurfacePlane (TangentSpace HS : M → Type _) b₀).symm x u) := by
    intro i x hx u
    simp [K, inTangentCoordinates, ContinuousLinearMap.inCoordinates, realizeChartDeriv,
      Trivialization.symmL_apply _ hx]
    rfl
  have hev : ∀ᶠ x in 𝓝 b₀, ∀ u w,
      ContinuousLinearMap.inCoordinates SurfacePlane (TangentSpace HS : M → Type _) (SurfacePlane →L[ℝ] ℝ)
        (fun x => TangentSpace HS x →L[ℝ] ℝ) b₀ x b₀ x (realizeInner g ρ x) u w =
      ∑ i, ρ i x * realizeMatBil (g.coeff i ((c i).coordinates x)) (K i x u) (K i x w) := by
    filter_upwards [(trivializationAt SurfacePlane (TangentSpace HS : M → Type _) b₀).open_baseSet.mem_nhds
      hb₀] with x hx u w
    rw [inCoordinates_apply_eq₂ hx hx (by simp)]
    simp only [realizeInner_apply, hK _ x hx]
    simp
  refine continuousAt_clm_apply.2 fun u => continuousAt_clm_apply.2 fun w => ?_
  refine ContinuousAt.congr ?_ (hev.mono fun x hx => (hx u w).symm)
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : b₀ ∈ tsupport (ρ i)
  · have hsrc : b₀ ∈ (c i).source := hρ i hi
    have hQ : ContinuousAt (fun x => g.coeff i ((c i).coordinates x)) b₀ :=
      ((g.continuousOn i).comp ((c i).chart.continuousOn_extend.mono
        (by simpa only [OpenPartialHomeomorph.extend_source] using (c i).source_subset))
        (fun x hx => realize_coordinates_mem_closure hx)).continuousAt
        ((c i).isOpen_source.mem_nhds hsrc)
    have hKc : ContinuousAt (K i) b₀ :=
      ((realize_contMDiffAt_coordinates (c i) (hc i) ((c i).source_subset hsrc)).mfderiv_const
        (m := 0) (by simp)).continuousAt
    have hKu : ∀ v : SurfacePlane, ∀ k : Fin 2, ContinuousAt (fun x => K i x v k) b₀ :=
      fun v k => (PiLp.continuous_apply 2 _ k).continuousAt.comp
        (hKc.clm_apply continuousAt_const)
    have he : ∀ k l : Fin 2, ContinuousAt (fun x => g.coeff i ((c i).coordinates x) k l) b₀ :=
      fun k l => (continuous_apply l).continuousAt.comp ((continuous_apply k).continuousAt.comp hQ)
    simp only [realizeMatBil_apply]
    have hρc : ContinuousAt (fun x => ρ i x) b₀ := (ρ i).continuous.continuousAt
    change ContinuousAt _ b₀
    fun_prop
  · have h0 : ρ i =ᶠ[𝓝 b₀] 0 := notMem_tsupport_iff_eventuallyEq.1 hi
    refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
    filter_upwards [h0] with x hx
    have hx' : ρ i x = 0 := hx
    rw [hx', zero_mul]

/-- **The realized intrinsic metric** of a chart metric, glued with a partition of unity
subordinate to the chart sources. -/
def realizeMetric (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) : IntrinsicMetric M where
  inner := realizeInner g ρ
  symm := realizeInner_symm g ρ hρ
  pos := realizeInner_pos hc g ρ hρ
  isVonNBounded x := realize_isVonNBounded (realizeInner_pos hc g ρ hρ x)
  continuous := realizeInner_continuous hc g ρ hρ

omit [Fintype ι] in
theorem realize_target_mem_nhds (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {p : M} (hsrc : p ∈ d.chart.source)
    (hint : p ∈ (HS).interior M) : d.coordinates.target ∈ 𝓝 (d.coordinates p) := by
  have ht : d.coordinates p ∈ d.coordinates.target :=
    d.coordinates.map_source (by simpa [RelativelyCompactSurfaceChart.coordinates] using hsrc)
  have hi : d.coordinates p ∈ interior (range (HS)) :=
    d.chart.interior_extend_target_subset_interior_range
      (((HS).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) hd hsrc).mp hint)
  rw [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_target]
  exact Filter.inter_mem ((d.chart.open_target.preimage (HS).continuous_symm).mem_nhds
    ((d.chart.extend_target (I := HS) ▸ ht).1)) (mem_interior_iff_mem_nhds.mp hi)

omit [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
theorem realizeChartDeriv_comp_inverse (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {p : M} (hsrc : p ∈ d.chart.source)
    (hint : p ∈ (HS).interior M) :
    (realizeChartDeriv d p).comp
        (mfderiv 𝓘(ℝ, SurfacePlane) HS d.coordinates.symm (d.coordinates p)) =
      ContinuousLinearMap.id ℝ SurfacePlane := by
  have hp' : p ∈ d.coordinates.source := by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
      using hsrc
  have hS := mdifferentiableAt_surfaceInverseChart d hd hsrc hint
  have hD : MDifferentiableAt HS 𝓘(ℝ, SurfacePlane) d.coordinates
      (d.coordinates.symm (d.coordinates p)) := by
    rw [d.coordinates.left_inv hp']
    exact (realize_contMDiffAt_coordinates d hd hsrc).mdifferentiableAt (by decide)
  have h := mfderiv_comp (d.coordinates p) hD hS
  have heq : (d.coordinates ∘ d.coordinates.symm) =ᶠ[𝓝 (d.coordinates p)] id := by
    filter_upwards [realize_target_mem_nhds d hd hsrc hint] with y hy
    exact d.coordinates.right_inv hy
  rw [heq.mfderiv_eq, mfderiv_id, d.coordinates.left_inv hp'] at h
  exact h.symm

omit [Fintype ι] in
set_option backward.isDefEq.respectTransparency false in
theorem realizeChartDeriv_comp_change (d e : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) (he : e.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hp : p ∈ (d.source ∩ e.source) ∩ (HS).interior M) :
    (realizeChartDeriv e p).comp
        (mfderiv 𝓘(ℝ, SurfacePlane) HS d.coordinates.symm (d.coordinates p)) =
      fderiv ℝ (d.coordinateChange e) (d.coordinates p) := by
  rw [extended_inverseChart_chain d e hd he hp, ← ContinuousLinearMap.comp_assoc,
    realizeChartDeriv_comp_inverse e he (e.source_subset hp.1.2) hp.2]
  rfl

omit [Fintype ι] in
/-- The Jacobian of a transition at an interior overlap point is invertible. -/
theorem realize_det_change_ne_zero
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (i j : ι) {q : SurfacePlane}
    (hq : q ∈ (c i).overlapInterior (c j)) :
    (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)).det ≠ 0 := by
  have hn : ((c i).coordinateChange (c j)).source ∈ 𝓝 q :=
    mem_of_superset (((c i).isOpen_overlapInterior (c j) (hc i)).mem_nhds hq)
      ((c i).overlapInterior_subset_changeSource (c j))
  have h := horient i j q ((c i).overlapInterior_subset_changeSource (c j) hq)
  rw [fderivWithin_of_mem_nhds hn] at h
  rw [euclideanJacobian, LinearMap.det_toMatrix]
  exact h.ne'

theorem realize_congr_inv {J C : Mat₂} (hJ : J.det ≠ 0) :
    Jᵀ * (J⁻¹ᵀ * C * J⁻¹) * J = C := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have hut : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.transpose_nonsing_inv]
  calc Jᵀ * (Jᵀ⁻¹ * C * J⁻¹) * J = (Jᵀ * Jᵀ⁻¹) * C * (J⁻¹ * J) := by
        simp only [Matrix.mul_assoc]
    _ = C := by
        rw [Matrix.mul_nonsing_inv _ hut, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul,
          Matrix.mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- **Read-back.** On every chart domain, the chart reading of the realized intrinsic metric
is the given chart metric. -/
theorem realizeMetric_read
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) (j : ι) {q : SurfacePlane}
    (hq : q ∈ (c j).domain) :
    intrinsicChartPlaneMetric (realizeMetric hc g ρ hρ) (c j) q = g.coeff j q := by
  have hq' : q ∈ (c j).coordinates '' ((c j).source ∩ (HS).interior M) := by
    rw [(c j).coordinates_image_source_interior (hc j)]
    exact hq
  obtain ⟨p, ⟨hps, hpint⟩, rfl⟩ := hq'
  rw [intrinsicChartPlaneMetric_toMatrix _ (c j) (hc j) ((c j).source_subset hps) hpint]
  ext k l
  rw [LinearMap.toMatrix₂_apply]
  simp only [LinearMap.BilinForm.comp_apply, ContinuousLinearMap.toBilinForm_apply]
  set D := mfderiv 𝓘(ℝ, SurfacePlane) HS (c j).coordinates.symm ((c j).coordinates p) with hD
  change realizeInner g ρ p (D _) (D _) = _
  rw [realizeInner_apply]
  have hterm : ∀ i, ρ i p * realizeMatBil (g.coeff i ((c i).coordinates p))
      (realizeChartDeriv (c i) p (D ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k)))
      (realizeChartDeriv (c i) p (D ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis l))) =
      ρ i p * g.coeff j ((c j).coordinates p) k l := by
    intro i
    by_cases h : ρ i p = 0
    · simp [h]
    have hpi : p ∈ (c i).source := hρ i (subset_tsupport _ h)
    have hp : p ∈ ((c j).source ∩ (c i).source) ∩ (HS).interior M := ⟨⟨hps, hpi⟩, hpint⟩
    have hov : (c j).coordinates p ∈ (c j).overlapInterior (c i) := ⟨p, hp, rfl⟩
    have hcomp := realizeChartDeriv_comp_change (c j) (c i) (hc j) (hc i) hp
    have hpj' : p ∈ (c j).coordinates.source := by
      simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
        using (c j).source_subset hps
    have hcoord : (c i).coordinates p =
        (c j).coordinateChange (c i) ((c j).coordinates p) := by
      change (c i).coordinates p = (c i).coordinates ((c j).coordinates.symm ((c j).coordinates p))
      rw [(c j).coordinates.left_inv hpj']
    congr 1
    have hv : ∀ v : SurfacePlane, realizeChartDeriv (c i) p (D v) =
        fderiv ℝ ((c j).coordinateChange (c i)) ((c j).coordinates p) v := fun v => by
      rw [← hcomp]
      rfl
    erw [hv, hv]
    simp only [OrthonormalBasis.coe_toBasis]
    rw [realizeMatBil_comp_basis, hcoord, g.change_coordinates j i _ hov,
      realize_congr_inv (realize_det_change_ne_zero horient hc j i hov)]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul]
  have hsum : ∑ i, ρ i p = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ p)
  rw [hsum, one_mul]

/-- The read-back extends from the chart domains to the closed chart cores. -/
theorem realizeMetric_read_closure [T2Space M]
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g : SurfaceMetricInCharts c) (ρ : PartitionOfUnity ι M univ)
    (hρ : ρ.IsSubordinate fun i => (c i).source) (j : ι) :
    EqOn (intrinsicChartPlaneMetric (realizeMetric hc g ρ hρ) (c j)) (g.coeff j)
      (c j).coordinateClosure := by
  refine Set.EqOn.of_subset_closure (s := ((c j).domain : Set SurfacePlane))
    (fun q hq => realizeMetric_read horient hc g ρ hρ j hq)
    (intrinsicChartPlaneMetric_continuous_posDef _ (c j) (hc j)).1 (g.continuousOn j)
    ((c j).domain_subset_coordinateClosure (hc j)) ?_
  rw [(c j).coordinateClosure_eq_closure_domain (hc j)]

/-- **Realization.** On a compact surface, every chart metric on a family of atlas charts whose
sources cover the surface is the chart reading, on every closed chart core, of a continuous
intrinsic Riemannian metric. -/
theorem exists_intrinsicMetric_realizing [T2Space M] [CompactSpace M]
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).source) = univ) (g : SurfaceMetricInCharts c) :
    ∃ G : IntrinsicMetric M, ∀ j,
      EqOn (intrinsicChartPlaneMetric G (c j)) (g.coeff j) (c j).coordinateClosure := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := ι) (X := M) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) hcover.symm.subset
  exact ⟨realizeMetric hc g ρ hρ, realizeMetric_read_closure horient hc g ρ hρ⟩

end Manifold

end PLaplaceGenus

#print axioms PLaplaceGenus.realizeMatBil_comp_basis
#print axioms PLaplaceGenus.realize_isVonNBounded
#print axioms PLaplaceGenus.realizeChartDeriv_injective
#print axioms PLaplaceGenus.realizeInner_continuous
#print axioms PLaplaceGenus.realizeMetric
#print axioms PLaplaceGenus.realizeChartDeriv_comp_change
#print axioms PLaplaceGenus.realizeMetric_read
#print axioms PLaplaceGenus.realizeMetric_read_closure
#print axioms PLaplaceGenus.exists_intrinsicMetric_realizing
