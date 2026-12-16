import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

/-- The model plane of the surface half-space charts. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The inward normal of the model half-plane `{y | 0 ≤ y 0}`. -/
noncomputable abbrev inwardModelVector : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The model tangent direction of the boundary line `{y | y 0 = 0}`. -/
noncomputable abbrev tangentModelVector : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

theorem eq_smul_add_smul (v : E2) :
    v = v 0 • inwardModelVector + v 1 • tangentModelVector := by
  ext i
  fin_cases i <;> simp

/-- **Model inward-preservation.** A map of the closed half-plane, differentiable within it at
a boundary point, keeping the half-plane and its boundary line, and with surjective derivative,
sends the inward normal to a strictly inward vector. -/
theorem inward_component_pos {φ : E2 → E2} {L : E2 →L[ℝ] E2} {p : E2} (hp : p 0 = 0)
    (hφ : HasFDerivWithinAt φ L {q | 0 ≤ q 0} p)
    (hnonneg : ∀ᶠ q in 𝓝[{q : E2 | 0 ≤ q 0}] p, 0 ≤ φ q 0)
    (hbdry : ∀ᶠ q in 𝓝[{q : E2 | q 0 = 0}] p, φ q 0 = 0)
    (hL : Surjective L) : 0 < L inwardModelVector 0 ∧ L tangentModelVector 0 = 0 := by
  let ℓ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hℓ : ∀ q : E2, ℓ q = q 0 := fun q => rfl
  have hf : HasFDerivWithinAt (fun q => φ q 0) (ℓ.comp L) {q : E2 | 0 ≤ q 0} p :=
    ℓ.hasFDerivAt.comp_hasFDerivWithinAt p hφ
  have hφp : φ p 0 = 0 := by
    have := hbdry.self_of_nhdsWithin (show p ∈ {q : E2 | q 0 = 0} from hp)
    exact this
  -- the inward normal component is nonnegative
  have hmin : IsLocalMinOn (fun q => φ q 0) {q : E2 | 0 ≤ q 0} p := by
    filter_upwards [hnonneg] with q hq
    simpa [hφp] using hq
  have hseg0 : segment ℝ p (p + inwardModelVector) ⊆ {q : E2 | 0 ≤ q 0} := by
    have hc : Convex ℝ {q : E2 | 0 ≤ q 0} := convex_halfSpace_ge (f := fun q : E2 => q 0)
      ⟨fun a b => by simp, fun c a => by simp⟩ 0
    exact hc.segment_subset (by simp [hp]) (by simp [hp])
  have h0 : 0 ≤ L inwardModelVector 0 := by
    simpa [hℓ] using hmin.hasFDerivWithinAt_nonneg hf (mem_posTangentConeAt_of_segment_subset hseg0)
  -- the boundary tangent has zero normal component
  have hT : {q : E2 | q 0 = 0} ⊆ {q : E2 | 0 ≤ q 0} := fun q hq => by simp [show q 0 = 0 from hq]
  have hmax : IsLocalMaxOn (fun q => φ q 0) {q : E2 | q 0 = 0} p := by
    filter_upwards [hbdry] with q hq
    simp [hq, hφp]
  have hcT : Convex ℝ {q : E2 | q 0 = 0} := by
    have := convex_hyperplane (𝕜 := ℝ) (f := fun q : E2 => q 0)
      ⟨fun a b => by simp, fun c a => by simp⟩ 0
    exact this
  have hseg1 : segment ℝ p (p + tangentModelVector) ⊆ {q : E2 | q 0 = 0} :=
    hcT.segment_subset (by simp [hp]) (by simp [hp])
  have hseg1' : segment ℝ p (p + -tangentModelVector) ⊆ {q : E2 | q 0 = 0} :=
    hcT.segment_subset (by simp [hp]) (by simp [hp])
  have h1 : L tangentModelVector 0 = 0 := by
    simpa [hℓ] using (hmax.hasFDerivWithinAt_eq_zero (hf.mono hT)
      (mem_posTangentConeAt_of_segment_subset hseg1)
      (mem_posTangentConeAt_of_segment_subset hseg1'))
  refine ⟨lt_of_le_of_ne h0 fun hzero => ?_, h1⟩
  obtain ⟨v, hv⟩ := hL inwardModelVector
  have := congrArg (fun w : E2 => w 0) hv
  rw [eq_smul_add_smul v] at this
  simp only [map_add, map_smul] at this
  simp [← hzero, h1] at this

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- In any preferred chart, a point is a boundary point iff its `0`-th coordinate vanishes. -/
theorem mem_boundary_iff_extChartAt_zero {w z : M}
    (hz : z ∈ (chartAt (EuclideanHalfSpace 2) w).source) :
    z ∈ (𝓡∂ 2).boundary M ↔ extChartAt (𝓡∂ 2) w z 0 = 0 := by
  have hn : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have hint : z ∈ (𝓡∂ 2).interior M ↔ 0 < extChartAt (𝓡∂ 2) w z 0 := by
    change (𝓡∂ 2).IsInteriorPoint z ↔ _
    rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := 1) hn (chart_mem_atlas _ w) hz]
    constructor
    · intro h
      have := (chartAt (EuclideanHalfSpace 2) w).interior_extend_target_subset_interior_range
        (I := 𝓡∂ 2) h
      rw [interior_range_modelWithCornersEuclideanHalfSpace] at this
      simpa [extChartAt] using this
    · intro h
      refine (chartAt (EuclideanHalfSpace 2) w).mem_interior_extend_target (I := 𝓡∂ 2)
        ((chartAt _ w).map_source hz) ?_
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      simpa [extChartAt] using h
  have hnn : 0 ≤ extChartAt (𝓡∂ 2) w z 0 := by
    have : extChartAt (𝓡∂ 2) w z ∈ range (𝓡∂ 2) := mem_range_self _
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  rw [← (𝓡∂ 2).compl_interior, mem_compl_iff, hint]
  constructor
  · intro h; exact le_antisymm (not_lt.1 h) hnn
  · intro h; rw [h]; exact lt_irrefl 0

/-- The tangent coordinate change from the chart at `x₀` to the chart at a boundary point `y`
sends the model inward normal to a strictly inward vector. -/
theorem tangentCoordChange_inward_aux {x₀ w y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (hyw : y ∈ (chartAt (EuclideanHalfSpace 2) w).source) (hyb : y ∈ (𝓡∂ 2).boundary M) :
    0 < tangentCoordChange (𝓡∂ 2) x₀ w y inwardModelVector 0 ∧
      tangentCoordChange (𝓡∂ 2) x₀ w y tangentModelVector 0 = 0 := by
  have hyext : y ∈ (extChartAt (𝓡∂ 2) x₀).source := by rwa [extChartAt_source]
  have hyy : y ∈ (extChartAt (𝓡∂ 2) w).source := by rwa [extChartAt_source]
  have hrange : range (𝓡∂ 2) = {q : E2 | 0 ≤ q 0} := range_modelWithCornersEuclideanHalfSpace 2
  have hφ := hasFDerivWithinAt_tangentCoordChange (I := 𝓡∂ 2) (x := x₀) (y := w) (z := y)
    ⟨hyext, hyy⟩
  rw [hrange] at hφ
  refine inward_component_pos ((mem_boundary_iff_extChartAt_zero hy).1 hyb) hφ ?_ ?_ ?_
  · refine Eventually.of_forall fun q => ?_
    have : (extChartAt (𝓡∂ 2) w ∘ (extChartAt (𝓡∂ 2) x₀).symm) q ∈ range (𝓡∂ 2) :=
      mem_range_self _
    rwa [hrange] at this
  · have hT : {q : E2 | q 0 = 0} ⊆ range (𝓡∂ 2) := by
      rw [hrange]; intro q hq; simp [show q 0 = 0 from hq]
    have h1 : (extChartAt (𝓡∂ 2) x₀).target ∈ 𝓝[{q : E2 | q 0 = 0}] (extChartAt (𝓡∂ 2) x₀ y) :=
      nhdsWithin_mono _ hT (extChartAt_target_mem_nhdsWithin' hyext)
    have h2 : (extChartAt (𝓡∂ 2) x₀).symm ⁻¹' (chartAt (EuclideanHalfSpace 2) w).source ∈
        𝓝[{q : E2 | q 0 = 0}] (extChartAt (𝓡∂ 2) x₀ y) := by
      apply mem_nhdsWithin_of_mem_nhds
      apply (continuousAt_extChartAt_symm' hyext).preimage_mem_nhds
      rw [(extChartAt (𝓡∂ 2) x₀).left_inv hyext]
      exact (chartAt (EuclideanHalfSpace 2) w).open_source.mem_nhds hyw
    filter_upwards [h1, h2, self_mem_nhdsWithin] with q hq1 hq2 hq3
    set z := (extChartAt (𝓡∂ 2) x₀).symm q
    have hz0 : z ∈ (chartAt (EuclideanHalfSpace 2) x₀).source := by
      rw [← extChartAt_source (I := 𝓡∂ 2)]
      exact (extChartAt (𝓡∂ 2) x₀).map_target hq1
    have hzq : extChartAt (𝓡∂ 2) x₀ z = q := (extChartAt (𝓡∂ 2) x₀).right_inv hq1
    have hzb : z ∈ (𝓡∂ 2).boundary M := by
      rw [mem_boundary_iff_extChartAt_zero hz0, hzq]; exact hq3
    exact (mem_boundary_iff_extChartAt_zero hq2).1 hzb
  · intro v
    refine ⟨tangentCoordChange (𝓡∂ 2) w x₀ y v, ?_⟩
    rw [tangentCoordChange_comp ⟨⟨hyy, hyext⟩, hyy⟩]
    exact tangentCoordChange_self hyy

/-- **Inwardness is chart independent.** The tangent coordinate change between two preferred
charts at a boundary point maps strictly inward vectors to strictly inward vectors. -/
theorem tangentCoordChange_inward_pos {x₀ w y : M}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source)
    (hyw : y ∈ (chartAt (EuclideanHalfSpace 2) w).source) (hyb : y ∈ (𝓡∂ 2).boundary M)
    {v : E2} (hv : 0 < v 0) : 0 < tangentCoordChange (𝓡∂ 2) x₀ w y v 0 := by
  obtain ⟨h0, h1⟩ := tangentCoordChange_inward_aux hy hyw hyb
  rw [eq_smul_add_smul v]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h1, mul_zero,
    add_zero]
  exact mul_pos hv h0

/-- The fibrewise target set for an inward field: strictly inward at boundary points, and
unconstrained at interior points. -/
def inwardSet (x : M) : Set (TangentSpace (𝓡∂ 2) x) :=
  {v : E2 | x ∈ (𝓡∂ 2).boundary M → 0 < v 0}

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem convex_inwardSet (x : M) : Convex ℝ (inwardSet x) := by
  show Convex ℝ {v : E2 | x ∈ (𝓡∂ 2).boundary M → 0 < v 0}
  intro v hv w hw a b ha hb hab hx
  have h1 : 0 < v 0 := hv hx
  have h2 : 0 < w 0 := hw hx
  show 0 < (a • v + b • w) 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_add] at hab; subst hab; simpa using h2
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' h1) (mul_nonneg hb h2.le)

/-- The chart-constant inward field `e₀` of the chart at `x₀`, as a section of the tangent bundle. -/
noncomputable def chartInwardField (x₀ : M) : (x : M) → TangentSpace (𝓡∂ 2) x :=
  (trivializationAt E2 (TangentSpace (𝓡∂ 2)) x₀).localFrame
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0

theorem chartInwardField_apply {x₀ y : M} (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    chartInwardField x₀ y = tangentCoordChange (𝓡∂ 2) x₀ y y inwardModelVector := by
  have hyb : y ∈ (trivializationAt E2 (TangentSpace (𝓡∂ 2)) x₀).baseSet := by
    simpa using hy
  rw [chartInwardField, Trivialization.localFrame_apply_of_mem_baseSet _ _ hyb]
  simp only [Trivialization.basisAt, Module.Basis.map_apply,
    Trivialization.linearEquivAt_symm_apply]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hyb, TangentBundle.symmL_trivializationAt_eq_core hy]
  simp only [EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply]
  rfl

theorem contMDiffOn_chartInwardField (x₀ : M) :
    ContMDiffOn (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, E2)) ∞
      (fun y => (⟨y, chartInwardField x₀ y⟩ : TangentBundle (𝓡∂ 2) M))
      (chartAt (EuclideanHalfSpace 2) x₀).source := by
  have := (trivializationAt E2 (TangentSpace (𝓡∂ 2)) x₀).contMDiffOn_localFrame_baseSet
    (I := 𝓡∂ 2) (n := ∞) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0
  simp only [TangentBundle.trivializationAt_baseSet] at this
  exact this

/-- **Existence of a smooth inward-pointing vector field.** On a σ-compact Hausdorff smooth
surface with boundary there is a smooth vector field whose value at every boundary point is
strictly inward (positive `0`-th coordinate in the preferred chart at that point). -/
theorem exists_inward_vectorField [T2Space M] [SigmaCompactSpace M] :
    ∃ V : Cₛ^∞⟮𝓡∂ 2; E2, TangentSpace (𝓡∂ 2)⟯,
      ∀ x ∈ (𝓡∂ 2).boundary M, 0 < (show E2 from V x) 0 := by
  obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓡∂ 2) (n := ⊤)
    (M := M) (TangentSpace (𝓡∂ 2)) inwardSet convex_inwardSet fun x₀ => by
      refine ⟨(chartAt (EuclideanHalfSpace 2) x₀).source,
        (chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds (mem_chart_source _ x₀),
        chartInwardField x₀, contMDiffOn_chartInwardField x₀, fun y hy hyb => ?_⟩
      rw [chartInwardField_apply hy]
      exact tangentCoordChange_inward_pos hy (mem_chart_source _ y) hyb (by simp)
  exact ⟨V, fun x hx => hV x hx⟩

/-- The inward field from `exists_inward_vectorField` is strictly inward in every preferred
chart containing the boundary point. -/
theorem exists_inward_vectorField' [T2Space M] [SigmaCompactSpace M] :
    ∃ V : Cₛ^∞⟮𝓡∂ 2; E2, TangentSpace (𝓡∂ 2)⟯,
      ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
        0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0 := by
  obtain ⟨V, hV⟩ := exists_inward_vectorField (M := M)
  exact ⟨V, fun x hx w hw =>
    tangentCoordChange_inward_pos (mem_chart_source _ x) hw hx (hV x hx)⟩

/-- **A curve cannot pass through the boundary with inward velocity.** If a curve `γ` is
(two-sidedly) differentiable at time `t` with velocity that is strictly inward when `γ t` is a
boundary point, then `γ t` is an interior point. -/
theorem mem_interior_of_hasMFDerivAt {γ : ℝ → M} {t : ℝ} {v : TangentSpace (𝓡∂ 2) (γ t)}
    (hv : γ t ∈ (𝓡∂ 2).boundary M → 0 < (show E2 from v) 0)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    γ t ∈ (𝓡∂ 2).interior M := by
  by_contra hint
  have hb : γ t ∈ (𝓡∂ 2).boundary M := by
    rw [← (𝓡∂ 2).compl_interior]; exact hint
  have hpos := hv hb
  obtain ⟨_, hd⟩ := hγ
  simp only [mfld_simps, writtenInExtChartAt] at hd
  let ℓ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hg := ℓ.hasFDerivAt.comp t (hasFDerivWithinAt_univ.1 hd)
  have hmin : IsLocalMin (ℓ ∘ ((𝓡∂ 2) ∘ (chartAt (EuclideanHalfSpace 2) (γ t))) ∘ γ) t := by
    refine Eventually.of_forall fun u => ?_
    have h0 : extChartAt (𝓡∂ 2) (γ t) (γ t) 0 = 0 :=
      (mem_boundary_iff_extChartAt_zero (mem_chart_source _ (γ t))).1 hb
    have : extChartAt (𝓡∂ 2) (γ t) (γ u) ∈ range (𝓡∂ 2) := mem_range_self _
    rw [range_modelWithCornersEuclideanHalfSpace] at this
    change extChartAt (𝓡∂ 2) (γ t) (γ t) 0 ≤ extChartAt (𝓡∂ 2) (γ t) (γ u) 0
    rw [h0]
    exact this
  have := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hmin.hasFDerivAt_eq_zero hg)
  have h1 : ((1 : ℝ) • (show E2 from v)) 0 = 0 := this
  rw [one_smul] at h1
  exact (ne_of_gt hpos) h1

/-- Along an integral curve of a field that is strictly inward on the boundary, every point at an
interior time of the parameter set is an interior point of the surface. In particular forward
trajectories `IsMIntegralCurveOn γ V (Ico 0 T)` lie in the interior for `t ∈ (0, T)`. -/
theorem IsMIntegralCurveOn.mem_interior {γ : ℝ → M} {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ∀ x ∈ (𝓡∂ 2).boundary M, 0 < (show E2 from V x) 0) {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ V s) {t : ℝ} (ht : t ∈ interior s) :
    γ t ∈ (𝓡∂ 2).interior M :=
  mem_interior_of_hasMFDerivAt (hV (γ t))
    ((hγ t (interior_subset ht)).hasMFDerivAt (mem_interior_iff_mem_nhds.1 ht))

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.tangentCoordChange_inward_pos
#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_inward_vectorField
#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_inward_vectorField'
#print axioms PLaplaceGenus.SurfaceInwardCollar.IsMIntegralCurveOn.mem_interior
