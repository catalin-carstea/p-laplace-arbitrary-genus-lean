import SurfaceInwardCollarField
import SurfaceInwardCollarModelFlow
import FlatSmoothExtension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Chart expressions of an inward field and their extension across the boundary

For a smooth vector field `V` on a surface with boundary, `chartField V a` is its expression in
the preferred chart at `a`. It is smooth within the chart target (a relatively open piece of the
closed half-plane). Near every point of the chart target we extend it to a smooth field on an
open set of the plane (Seeley extension at boundary points), agreeing with the chart expression on
the closed half-plane side and still strictly inward along the boundary line.
-/

open Set Filter Function Topology Bundle Metric
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The expression of a vector field in the preferred chart at `a`, as a function on the model
plane. -/
noncomputable def chartField (V : (x : M) → TangentSpace (𝓡∂ 2) x) (a : M) (z : E2) : E2 :=
  (trivializationAt E2 (TangentSpace (𝓡∂ 2)) a
    (⟨(extChartAt (𝓡∂ 2) a).symm z, V ((extChartAt (𝓡∂ 2) a).symm z)⟩ :
      TangentBundle (𝓡∂ 2) M)).2

theorem chartField_eq (V : (x : M) → TangentSpace (𝓡∂ 2) x) (a : M) (z : E2) :
    chartField V a z = tangentCoordChange (𝓡∂ 2) ((extChartAt (𝓡∂ 2) a).symm z) a
      ((extChartAt (𝓡∂ 2) a).symm z) (V ((extChartAt (𝓡∂ 2) a).symm z)) := by
  change (chartAt (ModelProd (EuclideanHalfSpace 2) E2)
    (⟨a, 0⟩ : TangentBundle (𝓡∂ 2) M)
    (⟨(extChartAt (𝓡∂ 2) a).symm z, V ((extChartAt (𝓡∂ 2) a).symm z)⟩ :
      TangentBundle (𝓡∂ 2) M)).2 = _
  exact TangentBundle.coe_chartAt_snd

/-- The chart expression of a smooth field is smooth on the whole chart target, boundary
included. -/
theorem contDiffOn_chartField {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    (a : M) : ContDiffOn ℝ ∞ (chartField V a) (extChartAt (𝓡∂ 2) a).target := by
  let e := trivializationAt E2 (TangentSpace (𝓡∂ 2)) a
  have hsection : ContMDiffOn 𝓘(ℝ, E2) (𝓡∂ 2).tangent ∞
      ((fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)) ∘ (extChartAt (𝓡∂ 2) a).symm)
      (extChartAt (𝓡∂ 2) a).target :=
    hV.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)
  have hmap : MapsTo
      ((fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)) ∘ (extChartAt (𝓡∂ 2) a).symm)
      (extChartAt (𝓡∂ 2) a).target e.source := by
    intro z hz
    rw [TangentBundle.trivializationAt_source]
    change (extChartAt (𝓡∂ 2) a).symm z ∈ (chartAt (EuclideanHalfSpace 2) a).source
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ 2) a).map_target hz
  have hcoord := ((e.contMDiffOn_iff hmap).mp hsection).2
  exact hcoord.contDiffOn

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem symm_mem_chart_source {a : M} {z : E2} (hz : z ∈ (extChartAt (𝓡∂ 2) a).target) :
    (extChartAt (𝓡∂ 2) a).symm z ∈ (chartAt (EuclideanHalfSpace 2) a).source := by
  simpa only [extChartAt_source] using (extChartAt (𝓡∂ 2) a).map_target hz

/-- Inwardness of the chart expression along the boundary line. -/
theorem chartField_inward {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hVin : ∀ x ∈ (𝓡∂ 2).boundary M, ∀ w : M, x ∈ (chartAt (EuclideanHalfSpace 2) w).source →
      0 < tangentCoordChange (𝓡∂ 2) x w x (V x) 0)
    {a : M} {z : E2} (hz : z ∈ (extChartAt (𝓡∂ 2) a).target) (hz0 : z 0 = 0) :
    0 < chartField V a z 0 := by
  rw [chartField_eq]
  have hx := symm_mem_chart_source hz
  refine hVin _ ?_ a hx
  rw [mem_boundary_iff_extChartAt_zero hx, (extChartAt (𝓡∂ 2) a).right_inv hz]
  exact hz0

theorem abs_coord_le (z : E2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  simpa using PiLp.norm_apply_le z i

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem exists_ball_inter_subset_target (a : M) : ∃ ε > 0, ∀ z : E2,
    dist z (extChartAt (𝓡∂ 2) a a) < ε → 0 ≤ z 0 → z ∈ (extChartAt (𝓡∂ 2) a).target := by
  have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) a
  rw [range_modelWithCornersEuclideanHalfSpace, Metric.mem_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hsub⟩ := h
  exact ⟨ε, hε, fun z hz hz0 => hsub ⟨hz, hz0⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem extChartAt_coord_nonneg (a x : M) : 0 ≤ extChartAt (𝓡∂ 2) a x 0 := by
  have : extChartAt (𝓡∂ 2) a x ∈ range (𝓡∂ 2) := mem_range_self _
  rwa [range_modelWithCornersEuclideanHalfSpace] at this

/-- **(a) Smooth extension of a chart expression across the boundary.** Near the image of `a`,
the chart expression of a smooth field agrees on the closed half-plane side with a field `W`
that is smooth on an open set `s` of the plane; that side of `s` lies in the chart target. -/
theorem exists_chartField_extension {V : (x : M) → TangentSpace (𝓡∂ 2) x}
    (hV : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ 2) M)))
    (a : M) :
    ∃ s : Set E2, IsOpen s ∧ extChartAt (𝓡∂ 2) a a ∈ s ∧ ∃ W : E2 → E2, ContDiffOn ℝ ∞ W s ∧
      ∀ z ∈ s, 0 ≤ z 0 → z ∈ (extChartAt (𝓡∂ 2) a).target ∧ W z = chartField V a z := by
  set p := extChartAt (𝓡∂ 2) a a with hp
  obtain ⟨ε, hε, hsub⟩ := exists_ball_inter_subset_target a
  have hp0 : 0 ≤ p 0 := extChartAt_coord_nonneg a a
  rcases hp0.eq_or_lt with hp0 | hp0
  · -- boundary point: Seeley extension in the coordinates `(z 0, z 1)`
    let L : ℝ × ℝ →L[ℝ] E2 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight inwardModelVector +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight tangentModelVector
    let L' : E2 →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))
    have hLapp : ∀ y : ℝ × ℝ, L y = y.1 • inwardModelVector + y.2 • tangentModelVector :=
      fun y => rfl
    have hL'app : ∀ z : E2, L' z = (z 0, z 1) := fun z => rfl
    have hLL' : ∀ z, L (L' z) = z := fun z => by
      rw [hLapp, hL'app]; exact (eq_smul_add_smul z).symm
    have hL0 : ∀ y : ℝ × ℝ, (L y) 0 = y.1 := by intro y; rw [hLapp]; simp
    have hLnorm : ∀ y : ℝ × ℝ, ‖L y‖ ≤ |y.1| + |y.2| := by
      intro y
      rw [hLapp]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp [norm_smul]
    set R := ε / 4 with hR
    have hRpos : 0 < R := by positivity
    have hrect : ∀ y ∈ Icc 0 R ×ˢ Icc (-R) R, p + L y ∈ (extChartAt (𝓡∂ 2) a).target := by
      rintro y ⟨⟨h1, h2⟩, h3, h4⟩
      apply hsub
      · rw [dist_eq_norm, add_sub_cancel_left]
        refine (hLnorm y).trans_lt ?_
        rw [abs_of_nonneg h1]
        have : |y.2| ≤ R := abs_le.2 ⟨h3, h4⟩
        linarith
      · simp only [PiLp.add_apply, hL0, ← hp0, zero_add]
        exact h1
    have hf : ContDiffOn ℝ ∞ (fun y => chartField V a (p + L y)) (Icc 0 R ×ˢ Icc (-R) R) :=
      (contDiffOn_chartField hV a).comp (contDiff_const.add L.contDiff).contDiffOn hrect
    obtain ⟨r, hr, hrR, g, hg, hgf⟩ := PLaplaceGenus.exists_contDiffOn_smoothFlatExtension hRpos hf
    have hcont : Continuous fun z : E2 => L' (z - p) :=
      L'.continuous.comp (continuous_id.sub continuous_const)
    refine ⟨(fun z => L' (z - p)) ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r),
      (isOpen_Ioo.prod isOpen_Ioo).preimage hcont, ?_, fun z => g (L' (z - p)), ?_, ?_⟩
    · simp [hr]
    · exact hg.comp (L'.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
        (fun z hz => hz)
    · intro z hz hz0
      have hc0 : (L' (z - p)).1 = z 0 := by simp [hL'app, ← hp0]
      have hmem : L' (z - p) ∈ Icc 0 r ×ˢ Icc (-r) r :=
        ⟨⟨by rw [hc0]; exact hz0, hz.1.2.le⟩, Ioo_subset_Icc_self hz.2⟩
      have hmemR : L' (z - p) ∈ Icc 0 R ×ˢ Icc (-R) R :=
        ⟨⟨hmem.1.1, hmem.1.2.trans hrR⟩, ⟨by linarith [hmem.2.1], hmem.2.2.trans hrR⟩⟩
      have hz' : p + L (L' (z - p)) = z := by rw [hLL']; abel
      refine ⟨hz' ▸ hrect _ hmemR, ?_⟩
      change g (L' (z - p)) = chartField V a z
      rw [hgf hmem]
      simp only
      rw [hz']
  · -- interior point: no extension needed
    have hpos : ∀ z ∈ ball p (min ε (p 0)), 0 < z 0 := by
      intro z hz
      have h1 : dist z p < p 0 := lt_of_lt_of_le hz (min_le_right _ _)
      have h2 : |(z - p) 0| ≤ ‖z - p‖ := abs_coord_le _ _
      rw [← dist_eq_norm, PiLp.sub_apply] at h2
      have := (abs_le.1 (h2.trans h1.le)).1
      linarith [(abs_lt.1 (lt_of_le_of_lt h2 h1)).1]
    have hin : ∀ z ∈ ball p (min ε (p 0)), z ∈ (extChartAt (𝓡∂ 2) a).target := fun z hz =>
      hsub z (lt_of_lt_of_le hz (min_le_left _ _)) (hpos z hz).le
    exact ⟨ball p (min ε (p 0)), isOpen_ball, mem_ball_self (lt_min hε hp0), chartField V a,
      (contDiffOn_chartField hV a).mono hin, fun z hz _ => ⟨hin z hz, rfl⟩⟩

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.contDiffOn_chartField
#print axioms PLaplaceGenus.SurfaceInwardCollar.chartField_inward
#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_chartField_extension
