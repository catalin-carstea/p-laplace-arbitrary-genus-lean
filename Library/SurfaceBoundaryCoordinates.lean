import SurfaceCharts
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Function Set Metric Filter Topology TopologicalSpace
open scoped ContDiff Manifold

namespace PLaplaceGenus

noncomputable section

/-- Embed the tangential real coordinate as the flat boundary of the model half-plane. -/
def surfaceBoundaryLine (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  y • EuclideanSpace.single (1 : Fin 2) 1

@[simp] theorem surfaceBoundaryLine_normal (y : ℝ) : surfaceBoundaryLine y 0 = 0 := by
  simp [surfaceBoundaryLine]

@[simp] theorem surfaceBoundaryLine_tangent (y : ℝ) : surfaceBoundaryLine y 1 = y := by
  simp [surfaceBoundaryLine]

theorem contDiff_surfaceBoundaryLine : ContDiff ℝ ∞ surfaceBoundaryLine :=
  contDiff_id.smul contDiff_const

def surfaceBoundaryModelPoint (y : ℝ) : EuclideanHalfSpace 2 :=
  ⟨surfaceBoundaryLine y, by simp⟩

theorem continuous_surfaceBoundaryModelPoint : Continuous surfaceBoundaryModelPoint :=
  contDiff_surfaceBoundaryLine.continuous.subtype_mk _

theorem surfaceBoundaryModelPoint_tangent {q : EuclideanHalfSpace 2} (hq : q.val 0 = 0) :
    surfaceBoundaryModelPoint (q.val 1) = q := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact surfaceBoundaryLine_normal _ |>.trans hq.symm
  · exact surfaceBoundaryLine_tangent _

variable {M : Type*} [TopologicalSpace M]

/-- The set of tangential coordinates where both charts meet. -/
def surfaceBoundaryOverlap (e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) : Set ℝ :=
  surfaceBoundaryModelPoint ⁻¹' (e.symm ≫ₕ d).source

theorem isOpen_surfaceBoundaryOverlap (e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) :
    IsOpen (surfaceBoundaryOverlap e d) :=
  (e.symm ≫ₕ d).open_source.preimage continuous_surfaceBoundaryModelPoint

theorem mem_surfaceBoundaryOverlap_iff {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    {y : ℝ} : y ∈ surfaceBoundaryOverlap e d ↔
      surfaceBoundaryModelPoint y ∈ e.target ∧ e.symm (surfaceBoundaryModelPoint y) ∈ d.source := by
  unfold surfaceBoundaryOverlap
  rw [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  rfl

/-- The tangential component of the transition along the flat boundary. -/
def surfaceBoundaryTransition (e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (y : ℝ) : ℝ :=
  (d (e.symm (surfaceBoundaryModelPoint y))).val 1

theorem surfaceBoundaryTransition_eq_on_chartChange
    (e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (y : ℝ) :
    surfaceBoundaryTransition e d y =
      ((𝓡∂ 2).extendCoordChange e d (surfaceBoundaryLine y)) 1 := by
  change _ = ((𝓡∂ 2).extendCoordChange e d ((𝓡∂ 2) (surfaceBoundaryModelPoint y))) 1
  simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
    ModelWithCorners.left_inv]
  rfl

section Smooth

variable [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
variable {e d : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
variable (he : e ∈ atlas (EuclideanHalfSpace 2) M) (hd : d ∈ atlas (EuclideanHalfSpace 2) M)
include he hd

theorem contDiffOn_surfaceBoundaryTransition :
    ContDiffOn ℝ ∞ (surfaceBoundaryTransition e d) (surfaceBoundaryOverlap e d) := by
  have hmaps : MapsTo surfaceBoundaryLine (surfaceBoundaryOverlap e d)
      ((𝓡∂ 2).extendCoordChange e d).source := by
    intro y hy
    rw [(𝓡∂ 2).extendCoordChange_source]
    exact ⟨surfaceBoundaryModelPoint y, hy, rfl⟩
  have hφ : ContDiffOn ℝ ∞ ((𝓡∂ 2).extendCoordChange e d) ((𝓡∂ 2).extendCoordChange e d).source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas hd)
  rw [show surfaceBoundaryTransition e d = fun y =>
    ((𝓡∂ 2).extendCoordChange e d (surfaceBoundaryLine y)) 1 from
      funext (surfaceBoundaryTransition_eq_on_chartChange e d)]
  exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp_contDiffOn
    (hφ.comp contDiff_surfaceBoundaryLine.contDiffOn hmaps)

theorem surfaceBoundaryTransition_modelPoint {y : ℝ} (hy : y ∈ surfaceBoundaryOverlap e d) :
    surfaceBoundaryModelPoint (surfaceBoundaryTransition e d y) =
      d (e.symm (surfaceBoundaryModelPoint y)) := by
  obtain ⟨hy₁, hy₂⟩ := mem_surfaceBoundaryOverlap_iff.1 hy
  have hx₁ : e.symm (surfaceBoundaryModelPoint y) ∈ e.source := e.map_target hy₁
  have hb : (𝓡∂ 2).IsBoundaryPoint (e.symm (surfaceBoundaryModelPoint y)) := by
    apply (surfaceBoundaryPoint_iff_chart_zero he hx₁).2
    rw [e.right_inv hy₁]
    exact surfaceBoundaryLine_normal _
  exact surfaceBoundaryModelPoint_tangent ((surfaceBoundaryPoint_iff_chart_zero hd hy₂).1 hb)

theorem mapsTo_surfaceBoundaryTransition :
    MapsTo (surfaceBoundaryTransition e d) (surfaceBoundaryOverlap e d) (surfaceBoundaryOverlap d e) := by
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := mem_surfaceBoundaryOverlap_iff.1 hy
  apply mem_surfaceBoundaryOverlap_iff.2
  rw [surfaceBoundaryTransition_modelPoint he hd hy, d.left_inv hy₂]
  exact ⟨d.map_source hy₂, e.map_target hy₁⟩

theorem leftInvOn_surfaceBoundaryTransition :
    LeftInvOn (surfaceBoundaryTransition d e) (surfaceBoundaryTransition e d)
      (surfaceBoundaryOverlap e d) := by
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := mem_surfaceBoundaryOverlap_iff.1 hy
  change (e (d.symm (surfaceBoundaryModelPoint (surfaceBoundaryTransition e d y)))).val 1 = y
  rw [surfaceBoundaryTransition_modelPoint he hd hy, d.left_inv hy₂, e.right_inv hy₁]
  exact surfaceBoundaryLine_tangent _

omit hd in
/-- The one-dimensional transition acts on the coordinates of the same
boundary point in the two surface charts. -/
theorem surfaceBoundaryTransition_apply_chart {x : M} (hx : x ∈ e.source)
    (hb : (𝓡∂ 2).IsBoundaryPoint x) :
    surfaceBoundaryTransition e d ((e x).val 1) = (d x).val 1 := by
  have hmodel := surfaceBoundaryModelPoint_tangent ((surfaceBoundaryPoint_iff_chart_zero he hx).1 hb)
  unfold surfaceBoundaryTransition
  rw [hmodel, e.left_inv hx]

omit hd in
theorem chart_boundary_tangent_mem_overlap {x : M} (hx : x ∈ e.source) (hy : x ∈ d.source)
    (hb : (𝓡∂ 2).IsBoundaryPoint x) :
    (e x).val 1 ∈ surfaceBoundaryOverlap e d := by
  apply mem_surfaceBoundaryOverlap_iff.2
  rw [surfaceBoundaryModelPoint_tangent ((surfaceBoundaryPoint_iff_chart_zero he hx).1 hb), e.left_inv hx]
  exact ⟨e.map_source hx, hy⟩

/-- A smooth boundary transition has no vanishing tangential derivative
on its overlap. -/
theorem deriv_surfaceBoundaryTransition_ne_zero {y : ℝ} (hy : y ∈ surfaceBoundaryOverlap e d) :
    deriv (surfaceBoundaryTransition e d) y ≠ 0 := by
  let g := surfaceBoundaryTransition e d
  let h := surfaceBoundaryTransition d e
  have hys := (isOpen_surfaceBoundaryOverlap e d).mem_nhds hy
  have hyt := (isOpen_surfaceBoundaryOverlap d e).mem_nhds (mapsTo_surfaceBoundaryTransition he hd hy)
  have hg : HasDerivAt g (deriv g y) y := by
    have hdg := (contDiffOn_surfaceBoundaryTransition he hd).differentiableOn (by simp) y hy
    exact (hdg.differentiableAt hys).hasDerivAt
  have hh : HasDerivAt h (deriv h (g y)) (g y) := by
    have hdh := (contDiffOn_surfaceBoundaryTransition hd he).differentiableOn (by simp) _
      (mapsTo_surfaceBoundaryTransition he hd hy)
    exact (hdh.differentiableAt hyt).hasDerivAt
  have heq : h ∘ g =ᶠ[𝓝 y] id := by
    filter_upwards [hys] with x hx
    exact leftInvOn_surfaceBoundaryTransition he hd hx
  have hid := ((hh.comp y hg).congr_of_eventuallyEq heq.symm).deriv
  have hprod : 1 = deriv h (g y) * deriv g y := by
    simpa only [deriv_id'] using hid
  intro hz
  change deriv g y = 0 at hz
  rw [hz, mul_zero] at hprod
  exact one_ne_zero hprod

/-- A surface chart transition restricts to a smooth open partial homeomorphism of the line. -/
def surfaceBoundaryChartChange : OpenPartialHomeomorph ℝ ℝ where
  toPartialEquiv :=
    { toFun := surfaceBoundaryTransition e d
      invFun := surfaceBoundaryTransition d e
      source := surfaceBoundaryOverlap e d
      target := surfaceBoundaryOverlap d e
      map_source' := mapsTo_surfaceBoundaryTransition he hd
      map_target' := mapsTo_surfaceBoundaryTransition hd he
      left_inv' := leftInvOn_surfaceBoundaryTransition he hd
      right_inv' := leftInvOn_surfaceBoundaryTransition hd he }
  open_source := isOpen_surfaceBoundaryOverlap e d
  open_target := isOpen_surfaceBoundaryOverlap d e
  continuousOn_toFun := (contDiffOn_surfaceBoundaryTransition he hd).continuousOn
  continuousOn_invFun := (contDiffOn_surfaceBoundaryTransition hd he).continuousOn

end Smooth
end
end PLaplaceGenus
