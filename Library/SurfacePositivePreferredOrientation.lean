import SurfaceDevelopingOrientedAtlas
import SurfacePreferredDevelopingPositivity

noncomputable section

open Bundle Function Set TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓡 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

set_option maxHeartbeats 4000000 in
/-- The positive preferred developing reads define the orientation lift
whose preferred chart signs are all positive. -/
theorem exists_surfaceOrientationLift_of_positivePreferred
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hPreferred : ∀ α q, q ∈ (extChartAt HS α).target →
      0 < (fderivWithin ℝ (κ ∘ (extChartAt HS α).symm) (extChartAt HS α).target q).det) :
    ∃ l : Manifold.OrientationLift HS M (Fin 2),
      l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ∧
      (∀ α (x : (chartAt H α).source), l.sign α x = 1) ∧
      ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
        (Manifold.Orientation.model (I := IE) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
          (by simp)) κ x := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let l : Manifold.OrientationLift HS M (Fin 2) :=
    { modelOrientation := B.orientation
      card_eq := by simp
      sign := fun _ _ => 1
      locallyConstant_sign := fun α => IsLocallyConstant.const (X := (chartAt H α).source) 1
      compatible := by
        intro α β x hα hβ
        let e := chartAt H α
        let d := chartAt H β
        let q := extChartAt HS α x
        let φ := (HS).extendCoordChange e d
        have hq : q ∈ φ.source := by
          change e.extend HS x ∈ ((HS).extendCoordChange e d).source
          rw [← e.extend_image_source_inter]
          exact mem_image_of_mem _ ⟨hα,hβ⟩
        have he := IsManifold.chart_mem_maximalAtlas (I := HS) (n := ∞) α
        have hd := IsManifold.chart_mem_maximalAtlas (I := HS) (n := ∞) β
        have hPos : 0 < (fderivWithin ℝ φ φ.source q).det :=
          surfaceDeveloping_pos_transition κ hκ e d he hd (hPreferred α) (hPreferred β) hq
        have hN := (HS).extendCoordChange_source_mem_nhdsWithin hq
        have hU := (HS).uniqueDiffOn _ (mem_range_self (e x))
        have hD := ((HS).contDiffOn_extendCoordChange he hd q hq).differentiableWithinAt (by simp)
        have hEq := fderivWithin_of_mem_nhdsWithin hN hU hD
        simp only [Units.val_one, Int.cast_one, one_mul]
        change 0 < (fderivWithin ℝ φ (range HS) q).det
        rwa [hEq] }
  refine ⟨l,rfl,fun _ _ => rfl,?_⟩
  intro x
  have hx := mem_extChartAt_source (I := HS) x
  have hTarget := (extChartAt HS x).map_source hx
  have hDiff := (hκ.mdifferentiableAt (by simp) (x := x))
  have hDiffComp : DifferentiableWithinAt ℝ (κ ∘ (extChartAt HS x).symm) (range HS)
      (extChartAt HS x x) := by
    apply MDifferentiableWithinAt.differentiableWithinAt
    have hAt : MDifferentiableAt HS IE κ ((extChartAt HS x).symm (extChartAt HS x x)) := by
      rwa [(extChartAt HS x).left_inv hx]
    exact hAt.comp_mdifferentiableWithinAt _ (mdifferentiableWithinAt_extChartAt_symm hTarget)
  have hRange : fderivWithin ℝ (κ ∘ (extChartAt HS x).symm) (range HS)
      (extChartAt HS x x) = mfderiv HS IE κ x := by
    rw [TauCeti.fderivWithin_comp_extChartAt_symm (𝕜 := ℝ) (I := HS) (f := κ) x hx]
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv HS IE κ x (tangentCoordChange HS x x x v) = mfderiv HS IE κ x v
    rw [tangentCoordChange_self hx]
  have hPos := hPreferred x _ hTarget
  rw [fderivWithin_subset (extChartAt_target_subset_range x)
    (uniqueDiffOn_extChartAt_target x _ hTarget) hDiffComp,hRange] at hPos
  have hInjective : Injective (mfderiv HS IE κ x) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra h
    exact hPos.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  obtain ⟨D,hD⟩ := (isInvertible_mfderiv_iff_injective (I := HS) (I' := IE) rfl).2 hInjective
  rw [← hD] at hPos
  refine (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).2 ⟨D,hD,?_⟩
  rw [Manifold.Orientation.orientationAt_mk, Manifold.OrientationLift.orientationAt_eq,
    Manifold.OrientationLift.chartOrientation_eq_ite, Manifold.Orientation.orientationAt_model]
  change Orientation.map (Fin 2) D.toLinearEquiv B.orientation = B.orientation
  exact (Orientation.map_eq_iff_det_pos_of_card_eq_finrank B.orientation D.toLinearEquiv (by simp)).2 hPos

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceOrientationLift_of_positivePreferred
