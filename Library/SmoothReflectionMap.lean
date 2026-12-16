import ReflectionExtensionAssembly
import SmoothReflectionCongr
open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

noncomputable def smoothRep (u : halfSpaceSmoothSubmodule 0) : ReflectionPlane → ℝ := u.property.choose

theorem smoothRep_smooth (u : halfSpaceSmoothSubmodule 0) : ContDiff ℝ (⊤ : ℕ∞) (smoothRep u) :=
  u.property.choose_spec.1

theorem smoothRep_value (u : halfSpaceSmoothSubmodule 0) :
    Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)
      =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] smoothRep u := u.property.choose_spec.2

noncomputable def smoothReflection (u : halfSpaceSmoothSubmodule 0) :
    Wkp (volume : Measure ReflectionPlane) ⊤ 2 2 :=
  (smooth_class_has_reflection_extension u (smoothRep u) (smoothRep_smooth u) (smoothRep_value u)).choose

theorem smoothReflection_value (u : halfSpaceSmoothSubmodule 0) :
    Wkp.value 2 (smoothReflection u) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      reflectedValue (fun z => smoothRep u (WithLp.toLp 2 z)) :=
  (smooth_class_has_reflection_extension u (smoothRep u) (smoothRep_smooth u) (smoothRep_value u)).choose_spec.1

theorem smoothReflection_gradient (u : halfSpaceSmoothSubmodule 0) :
    Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (smoothReflection u))
      =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      reflectedGradient (fun z => smoothRep u (WithLp.toLp 2 z)) :=
  (smooth_class_has_reflection_extension u (smoothRep u) (smoothRep_smooth u) (smoothRep_value u)).choose_spec.2.1

theorem smoothReflection_hessian (u : halfSpaceSmoothSubmodule 0) :
    Wkp.iteratedGradient 1 (smoothReflection u)
      =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      reflectedHessian (fun z => smoothRep u (WithLp.toLp 2 z)) :=
  (smooth_class_has_reflection_extension u (smoothRep u) (smoothRep_smooth u) (smoothRep_value u)).choose_spec.2.2.1

theorem smoothReflection_restrict_value (u : halfSpaceSmoothSubmodule 0) :
    Wkp.value 2 (smoothReflection u) =ᵐ[(volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0)]
      Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2) :=
  (smooth_class_has_reflection_extension u (smoothRep u) (smoothRep_smooth u) (smoothRep_value u)).choose_spec.2.2.2

/-- The concrete reflection is additive in its globally defined product input. -/
theorem reflectedValue_add (f g : ℝ × ℝ → ℝ) :
    reflectedValue (f + g) = reflectedValue f + reflectedValue g := by
  funext x
  by_cases hx : 0 ≤ x.fst
  · simp [reflectedValue, normalReflection, Set.piecewise, hx]
  · simp [reflectedValue, normalReflection, Set.piecewise, normalReflectedBranch, hx]
    ring

theorem reflectedValue_smul (c : ℝ) (f : ℝ × ℝ → ℝ) :
    reflectedValue (c • f) = c • reflectedValue f := by
  funext x
  by_cases hx : 0 ≤ x.fst
  · simp [reflectedValue, normalReflection, Set.piecewise, hx]
  · simp [reflectedValue, normalReflection, Set.piecewise, normalReflectedBranch, hx]
    ring

/-- The canonical 3,-2 reflection on the dense smooth submodule. -/
noncomputable def smoothReflectionLinear : halfSpaceSmoothSubmodule 0 →ₗ[ℝ]
    Wkp (volume : Measure ReflectionPlane) ⊤ 2 2 where
  toFun := smoothReflection
  map_add' u v := by
    apply Wkp.ext 2
    apply Lp.ext
    have hrep : smoothRep (u + v) =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)]
        smoothRep u + smoothRep v := by
      filter_upwards [(smoothRep_value (u + v)).symm,
        Lp.coeFn_add (Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2))
          (Wkp.value 2 (v : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)),
        smoothRep_value u, smoothRep_value v] with x h0 h1 h2 h3
      simp only [Submodule.coe_add] at h0
      rw [Wkp.value_add] at h0
      rw [h0, h1, Pi.add_apply, h2, h3, Pi.add_apply]
    have hr := reflectedValue_congr_smooth (smoothRep_smooth (u+v)).continuous
      ((smoothRep_smooth u).add (smoothRep_smooth v)).continuous hrep
    rw [Wkp.value_add]
    filter_upwards [smoothReflection_value (u+v), hr, smoothReflection_value u, smoothReflection_value v,
      Lp.coeFn_add (Wkp.value 2 (smoothReflection u)) (Wkp.value 2 (smoothReflection v))] with x h0 h1 h2 h3 h4
    rw [h0, h1]
    change reflectedValue ((fun z => smoothRep u (WithLp.toLp 2 z)) +
      (fun z => smoothRep v (WithLp.toLp 2 z))) x = _
    rw [reflectedValue_add, Pi.add_apply, ← h2, ← h3, ← Pi.add_apply, ← h4]
  map_smul' c u := by
    apply Wkp.ext 2
    apply Lp.ext
    have hrep : smoothRep (c • u) =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)]
        c • smoothRep u := by
      filter_upwards [(smoothRep_value (c • u)).symm,
        Lp.coeFn_smul c (Wkp.value 2 (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2)),
        smoothRep_value u] with x h0 h1 h2
      simp only [Submodule.coe_smul] at h0
      rw [Wkp.value_smul] at h0
      rw [h0, h1, Pi.smul_apply, h2, Pi.smul_apply]
    have hr := reflectedValue_congr_smooth (smoothRep_smooth (c • u)).continuous
      ((smoothRep_smooth u).const_smul c).continuous hrep
    rw [Wkp.value_smul]
    filter_upwards [smoothReflection_value (c • u), hr, smoothReflection_value u,
      Lp.coeFn_smul c (Wkp.value 2 (smoothReflection u))] with x h0 h1 h2 h3
    rw [h0, h1]
    change reflectedValue (c • (fun z => smoothRep u (WithLp.toLp 2 z))) x = _
    rw [reflectedValue_smul, Pi.smul_apply, ← h2, ← Pi.smul_apply, ← h3]
    rfl

/-- On smooth classes the concrete reflected graph restricts to the original class. -/
theorem smoothReflectionLinear_restrict (u : halfSpaceSmoothSubmodule 0) :
    Wkp.restrictL (mu := (volume : Measure ReflectionPlane)) (p := (2 : ℝ≥0∞))
      (le_top : normalHalfSpace (E := ℝ) 0 ≤ ⊤) 2 (smoothReflectionLinear u) =
        (u : Wkp (volume : Measure ReflectionPlane) (normalHalfSpace (E := ℝ) 0) 2 2) := by
  apply Wkp.ext 2
  apply Lp.ext
  exact (Wkp.value_restrictL_ae (mu := (volume : Measure ReflectionPlane)) (p := 2)
    (le_top : normalHalfSpace (E := ℝ) 0 ≤ ⊤) 2 (smoothReflection u)).trans
      (smoothReflection_restrict_value u)

#print axioms smoothReflectionLinear_restrict
#print axioms smoothReflectionLinear
end PLaplaceGenus
