import ReflectionScalarLp
import ReflectionCanonicalGraph
import ReflectionDerivativeScaling
open MeasureTheory Set
open scoped ENNReal
namespace PLaplaceGenus

/-- The actual reflected value is the two-scale scalar paste. -/
theorem normalReflection_eq_twoScale (u : ℝ × ℝ → ℝ) :
    twoScaleScalar u 3 (-2) = normalReflection u := by
  funext z
  by_cases hz : 0 < z.1
  · simp [twoScaleScalar, normalReflection, hz, le_of_lt hz]
  · by_cases he : z.1 = 0
    · have hz0 : z = (0, z.2) := by ext <;> simp [he]
      rw [hz0] at *
      simp [twoScaleScalar, normalReflection]
      ring
    · have hn : ¬ 0 ≤ z.1 := not_le_of_gt (lt_of_le_of_ne (le_of_not_gt hz) he)
      simp [twoScaleScalar, normalReflection, normalReflectedBranch, normalScale, hz, hn]
      ring

/-- L² of the actual reflected value, with the concrete sharp bound obtained from
its coefficients 3 and -2. -/
theorem reflectedValue_memLp (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hpos : Integrable (fun z => u z ^ 2) ((volume.restrict (Ioi 0)).prod volume)) :
    MemLp (reflectedValue u) 2 ((volume : Measure ReflectionPlane).restrict (⊤ : TopologicalSpace.Opens ReflectionPlane)) := by
  obtain ⟨h, _⟩ := twoScaleScalar_memLp_bound u hu.continuous 3 (-2) hpos
  have heq := normalReflection_eq_twoScale u
  rw [heq] at h
  have ht := h.comp_measurePreserving (WithLp.volume_preserving_ofLp ℝ ℝ)
  convert ht using 1
  · rfl
  · simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

/-- Both coordinate derivatives of the reflected function belong to L²,
provided the two original first derivatives are L² on the positive half-plane. -/
theorem reflectedGradient_memLp (u : ℝ × ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (h0 : Integrable (fun z => directionalDeriv (1,0) u z ^ 2) ((volume.restrict (Ioi 0)).prod volume))
    (h1 : Integrable (fun z => directionalDeriv (0,1) u z ^ 2) ((volume.restrict (Ioi 0)).prod volume)) :
    MemLp (reflectedGradient u) 2 ((volume : Measure ReflectionPlane).restrict (⊤ : TopologicalSpace.Opens ReflectionPlane)) := by
  obtain ⟨hm0, _⟩ := twoScaleScalar_memLp_bound (directionalDeriv (1,0) u)
    (directionalDeriv_smooth (1,0) u hu).continuous (-3) 4 h0
  obtain ⟨hm1, _⟩ := twoScaleScalar_memLp_bound (directionalDeriv (0,1) u)
    (directionalDeriv_smooth (0,1) u hu).continuous 3 (-2) h1
  have he0 : twoScaleScalar (directionalDeriv (1,0) u) (-3) 4 =
      directionalDeriv (1,0) (normalReflection u) := by
    rw [normalReflection_directional_piecewise u hu]
    funext z
    by_cases hz : 0 < z.1
    · simp [twoScaleScalar, hz]
    · simpa [twoScaleScalar, hz] using (normalReflectedBranch_normal_first u hu z).symm
  have he1 : twoScaleScalar (directionalDeriv (0,1) u) 3 (-2) =
      directionalDeriv (0,1) (normalReflection u) := by
    rw [normalReflection_directional_piecewise u hu]
    funext z
    by_cases hz : 0 < z.1
    · simp [twoScaleScalar, hz]
    · have hh := (normalReflectedBranch_tangential_first u hu 1 z).symm
      simp [twoScaleScalar, hz]
      linarith
  rw [he0] at hm0
  rw [he1] at hm1
  have hp : MemLp (fun z => (directionalDeriv (1,0) (normalReflection u) z,
      directionalDeriv (0,1) (normalReflection u) z)) 2 (volume : Measure (ℝ × ℝ)) :=
    MemLp.of_fst_snd ⟨hm0, hm1⟩
  have ht := hp.comp_measurePreserving (WithLp.volume_preserving_ofLp ℝ ℝ)
  have hc := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp_memLp' ht
  convert hc using 1
  · rfl
  · simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]

#print axioms reflectedGradient_memLp
#print axioms reflectedValue_memLp
end PLaplaceGenus
