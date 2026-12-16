import ReflectionSmoothClass
open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- Globally continuous representatives agreeing almost everywhere on the
positive half-space have the same two-scale reflection almost everywhere. -/
theorem reflectedValue_congr_smooth {f g : ReflectionPlane → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) 0)] g) :
    reflectedValue (fun z => f (WithLp.toLp 2 z)) =ᵐ[(volume : Measure ReflectionPlane).restrict (⊤ : Opens ReflectionPlane)]
      reflectedValue (fun z => g (WithLp.toLp 2 z)) := by
  have heq := Measure.eqOn_open_of_ae_eq hfg (normalHalfSpace (E := ℝ) 0).isOpen
    hf.continuousOn hg.continuousOn
  have hzero : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ 0 := by
    exact ae_iff.mpr (by simp)
  have hp : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.1 ≠ 0 := by
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hzero
  have hplane := (WithLp.volume_preserving_ofLp ℝ ℝ).quasiMeasurePreserving.tendsto_ae.eventually hp
  have hplane' : ∀ᵐ x ∂(volume : Measure ReflectionPlane), x.ofLp.1 ≠ 0 := by
    convert hplane using 1
  rw [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [hplane'] with x hx
  by_cases hxpos : 0 < x.ofLp.1
  · have hxmem : x ∈ normalHalfSpace (E := ℝ) 0 := (mem_normalHalfSpace 0 x).2 hxpos
    change normalReflection (fun z => f (WithLp.toLp 2 z)) x.ofLp =
      normalReflection (fun z => g (WithLp.toLp 2 z)) x.ofLp
    rw [normalReflection, normalReflection]
    rw [Set.piecewise_eq_of_mem _ _ _ (le_of_lt hxpos),
      Set.piecewise_eq_of_mem _ _ _ (le_of_lt hxpos)]
    simpa only [WithLp.toLp_ofLp] using heq hxmem
  · have hxneg : x.ofLp.1 < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx
    have hmem1 : WithLp.toLp 2 (-x.ofLp.1, x.ofLp.2) ∈ normalHalfSpace (E := ℝ) 0 :=
      (mem_normalHalfSpace 0 _).2 (by change 0 < -x.ofLp.1; linarith)
    have hmem2 : WithLp.toLp 2 (-(2*x.ofLp.1), x.ofLp.2) ∈ normalHalfSpace (E := ℝ) 0 :=
      (mem_normalHalfSpace 0 _).2 (by change 0 < -(2*x.ofLp.1); linarith)
    have h1 := heq hmem1
    have h2 := heq hmem2
    change normalReflection (fun z => f (WithLp.toLp 2 z)) x.ofLp =
      normalReflection (fun z => g (WithLp.toLp 2 z)) x.ofLp
    rw [normalReflection, normalReflection]
    rw [Set.piecewise_eq_of_notMem _ _ _ (not_le_of_gt hxneg),
      Set.piecewise_eq_of_notMem _ _ _ (not_le_of_gt hxneg)]
    have hs1 : normalScale ℝ (-1) x.ofLp = (-x.ofLp.1, x.ofLp.2) := by simp [normalScale]
    have hs2 : normalScale ℝ (-2) x.ofLp = (-(2*x.ofLp.1), x.ofLp.2) := by
      apply Prod.ext <;> simp [normalScale]
    simp only [normalReflectedBranch, hs1, hs2]
    rw [h1, h2]


#print axioms reflectedValue_congr_smooth
end PLaplaceGenus
