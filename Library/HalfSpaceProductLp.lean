import ReflectionSmoothExtension
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- Transport a square-integrable scalar field from the canonical half-space to
the corresponding normal-first product half-plane. -/
theorem halfSpace_product_memLp (f : ReflectionPlane → ℝ)
    (hf : MemLp f 2 ((volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0))) :
    MemLp (fun z : ℝ × ℝ => f (WithLp.toLp 2 z)) 2
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hpre : (WithLp.toLp 2 : ℝ × ℝ → ReflectionPlane) ⁻¹'
      (normalHalfSpace (E := ℝ) 0 : Set ReflectionPlane) = Ioi (0 : ℝ) ×ˢ univ := by
    ext z
    simp [mem_normalHalfSpace]
  have hp := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage
    (normalHalfSpace (E := ℝ) 0).isOpen.measurableSet
  rw [hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at hp
  have hm := hf.comp_measurePreserving hp
  convert hm using 1
  rfl

/-- An L² half-space field gives an integrable square in product coordinates. -/
theorem halfSpace_product_integrable_sq (f : ReflectionPlane → ℝ)
    (hf : MemLp f 2 ((volume : Measure ReflectionPlane).restrict (normalHalfSpace (E := ℝ) 0))) :
    Integrable (fun z : ℝ × ℝ => (f (WithLp.toLp 2 z)) ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
  have h := (halfSpace_product_memLp f hf).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  simpa only [Real.norm_eq_abs, sq_abs] using h

#print axioms halfSpace_product_memLp
#print axioms halfSpace_product_integrable_sq
end PLaplaceGenus
