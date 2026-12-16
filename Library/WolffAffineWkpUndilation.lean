import WolffAffineWkpNorm

noncomputable section

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 195000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem affineDilation_eventuallyEq_comp
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : h ≠ 0)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    {F : Type*} {f g : E → F}
    (hfg : f =ᵐ[(volume : Measure E).restrict V] g) :
    (f ∘ affineDilation x₀ h) =ᵐ[(volume : Measure E).restrict U]
      g ∘ affineDilation x₀ h := by
  let T := affineDilation x₀ h
  let ν := (volume : Measure E).restrict U
  let m := ENNReal.ofReal (h ^ 2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hh)).ne'
  have heq : Measure.map T (m • ν) = (volume : Measure E).restrict V := by
    rw [affineDilation_volume_image x₀ h hh U U.isOpen.measurableSet, hImage]
  have hfg' : f =ᵐ[Measure.map T (m • ν)] g := heq.symm ▸ hfg
  exact (Measure.ae_ennreal_smul_measure_iff hm).mp (ae_of_ae_map
    (contDiff_affineDilation x₀ h).continuous.measurable.aemeasurable hfg')

private theorem affineUndilation_eq_inverseAffineDilation (x₀ : E) (h : ℝ) :
    affineUndilation x₀ h = affineDilation (-(h⁻¹ • x₀)) h⁻¹ := by
  funext x
  change h⁻¹ • (x - x₀) = -(h⁻¹ • x₀) + h⁻¹ • x
  rw [smul_sub, sub_eq_add_neg, add_comm]

private theorem affineUndilation_image
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : h ≠ 0)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E)) :
    affineUndilation x₀ h '' (V : Set E) = (U : Set E) := by
  let T := affineDilation x₀ h
  let S := affineUndilation x₀ h
  have hLeft : LeftInverse S T := affineUndilation_leftInverse x₀ hh
  have hRight : RightInverse S T := affineUndilation_rightInverse x₀ hh
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hx : y ∈ T '' (U : Set E) := hImage.symm ▸ hy
    obtain ⟨z, hz, rfl⟩ := hx
    change S (T z) ∈ (U : Set E)
    exact (hLeft z).symm ▸ hz
  · intro x hx
    have hT : T x ∈ (V : Set E) := hImage ▸ mem_image_of_mem T hx
    exact ⟨T x, hT, hLeft x⟩

private theorem affineWkpRead_of_undilation
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : h ≠ 0)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    {k : ℕ} {u : AffineSobolevSpace V k} {v : AffineSobolevSpace U k}
    (hRead : AffineWkpRead (affineUndilation x₀ h) h⁻¹ k v u) :
    AffineWkpRead (affineDilation x₀ h) h k u v := by
  let T := affineDilation x₀ h
  let S := affineUndilation x₀ h
  let ν := (volume : Measure E).restrict U
  have hLeft : LeftInverse S T := affineUndilation_leftInverse x₀ hh
  induction k with
  | zero =>
    have hRead' : (Wkp.value 0 u : E → ℝ) =ᵐ[(volume : Measure E).restrict V]
        fun y => Wkp.value 0 v (S y) := hRead
    have hcomp := affineDilation_eventuallyEq_comp x₀ h hh hImage hRead'
    change (Wkp.value 0 v : E → ℝ) =ᵐ[ν] fun x => Wkp.value 0 u (T x)
    filter_upwards [hcomp] with x hx
    change Wkp.value 0 u (T x) = Wkp.value 0 v (S (T x)) at hx
    rw [hLeft x] at hx
    exact hx.symm
  | succ k ih =>
    refine ⟨?_, ih hRead.2⟩
    have hRead' : (Wkp.iteratedGradient k u : E → IteratedGradient E k) =ᵐ[(volume : Measure E).restrict V]
        fun y => h⁻¹ ^ (k + 1) • Wkp.iteratedGradient k v (S y) := hRead.1
    have hcomp := affineDilation_eventuallyEq_comp x₀ h hh hImage hRead'
    filter_upwards [hcomp] with x hx
    change Wkp.iteratedGradient k u (T x) =
      h⁻¹ ^ (k + 1) • Wkp.iteratedGradient k v (S (T x)) at hx
    rw [hLeft x] at hx
    change Wkp.iteratedGradient k v x = h ^ (k + 1) • Wkp.iteratedGradient k u (T x)
    rw [hx, smul_smul, ← mul_pow, mul_inv_cancel₀ hh, one_pow, one_smul]

/-- Return a rescaled Sobolev function to the physical chart. Every weak
derivative is recovered exactly through the affine readout, and the
physical semiclassical squared norm equals h² times the rescaled one. -/
theorem exists_affineUndilationWkp_semiclassicalNormSq
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    (k : ℕ) (v : AffineSobolevSpace U k) :
    ∃ u : AffineSobolevSpace V k,
      AffineWkpRead (affineUndilation x₀ h) h⁻¹ k v u ∧
      AffineWkpRead (affineDilation x₀ h) h k u v ∧
      semiclassicalWkpNormSq h k u = h ^ 2 * ‖v‖ ^ 2 := by
  have hImg : affineDilation (-(h⁻¹ • x₀)) h⁻¹ '' (V : Set E) = (U : Set E) := by
    rw [← affineUndilation_eq_inverseAffineDilation]
    exact affineUndilation_image x₀ h hh.ne' hImage
  obtain ⟨u, hu⟩ := exists_affineWkpRead (-(h⁻¹ • x₀)) h⁻¹
    (inv_ne_zero hh.ne') hImg k v
  rw [← affineUndilation_eq_inverseAffineDilation] at hu
  have hRead := affineWkpRead_of_undilation x₀ h hh.ne' hImage hu
  exact ⟨u, hu, hRead, (hRead.semiclassicalNormSq x₀ h hh hImage).symm⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_affineUndilationWkp_semiclassicalNormSq
