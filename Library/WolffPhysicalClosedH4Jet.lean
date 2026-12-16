import WolffDiscHalfDiscClosedH4Jet
import WolffAffineFrameRead

noncomputable section
set_option maxHeartbeats 1200000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A physical chart jet with wavelength-scaled coordinate derivatives.
Both value and derivative readings extend continuously to the closure. -/
structure PhysicalClosedH4Jet {Ω : Opens E} (V : Opens E) (h : ℝ) (u : ChartH Ω 4) where
  value : closure (V : Set E) → ℝ
  scaledDerivative : Fin 2 → closure (V : Set E) → ℝ
  continuous_value : Continuous value
  continuous_scaledDerivative : ∀ i, Continuous (scaledDerivative i)
  value_ae : (Wkp.value 4 u : E → ℝ) =ᵐ[(volume : Measure E).restrict V] closedJetExtend value
  scaledDerivative_ae : ∀ j,
    (fun x => h * chartDirectionalRead 3 (chartAxis j) u x) =ᵐ[(volume : Measure E).restrict V]
      closedJetExtend (scaledDerivative j)

def PhysicalClosedH4Jet.scaledDisplacement {Ω V : Opens E} {h : ℝ} {u : ChartH Ω 4}
    (J : PhysicalClosedH4Jet V h u) (x : closure (V : Set E)) : E :=
  J.value x • chartAxis 0 + ∑ i, J.scaledDerivative i x • chartAxis i

theorem PhysicalClosedH4Jet.continuous_scaledDisplacement {Ω V : Opens E} {h : ℝ}
    {u : ChartH Ω 4} (J : PhysicalClosedH4Jet V h u) : Continuous J.scaledDisplacement := by
  exact (J.continuous_value.smul continuous_const).add
    (continuous_finsetSum _ fun i _ => (J.continuous_scaledDerivative i).smul continuous_const)

theorem PhysicalClosedH4Jet.norm_scaledDisplacement_le {Ω V : Opens E} {h : ℝ}
    {u : ChartH Ω 4} (J : PhysicalClosedH4Jet V h u) (x : closure (V : Set E)) :
    ‖J.scaledDisplacement x‖ ≤ ‖J.value x‖ + ∑ i, ‖J.scaledDerivative i x‖ := by
  have haxis (i : Fin 2) : ‖chartAxis i‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
  unfold PhysicalClosedH4Jet.scaledDisplacement
  apply (norm_add_le _ _).trans
  rw [norm_smul, haxis 0, mul_one]
  apply add_le_add_right
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [norm_smul, haxis i, mul_one])

private theorem affineUndilation_mapsTo {U V : Opens E} (q : E) {h : ℝ} (hh : h ≠ 0)
    (hImage : affineDilation q h '' (U : Set E) = (V : Set E)) :
    MapsTo (affineUndilation q h) (V : Set E) U := by
  intro x hx
  change x ∈ (V : Set E) at hx
  rw [← hImage] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (affineUndilation_leftInverse q hh y).symm ▸ hy

private theorem affineUndilation_mapsTo_closure {U V : Opens E} (q : E) {h : ℝ} (hh : h ≠ 0)
    (hImage : affineDilation q h '' (U : Set E) = (V : Set E)) :
    MapsTo (affineUndilation q h) (closure (V : Set E)) (closure (U : Set E)) := by
  intro x hx
  have h₁ := image_closure_subset_closure_image
    (s := (V : Set E)) (contDiff_affineUndilation q h).continuous (mem_image_of_mem _ hx)
  exact closure_mono (MapsTo.image_subset (affineUndilation_mapsTo q hh hImage)) h₁

/-- Affine undilation carries the closed reference jet to the physical
patch. Its first-derivative coordinates are exactly h times the physical
weak derivatives. -/
theorem exists_physicalClosedH4Jet_of_affine
    {U V Ω : Opens E} (hV : V ≤ Ω) (q : E) {h : ℝ} (hh : 0 < h)
    (hImage : affineDilation q h '' (U : Set E) = (V : Set E))
    (u : ChartH Ω 4) (w : ChartH U 4)
    (hw : AffineWkpRead (affineDilation q h) h 4 (Wkp.restrictL hV 4 u) w)
    (J : ClosedH4Jet U w) {B : ℝ}
    (hB : ∀ x, ‖J.value x‖ + ∑ i, ‖J.axisDerivative i x‖ ≤ B) :
    ∃ F : PhysicalClosedH4Jet V h u, ∀ x,
      ‖F.value x‖ + ∑ i, ‖F.scaledDerivative i x‖ ≤ B := by
  let T (x : closure (V : Set E)) : closure (U : Set E) :=
    ⟨affineUndilation q h x, affineUndilation_mapsTo_closure q hh.ne' hImage x.property⟩
  have hT : Continuous T :=
    ((contDiff_affineUndilation q h).continuous.comp continuous_subtype_val).subtype_mk _
  have hRead (f : closure (U : Set E) → ℝ) :
      closedJetExtend f =ᵐ[(volume : Measure E).restrict U]
        closedJetExtend (f ∘ T) ∘ affineDilation q h := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hTx : affineDilation q h x ∈ (V : Set E) := hImage ▸ mem_image_of_mem _ hx
    rw [closedJetExtend_apply_of_mem f ⟨x, subset_closure hx⟩]
    change f ⟨x, subset_closure hx⟩ =
      closedJetExtend (f ∘ T) (affineDilation q h x)
    rw [closedJetExtend_apply_of_mem (f ∘ T) ⟨_, subset_closure hTx⟩]
    change f ⟨x, subset_closure hx⟩ = f (T ⟨affineDilation q h x, subset_closure hTx⟩)
    congr 1
    apply Subtype.ext
    exact (affineUndilation_leftInverse q hh.ne' x).symm
  have hu :
      (Wkp.value 4 w : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
        (Wkp.value 4 u : E → ℝ) ∘ affineDilation q h :=
    hw.value.trans (eventuallyEq_comp_affineDilation_cover q h hh.ne' hImage
      (Wkp.value_restrictL_ae hV 4 u))
  have hv := eventuallyEq_of_affineDilation_image q h hh hImage
    (hu.symm.trans (J.value_ae.trans (hRead J.value)))
  have hd (j : Fin 2) : (fun x => h * chartDirectionalRead 3 (chartAxis j) u (affineDilation q h x))
      =ᵐ[(volume : Measure E).restrict U] closedJetExtend (J.axisDerivative j ∘ T) ∘ affineDilation q h := by
    have hWeak := hw.chartDirectionalRead_ae (chartAxis j)
    have hR := eventuallyEq_comp_affineDilation_cover q h hh.ne' hImage
      (chartDirectionalRead_restrictL_ae hV 3 (chartAxis j) u)
    have hR' := hR.mono fun x hx => congrArg (h * ·) hx
    exact (hWeak.trans hR').symm.trans ((J.axisDerivative_ae j).trans (hRead (J.axisDerivative j)))
  have hDeriv (j : Fin 2) := eventuallyEq_of_affineDilation_image q h hh hImage
    (f := fun x => h * chartDirectionalRead 3 (chartAxis j) u x) (hd j)
  exact ⟨⟨J.value ∘ T, fun j => J.axisDerivative j ∘ T, J.continuous_value.comp hT,
    fun j => (J.continuous_axisDerivative j).comp hT, hv, hDeriv⟩, fun x => hB (T x)⟩

#print axioms exists_physicalClosedH4Jet_of_affine
end PLaplaceGenus.Wolff
