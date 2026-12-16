import WolffAffineDilation
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Exact scaling of every classical derivative of a locally smooth
coefficient under the affine chart rescaling. -/
theorem iteratedFDeriv_comp_affineDilation_on
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) {f : E → F} (hf : ContDiffOn ℝ ∞ f S)
    (q : E) (h : ℝ) (n : ℕ) {x : E} (hx : affineDilation q h x ∈ S) :
    iteratedFDeriv ℝ n (f ∘ affineDilation q h) x =
      h ^ n • iteratedFDeriv ℝ n f (affineDilation q h x) := by
  let A (z : E) := q + z
  let L : E →L[ℝ] E := h • ContinuousLinearMap.id ℝ E
  let V := A ⁻¹' S
  let U := L ⁻¹' V
  have hA : ContDiff ℝ ∞ A := contDiff_const.add contDiff_id
  have hV : IsOpen V := hS.preimage hA.continuous
  have hU : IsOpen U := hV.preimage L.continuous
  have hxV : L x ∈ V := hx
  have hxU : x ∈ U := hxV
  have hShift : ContDiffOn ℝ ∞ (f ∘ A) V :=
    hf.comp hA.contDiffOn (mapsTo_preimage A S)
  have hComp : ContDiffOn ℝ ∞ ((f ∘ A) ∘ L) U :=
    hShift.comp L.contDiff.contDiffOn (mapsTo_preimage L V)
  have hDeriv := L.iteratedFDerivWithin_comp_right hShift hV.uniqueDiffOn hU.uniqueDiffOn hxV
    (i := n) (by simp)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hComp.contDiffAt (hU.mem_nhds hxU)).of_le (by simp)) hxU,
    iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn
      ((hShift.contDiffAt (hV.mem_nhds hxV)).of_le (by simp)) hxV] at hDeriv
  have hShiftD : iteratedFDeriv ℝ n (f ∘ A) (L x) =
      iteratedFDeriv ℝ n f (affineDilation q h x) :=
    iteratedFDeriv_comp_add_left n q (L x)
  rw [hShiftD] at hDeriv
  rw [show f ∘ affineDilation q h = (f ∘ A) ∘ L from rfl, hDeriv]
  ext m
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply]
  change iteratedFDeriv ℝ n f (affineDilation q h x) (fun i => h • m i) =
    h ^ n • iteratedFDeriv ℝ n f (affineDilation q h x) m
  rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The semiclassical derivative weight equals the ordinary rescaled
derivative norm. -/
theorem norm_iteratedFDeriv_comp_affineDilation_on
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} (hS : IsOpen S) {f : E → F} (hf : ContDiffOn ℝ ∞ f S)
    (q : E) (h : ℝ) (hh : 0 ≤ h) (n : ℕ) {x : E} (hx : affineDilation q h x ∈ S) :
    ‖iteratedFDeriv ℝ n (f ∘ affineDilation q h) x‖ =
      h ^ n * ‖iteratedFDeriv ℝ n f (affineDilation q h x)‖ := by
  rw [iteratedFDeriv_comp_affineDilation_on hS hf q h n hx, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hh _)]

/-- A derivative along a fixed coordinate direction uses one further
Fréchet derivative, with no extra factor for unit directions. -/
theorem norm_iteratedFDeriv_directional_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (v : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have hd : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h := norm_iteratedFDerivWithin_clm_apply_const
    (c := v) hd.contDiffWithinAt uniqueDiffOn_univ (mem_univ x) le_rfl
  rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, norm_iteratedFDeriv_fderiv] at h
  exact h

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.iteratedFDeriv_comp_affineDilation_on
#print axioms PLaplaceGenus.Wolff.norm_iteratedFDeriv_comp_affineDilation_on
#print axioms PLaplaceGenus.Wolff.norm_iteratedFDeriv_directional_le
