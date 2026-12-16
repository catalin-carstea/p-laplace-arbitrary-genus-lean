import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Bornology NormedSpace
open scoped NNReal

namespace PLaplaceGenus

private theorem isClosed_weakImage {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hs : IsClosed s) (hc : Convex ℝ s) :
    IsClosed (toWeakSpace ℝ V '' s) := by
  have h := hc.toWeakSpace_closure ℝ
  rw [hs.closure_eq] at h
  rw [h]
  exact isClosed_closure

/-- Direct method with one bounded sublevel. Reflexivity is given in the
canonical form of surjectivity of the embedding in the continuous bidual. -/
theorem exists_isMinOn_of_reflexive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hreflexive : Function.Surjective (inclusionInDoubleDual ℝ V))
    {fiber : Set V} (hfiber : IsClosed fiber) (hconvex : Convex ℝ fiber)
    {lift : V} (hlift : lift ∈ fiber) (energy : V → ℝ)
    (hcontinuous : Continuous energy) (henergy : ConvexOn ℝ Set.univ energy)
    (hbounded : IsBounded (fiber ∩ {u | energy u ≤ energy lift})) :
    ∃ u ∈ fiber, IsMinOn energy fiber u := by
  let e := toWeakSpace ℝ V
  let sublevel := fiber ∩ {u | energy u ≤ energy lift}
  let S := e '' sublevel
  have hsubconvex (r : ℝ) : Convex ℝ {u | energy u ≤ r} := by
    simpa only [Set.mem_univ, true_and] using henergy.convex_le r
  have hs_closed : IsClosed S := isClosed_weakImage
    (hfiber.inter (isClosed_le hcontinuous continuous_const)) (hconvex.inter (hsubconvex _))
  have hs_bound : IsBounded (e ⁻¹' S) := by
    simpa only [S, e, preimage_image_eq _ (toWeakSpace ℝ V).injective] using hbounded
  have hweak_surj : Function.Surjective (inclusionInDoubleDualWeak ℝ V) := by
    intro L
    obtain ⟨v, hv⟩ := hreflexive L.toStrongDual
    refine ⟨e v, ?_⟩
    change StrongDual.toWeakDual (inclusionInDoubleDual ℝ V v) = L
    rw [hv, WeakDual.toWeakDual_toStrongDual]
  have hs_compact : IsCompact S := by
    have hc := isCompact_closure_of_isBounded ℝ V S hs_bound (by
      intro x _
      exact hweak_surj x)
    simpa only [hs_closed.closure_eq] using hc
  have hnonempty : S.Nonempty := ⟨e lift, lift, ⟨hlift, show energy lift ≤ energy lift from le_rfl⟩, rfl⟩
  have hsc : LowerSemicontinuous (fun x => energy (e.symm x)) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    have h : (fun x => energy (e.symm x)) ⁻¹' Iic y = e '' {u | energy u ≤ y} := by
      ext x
      constructor
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨u, hu, rfl⟩
        simpa only [mem_preimage, mem_Iic, e.symm_apply_apply] using (show energy u ≤ y from hu)
    rw [h]
    exact isClosed_weakImage (isClosed_le hcontinuous continuous_const) (hsubconvex _)
  obtain ⟨_, ⟨u, hu, rfl⟩, hmin⟩ := (hsc.lowerSemicontinuousOn S).exists_isMinOn hnonempty hs_compact
  refine ⟨u, hu.1, ?_⟩
  intro w hw
  change energy u ≤ energy w
  by_cases he : energy w ≤ energy lift
  · have hle : energy (e.symm (e u)) ≤ energy (e.symm (e w)) :=
      hmin (show e w ∈ S from ⟨w, ⟨hw, he⟩, rfl⟩)
    simpa only [e.symm_apply_apply] using hle
  · exact hu.2.trans (le_of_not_ge he)

/-- A Poincaré estimate closes the affine range of gradients. A continuous
convex energy then attains its minimum there by the direct method. -/
theorem exists_minimizer_on_affine_gradient {Z F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hreflexive : Function.Surjective (inclusionInDoubleDual ℝ F))
    (gradient : Z →L[ℝ] F) {C : ℝ≥0}
    (hpoincare : ∀ z, ‖z‖ ≤ (C : ℝ) * ‖gradient z‖)
    (a : F) (energy : F → ℝ)
    (hcontinuous : Continuous energy) (hconvex : ConvexOn ℝ Set.univ energy)
    (hbounded : IsBounded {v | energy v ≤ energy a}) :
    ∃ z : Z, ∀ w : Z, energy (a + gradient z) ≤ energy (a + gradient w) := by
  let fiber := Set.range (fun z => a + gradient z)
  have hclosedGrad : IsClosed (Set.range gradient) :=
    (gradient.antilipschitz_of_bound hpoincare).isClosed_range gradient.uniformContinuous
  have hclosed : IsClosed fiber := by
    have h : fiber = (fun v => v - a) ⁻¹' Set.range gradient := by
      ext v
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, by simp⟩
      · rintro ⟨z, hz⟩
        refine ⟨z, ?_⟩
        change gradient z = v - a at hz
        change a + gradient z = v
        rw [hz]
        abel
    rw [h]
    exact hclosedGrad.preimage (continuous_id.sub continuous_const)
  have hfiberConvex : Convex ℝ fiber := by
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ r s _ _ hrs
    refine ⟨r • z + s • w, ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have ha : r • a + s • a = a := by rw [← add_smul, hrs, one_smul]
    nth_rw 1 [← ha]
    abel
  have hin : a ∈ fiber := ⟨0, by simp⟩
  obtain ⟨_, ⟨z, rfl⟩, hmin⟩ := exists_isMinOn_of_reflexive hreflexive hclosed hfiberConvex hin
    energy hcontinuous hconvex (hbounded.subset Set.inter_subset_right)
  exact ⟨z, fun w => hmin (show a + gradient w ∈ fiber from ⟨w, rfl⟩)⟩

/-- Minimize a power of the gradient norm over a prescribed trace fiber.
The complete space `Z` represents zero-trace functions, `gradient` is
their differential, and `a` is the differential of a fixed lift. The
Poincaré bound makes the set of competing gradients closed. -/
theorem exists_minimal_gradient_energy {Z F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hreflexive : Function.Surjective (inclusionInDoubleDual ℝ F))
    (gradient : Z →L[ℝ] F) {C : ℝ≥0}
    (hpoincare : ∀ z, ‖z‖ ≤ (C : ℝ) * ‖gradient z‖)
    (a : F) {p : ℝ} (hp : 0 < p) :
    ∃ z : Z, ∀ w : Z, ‖a + gradient z‖ ^ p / p ≤ ‖a + gradient w‖ ^ p / p := by
  have hbounded : IsBounded {v : F | ‖v‖ ≤ ‖a‖} := by
    refine Metric.isBounded_closedBall.subset (t := Metric.closedBall 0 ‖a‖) ?_
    intro v hv
    simpa only [Metric.mem_closedBall, dist_zero_right] using (show ‖v‖ ≤ ‖a‖ from hv)
  obtain ⟨z, hz⟩ := exists_minimizer_on_affine_gradient hreflexive gradient hpoincare a
    norm continuous_norm (convexOn_norm convex_univ) hbounded
  exact ⟨z, fun w => div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (hz w) hp.le) hp.le⟩

end PLaplaceGenus
