import HalfSpaceRelativeInverse
import HalfSpaceFlowTransverse
import HalfSpaceFlowNormalSign
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace PLaplaceGenus

open TauCeti.HalfSpaceExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump (ℝ × E)]

/-- A C¹ ambient representative of a smooth one-sided transverse flow has
a local inverse smooth up to the boundary, with source and target cut by
the same half-space. -/
theorem exists_halfSpaceBoundaryInverse {F : (ℝ × E) → ℝ × E} {p : E} {b : ℝ × E}
    {U : Set (ℝ × E)} (hU : IsOpen U) (hp : (0, p) ∈ U)
    (hF : ContDiffAt ℝ 1 F (0, p))
    (hFsm : ContDiffOn ℝ ∞ F (upperHalfSpace E ∩ U))
    (hzero : ∀ x, F (0, x) = (0, x))
    (ht : HasDerivAt (fun t ↦ F (t, p)) b 0) (hb : 0 < b.1) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      (e : (ℝ × E) → ℝ × E) = F ∧ (0, p) ∈ e.source ∧
      e.source ⊆ U ∧
      (∀ x ∈ e.source, x ∈ upperHalfSpace E ↔ e x ∈ upperHalfSpace E) ∧
      ContDiffOn ℝ ∞ e.symm (upperHalfSpace E ∩ e.target) := by
  let σ := ContinuousLinearEquiv.prodComm ℝ E ℝ
  let F' := F ∘ σ
  have hF' : ContDiffAt ℝ 1 F' (p, 0) := hF.comp (p, 0) σ.contDiff.contDiffAt
  obtain ⟨L, hL, -⟩ := boundaryFlow_hasFDerivAt_equiv (Φ := F')
    (hF'.differentiableAt one_ne_zero) hzero ht hb.ne'
  let A := σ.symm.trans L
  have hA : HasFDerivAt F A.toContinuousLinearMap (0, p) := by
    have h := hL.comp (0, p) σ.symm.toContinuousLinearMap.hasFDerivAt
    convert h using 1
    · funext x
      change F x = F (σ (σ.symm x))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    · rfl
  have hside : ∀ᶠ x in 𝓝 ((0, p) : ℝ × E), x ∈ upperHalfSpace E ↔
      F x ∈ upperHalfSpace E := by
    have hs := eventually_halfSpaceFlow_normal_sign hF' hzero ht hb
    have hlt : Tendsto σ.symm (𝓝 ((0, p) : ℝ × E)) (𝓝 (p, 0)) :=
      σ.symm.continuous.continuousAt
    filter_upwards [hlt.eventually hs] with u hu
    change 0 ≤ u.1 ↔ 0 ≤ (F (σ (σ.symm u))).1 at hu
    rw [σ.apply_symm_apply] at hu
    simpa only [mem_upperHalfSpace] using hu
  have hAi : A.toContinuousLinearMap.IsInvertible := ⟨A, rfl⟩
  have hlin : ∀ᶠ x in 𝓝 ((0, p) : ℝ × E), (fderiv ℝ F x).IsInvertible :=
    (hF.continuousAt_fderiv one_ne_zero).eventually
      (hA.fderiv ▸ hAi.eventually_nhds)
  have hC := hF.eventually (by simp)
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp
    (inter_mem (hside.and (hlin.and hC)) (hU.mem_nhds hp))
  let e₀ := hF.toOpenPartialHomeomorph F hA one_ne_zero
  let e := e₀.restr V
  have hs : e.source = e₀.source ∩ V := e₀.restr_source' V hV
  have hE : (e : (ℝ × E) → ℝ × E) = F := hF.toOpenPartialHomeomorph_coe hA one_ne_zero
  have hderiv : ∀ x ∈ e.source, ∃ B : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt e B.toContinuousLinearMap x := by
    intro x hx
    have hxV : x ∈ V := (show x ∈ e₀.source ∩ V by rwa [← hs]).2
    obtain ⟨-, ⟨B, hBx⟩, hxC⟩ := (hVsub hxV).1
    refine ⟨B, ?_⟩
    rw [hE, hBx]
    exact (hxC.differentiableAt one_ne_zero).hasFDerivAt
  have hside' : ∀ x ∈ e.source, x ∈ upperHalfSpace E ↔ e x ∈ upperHalfSpace E := by
    intro x hx
    have hxV : x ∈ V := (show x ∈ e₀.source ∩ V by rwa [← hs]).2
    rw [hE]
    exact (hVsub hxV).1.1
  have hsub : e.source ⊆ U := by
    rw [hs]
    exact fun _ hx ↦ (hVsub hx.2).2
  refine ⟨e, hE, ?_, hsub, hside', contDiffOn_halfSpace_inverse e hderiv hside' ?_⟩
  · rw [hs]
    exact ⟨hF.mem_toOpenPartialHomeomorph_source hA one_ne_zero, hpV⟩
  · rw [hE]
    exact hFsm.mono (inter_subset_inter_right _ hsub)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpaceBoundaryInverse
