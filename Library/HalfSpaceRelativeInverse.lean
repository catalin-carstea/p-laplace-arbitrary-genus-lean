import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace PLaplaceGenus

open TauCeti.HalfSpaceExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [HasContDiffBump (ℝ × E)]

/-- A smooth relative map whose ambient inverse exists to first order has a
smooth relative inverse, provided the ambient map respects the half-space. -/
theorem contDiffOn_halfSpace_inverse (e : OpenPartialHomeomorph (ℝ × E) (ℝ × E))
    (hderiv : ∀ x ∈ e.source, ∃ A : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt e A.toContinuousLinearMap x)
    (hside : ∀ x ∈ e.source, x ∈ upperHalfSpace E ↔ e x ∈ upperHalfSpace E)
    (hsm : ContDiffOn ℝ ∞ e (upperHalfSpace E ∩ e.source)) :
    ContDiffOn ℝ ∞ e.symm (upperHalfSpace E ∩ e.target) := by
  intro y hy
  let x := e.symm y
  have hxS : x ∈ e.source := e.map_target hy.2
  have hxy : e x = y := e.right_inv hy.2
  have hxH : x ∈ upperHalfSpace E := (hside x hxS).2 (by rw [hxy]; exact hy.1)
  obtain ⟨A, hA⟩ := hderiv x hxS
  refine contDiffWithinAt_infty.2 fun k ↦ ?_
  have hExt : ∃ g : (ℝ × E) → ℝ × E, ContDiffAt ℝ (k + 1 : ℕ) g x ∧
      g =ᶠ[𝓝[upperHalfSpace E] x] e := by
    rcases hx : x with ⟨t, p⟩
    have ht : 0 ≤ t := mem_upperHalfSpace.mp (hx ▸ hxH)
    rcases ht.eq_or_lt with hzero | hpos
    · subst t
      have hs : ((0 : ℝ), p) ∈ e.source := hx ▸ hxS
      obtain ⟨g, hg, heq⟩ := exists_local_contDiff_extension_halfSpace (k + 1) e
        e.open_source (hsm.of_le (by simp)) p hs
      refine ⟨g, hx ▸ hg.contDiffAt, ?_⟩
      filter_upwards [nhdsWithin_le_nhds heq, self_mem_nhdsWithin] with z hz hH
      exact hz (mem_upperHalfSpace.mp hH)
    · have hn : upperHalfSpace E ∩ e.source ∈ 𝓝 ((t, p) : ℝ × E) := by
        apply inter_mem _ (e.open_source.mem_nhds (hx ▸ hxS))
        apply Filter.mem_of_superset ((isOpen_lt (continuous_const (y := (0 : ℝ))) (show Continuous (Prod.fst : ℝ × E → ℝ) from continuous_fst)).mem_nhds
          hpos)
        exact fun z hz ↦ mem_upperHalfSpace.mpr hz.le
      exact ⟨e, ((hsm.of_le (by simp : (↑(k + 1) : ℕ∞ω) ≤ ∞)).contDiffAt hn), Filter.EventuallyEq.rfl⟩
  obtain ⟨g, hg, hge⟩ := hExt
  have hgx : g x = y := (hge.self_of_nhdsWithin hxH).trans hxy
  have hk : (↑(k + 1) : ℕ∞ω) ≠ 0 := by simp
  have hgA : HasFDerivAt g A.toContinuousLinearMap x := by
    have hwithin := hA.hasFDerivWithinAt.congr_of_eventuallyEq hge (hge.self_of_nhdsWithin hxH)
    have hd := (hg.differentiableAt hk).hasFDerivAt
    have hEq := (uniqueDiffOn_upperHalfSpace x hxH).eq hwithin hd.hasFDerivWithinAt
    rwa [← hEq] at hd
  let e' := hg.toOpenPartialHomeomorph g hgA hk
  have hx' : x ∈ e'.source := hg.mem_toOpenPartialHomeomorph_source hgA hk
  have hy' : y ∈ e'.target := by
    rw [← hgx]
    exact hg.image_mem_toOpenPartialHomeomorph_target hgA hk
  have hcoef : (e' : (ℝ × E) → ℝ × E) = g := hg.toOpenPartialHomeomorph_coe hgA hk
  have hinv := hg.to_localInverse hgA hk
  change ContDiffAt ℝ (k + 1 : ℕ) e'.symm (g x) at hinv
  rw [hgx] at hinv
  have hxCont : Tendsto e.symm (𝓝[upperHalfSpace E ∩ e.target] y) (𝓝[upperHalfSpace E] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨((e.continuousAt_symm hy.2).continuousWithinAt : ContinuousWithinAt e.symm _ y), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hside _ (e.map_target hz.2)).2 (by rw [e.right_inv hz.2]; exact hz.1)
  have hInvEq : e.symm =ᶠ[𝓝[upperHalfSpace E ∩ e.target] y] e'.symm := by
    filter_upwards [hxCont.eventually hge,
      hxCont.eventually (nhdsWithin_le_nhds (e'.open_source.mem_nhds hx')),
      self_mem_nhdsWithin] with z hz hzs hzU
    have hz' : e' (e.symm z) = z := by rw [hcoef, hz, e.right_inv hzU.2]
    exact (e'.left_inv hzs).symm.trans (congrArg e'.symm hz')
  exact ((hinv.of_le (by exact_mod_cast le_self_add)).contDiffWithinAt).congr_of_eventuallyEq_of_mem
    hInvEq hy

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_halfSpace_inverse
