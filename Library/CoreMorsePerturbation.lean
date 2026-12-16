import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open Set Function Filter Metric Topology TauCeti
open scoped Manifold ContDiff Topology TauCeti.ManifoldWeakWhitney

namespace PLaplaceGenus.PeriodTopology

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A regular compact sublevel can be kept exactly while making the
ambient defining function Morse. Relative approximation freezes a
closed regular band and the uniform value bound prevents sign changes
outside that band. -/
theorem exists_morse_same_regularSublevel
    (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (hreg : ∀ x, f x = 0 → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    ∃ g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯,
      IsMorse I g ∧ IsRegularValue I 𝓘(ℝ) g 0 ∧
      {x | g x ≤ 0} = {x | f x ≤ 0} ∧
      ∀ x, f x = 0 → (fun y ↦ g y) =ᶠ[𝓝 x] f := by
  let V := (criticalPoints I f)ᶜ
  have hV : IsOpen V := (isClosed_criticalPoints (f.contMDiff.of_le (by simp))).isOpen_compl
  have hfm : IsMorseOn I f V := by
    refine ⟨f.contMDiff.contMDiffOn, ?_⟩
    intro x hx hcrit
    exact (hx ((mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero).mpr hcrit)).elim
  have hz : (0 : ℝ) ∉ f '' criticalPoints I f := by
    rintro ⟨x, hx, hx0⟩
    exact hreg x hx0 (mem_criticalPoints_iff_mfderiv_eq_zero.mp hx)
  have hcl : IsClosed (f '' criticalPoints I f) :=
    ((isClosed_criticalPoints (f.contMDiff.of_le (by simp))).isCompact.image f.contMDiff.continuous).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds hz)
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  let C := f ⁻¹' Icc (-δ) δ
  have hC : IsClosed C := isClosed_Icc.preimage f.contMDiff.continuous
  have hCV : C ⊆ V := by
    intro x hx hxV
    have hm : f x ∈ ball (0 : ℝ) r := by
      rw [Real.ball_eq_Ioo, zero_sub, zero_add]
      exact ⟨(show -r < -δ by dsimp [δ]; linarith).trans_le hx.1,
        hx.2.trans_lt (half_lt_self hr)⟩
    exact hball hm ⟨x, hxV, rfl⟩
  let U : Set C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ := {g | ∀ x : X, dist (g x) (f x) < δ}
  have hU : U ∈ 𝓝 f := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace H X
    filter_upwards [f.eventually_forall_dist_lt isCompact_univ
      (δ := fun _ : X ↦ δ) continuous_const (fun _ _ ↦ hδ)] with g hg
    exact fun x ↦ hg x (mem_univ x)
  obtain ⟨g, hgU, hgm, _, hgs⟩ := f.exists_isMorseOn_hasCompactSupport_sub_compl
    isCompact_univ hC (hfm.mono (inter_subset_right.trans hCV)) hU
  have hstay (x : X) (hx : x ∈ C) : (fun y ↦ g y) =ᶠ[𝓝 x] f := by
    have hnot : x ∉ tsupport (fun y ↦ g y - f y) := fun ht ↦ hgs ht hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
    exact sub_eq_zero.mp hy
  have hout (x : X) (hx : x ∉ C) : f x < -δ ∨ δ < f x := by
    by_cases hl : f x < -δ
    · exact Or.inl hl
    · exact Or.inr (lt_of_not_ge (fun hr' ↦ hx ⟨le_of_not_gt hl, hr'⟩))
  have hdiff (x : X) : -δ < g x - f x ∧ g x - f x < δ :=
    abs_lt.mp (show |g x - f x| < δ from Real.dist_eq .. ▸ hgU x)
  have heq : {x | g x ≤ 0} = {x | f x ≤ 0} := by
    ext x
    change g x ≤ 0 ↔ f x ≤ 0
    by_cases hx : x ∈ C
    · rw [(hstay x hx).eq_of_nhds]
    · rcases hout x hx with h | h
      · exact iff_of_true (by linarith [(hdiff x).2]) (h.le.trans (neg_nonpos.mpr hδ.le))
      · exact iff_of_false (by linarith [(hdiff x).1]) (not_le_of_gt (hδ.trans h))
  have hregg : IsRegularValue I 𝓘(ℝ) g 0 := by
    intro x hx0
    have hx : x ∈ C := by
      by_contra hn
      rcases hout x hn with h | h
      · linarith [(hdiff x).2]
      · linarith [(hdiff x).1]
    have hf0 : f x = 0 := (hstay x hx).eq_of_nhds ▸ hx0
    have hd := (hstay x hx).mfderiv_eq (I := I) (I' := 𝓘(ℝ))
    have hn : mfderiv I 𝓘(ℝ) g x ≠ 0 := by
      intro hzero
      apply hreg x hf0
      ext v
      rw [hzero] at hd
      exact (DFunLike.congr_fun hd v).symm
    let L : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) g x
    have hnL : L ≠ 0 := hn
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hnL
    have hv' : L v ≠ 0 := hv
    change Surjective L
    intro z
    exact ⟨(z / L v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv']⟩
  refine ⟨g, hgm, hregg, heq, ?_⟩
  intro x hx
  apply hstay
  change f x ∈ Icc (-δ) δ
  rw [hx]
  exact ⟨neg_nonpos.mpr hδ.le, hδ.le⟩

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_morse_same_regularSublevel
