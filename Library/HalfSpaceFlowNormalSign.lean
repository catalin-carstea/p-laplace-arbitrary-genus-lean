import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open Filter Set Metric Function
open scoped ContDiff Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A transverse extension through time zero preserves the sign of time
in its normal coordinate on a two-sided neighborhood. -/
theorem eventually_halfSpaceFlow_normal_sign {F : E × ℝ → ℝ × E} {p : E} {b : ℝ × E}
    (hF : ContDiffAt ℝ 1 F (p, 0)) (hzero : ∀ x, F (x, 0) = (0, x))
    (ht : HasDerivAt (fun t ↦ F (p, t)) b 0) (hb : 0 < b.1) :
    ∀ᶠ q in 𝓝 ((p, 0) : E × ℝ), (0 ≤ q.2 ↔ 0 ≤ (F q).1) := by
  let h : (E × ℝ) → ℝ := fun q ↦ (fderiv ℝ F q (0, 1)).1
  have hh : ContinuousAt h (p, 0) :=
    continuous_fst.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (ℝ × E) ((0, 1) : E × ℝ)).continuous.continuousAt.comp
        (hF.continuousAt_fderiv one_ne_zero))
  have hpre (t : ℝ) (x : E) : HasFDerivAt (fun s : ℝ ↦ (x, s))
      ((0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have h0 : h (p, 0) = b.1 := by
    have hd := (hF.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : ℝ) (hpre 0 p)
    have he := DFunLike.congr_fun (hd.unique ht.hasFDerivAt) (1 : ℝ)
    change fderiv ℝ F (p, 0) (0, 1) = (1 : ℝ) • b at he
    rw [one_smul] at he
    exact congrArg Prod.fst he
  have hp : ∀ᶠ q in 𝓝 ((p, 0) : E × ℝ), 0 < h q :=
    hh.eventually (lt_mem_nhds (by rwa [h0]))
  have hd : ∀ᶠ q in 𝓝 ((p, 0) : E × ℝ), DifferentiableAt ℝ F q :=
    (hF.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt one_ne_zero
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hp.and hd)
  filter_upwards [ball_mem_nhds ((p, 0) : E × ℝ) hδ] with q hq
  have hdist : dist q.1 p < δ ∧ |q.2| < δ := by
    simpa only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using hq
  have hrect (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (q.1, t) ∈ ball (p, (0 : ℝ)) δ := by
    simpa only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using
      And.intro hdist.1 (abs_lt.mpr ht)
  have hderiv (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      HasDerivAt (fun s ↦ (F (q.1, s)).1) (h (q.1, t)) t := by
    have hd' := (hball (hrect t ht)).2.hasFDerivAt.comp t (hpre t q.1)
    exact (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hd'.hasDerivAt
  have hmono : StrictMonoOn (fun t ↦ (F (q.1, t)).1) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact (hball (hrect t (interior_subset ht))).1
  have hq₂ : q.2 ∈ Ioo (-δ) δ := abs_lt.mp hdist.2
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hsign := hmono.le_iff_le h0δ hq₂
  simpa only [hzero] using hsign.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_halfSpaceFlow_normal_sign
