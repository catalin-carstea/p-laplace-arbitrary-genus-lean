import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Smoothness on the closure of an open convex set

A function smooth on an open convex set `S` whose iterated derivatives all extend
continuously to `closure S` is smooth on `closure S` (after redefinition on the frontier,
or as is when it is already continuous on the closure).  The derivative of each extended
iterated derivative on the frontier comes from
`hasFDerivWithinAt_closure_of_tendsto_fderiv`.
-/

open Set Filter
open scoped Topology ContDiff

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The continuous extensions of the iterated derivatives of a function smooth on an open
convex set form a Taylor series of every order on the closure. -/
theorem hasFTaylorSeriesUpToOn_closure_of_iteratedFDeriv_extend
    {S : Set E} (hSo : IsOpen S) (hSc : Convex ℝ S) {v : E → F}
    (hv : ContDiffOn ℝ ∞ v S)
    (G : (n : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (hG : ∀ n, ContinuousOn (G n) (closure S))
    (hGv : ∀ n, EqOn (iteratedFDeriv ℝ n v) (G n) S) :
    HasFTaylorSeriesUpToOn ∞ (fun x => G 0 x 0) (fun x n => G n x) (closure S) := by
  constructor
  · intro x _
    rfl
  · intro m _ x hx
    have hdiff : DifferentiableOn ℝ (G m) S := by
      intro y hy
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m v) y :=
        (hv.contDiffAt (hSo.mem_nhds hy)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast WithTop.coe_lt_top _)
      exact (hd.differentiableWithinAt.congr (fun z hz => (hGv m hz).symm)
        (hGv m hy).symm)
    have hfd : ∀ y ∈ S, fderiv ℝ (G m) y =
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F (G (m + 1) y) := by
      intro y hy
      have heq : iteratedFDeriv ℝ m v =ᶠ[𝓝 y] G m :=
        Filter.eventually_of_mem (hSo.mem_nhds hy) (hGv m)
      rw [← heq.fderiv_eq, fderiv_iteratedFDeriv, Function.comp_apply, hGv (m + 1) hy]
    have h := hasFDerivWithinAt_closure_of_tendsto_fderiv (f := G m) (s := S) (x := x)
      (f' := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F (G (m + 1) x))
      hdiff hSc hSo (fun y hy => (hG m y hy).mono subset_closure) ?_
    · exact h
    · have hc : ContinuousWithinAt
          (fun y => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
            (G (m + 1) y)) S x :=
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).continuous.comp_continuousOn
          (hG (m + 1)) x hx).mono subset_closure
      refine hc.tendsto.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hfd y hy).symm
  · intro m _
    exact hG m

/-- **Smoothness on the closure.**  If `v` is smooth on the open convex set `S` and each iterated
derivative of `v` extends continuously to `closure S`, then the continuous extension of `v` is
smooth on `closure S`. -/
theorem exists_contDiffOn_closure_of_iteratedFDeriv_extend
    {S : Set E} (hSo : IsOpen S) (hSc : Convex ℝ S) {v : E → F}
    (hv : ContDiffOn ℝ ∞ v S)
    (hext : ∀ n : ℕ, ∃ G : E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F,
      ContinuousOn G (closure S) ∧ EqOn (iteratedFDeriv ℝ n v) G S) :
    ∃ w : E → F, ContDiffOn ℝ ∞ w (closure S) ∧ EqOn w v S ∧
      ∀ n : ℕ, EqOn (iteratedFDeriv ℝ n v) (iteratedFDerivWithin ℝ n w (closure S)) S := by
  choose G hG hGv using hext
  have hT := hasFTaylorSeriesUpToOn_closure_of_iteratedFDeriv_extend hSo hSc hv G hG hGv
  refine ⟨fun x => G 0 x 0, hT.contDiffOn, fun x hx => ?_, fun n x hx => ?_⟩
  · simp only
    rw [← hGv 0 hx, iteratedFDeriv_zero_apply]
  · have hu : UniqueDiffOn ℝ (closure S) :=
      uniqueDiffOn_convex hSc.closure ⟨x, interior_mono subset_closure (by rwa [hSo.interior_eq])⟩
    rw [hGv n hx, hT.eq_iteratedFDerivWithin_of_uniqueDiffOn
      (by exact_mod_cast le_top) hu (subset_closure hx)]

/-- **Smoothness on the closure.**  If `v` is continuous on `closure S`, smooth on the open
convex set `S`, and each iterated derivative of `v` extends continuously to `closure S`, then
`v` is smooth on `closure S`. -/
theorem contDiffOn_closure_of_iteratedFDeriv_extend
    {S : Set E} (hSo : IsOpen S) (hSc : Convex ℝ S) {v : E → F}
    (hvc : ContinuousOn v (closure S)) (hv : ContDiffOn ℝ ∞ v S)
    (hext : ∀ n : ℕ, ∃ G : E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F,
      ContinuousOn G (closure S) ∧ EqOn (iteratedFDeriv ℝ n v) G S) :
    ContDiffOn ℝ ∞ v (closure S) := by
  obtain ⟨w, hw, hwv, -⟩ := exists_contDiffOn_closure_of_iteratedFDeriv_extend hSo hSc hv hext
  refine hw.congr ?_
  exact (Set.EqOn.of_subset_closure hwv.symm hvc hw.continuousOn subset_closure subset_rfl)

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFTaylorSeriesUpToOn_closure_of_iteratedFDeriv_extend
#print axioms PLaplaceGenus.exists_contDiffOn_closure_of_iteratedFDeriv_extend
#print axioms PLaplaceGenus.contDiffOn_closure_of_iteratedFDeriv_extend
