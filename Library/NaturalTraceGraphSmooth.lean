import NaturalTraceGraphGrowth
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Filter Set Function
open scoped ContDiff Topology

noncomputable section

namespace PLaplaceGenus

private theorem naturalTraceNormal_hasDerivAt_of_pos (s a b : ℝ) (hQ : 0 < a ^ 2 + b ^ 2) :
    HasDerivAt (naturalTraceNormal s b)
      ((a ^ 2 + b ^ 2) ^ (s / 2 - 1) * ((1 + s) * a ^ 2 + b ^ 2)) a := by
  let K := (a ^ 2 + b ^ 2) ^ (s / 2 - 1)
  have h := (((hasDerivAt_id a).pow 2).add_const (b ^ 2)).rpow_const (p := s / 2) (Or.inl hQ.ne')
  have h' : HasDerivAt (fun x : ℝ => (x ^ 2 + b ^ 2) ^ (s / 2))
      (s / 2 * K * (2 * a)) a := by
    convert h using 1 <;> simp [K]
    ring
  have hPow : (a ^ 2 + b ^ 2) ^ (s / 2) = K * (a ^ 2 + b ^ 2) := by
    dsimp only [K]
    rw [← Real.rpow_add_one hQ.ne']
    congr 1
    ring
  have hN := (hasDerivAt_id a).mul h'
  change HasDerivAt (naturalTraceNormal s b) (1 * ((a ^ 2 + b ^ 2) ^ (s / 2)) + a * (s / 2 * K * (2 * a))) a at hN
  change HasDerivAt (naturalTraceNormal s b) (K * ((1 + s) * a ^ 2 + b ^ 2)) a
  convert hN using 1
  rw [hPow]
  ring

/-- The trace graph is smooth away from simultaneous vanishing of the
prescribed ordinary tangent and the natural normal coordinate. -/
theorem contDiffAt_naturalTraceGraph_of_ne_zero {s : ℝ} (hs : 0 ≤ s)
    {x : ℝ × ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => naturalTraceGraph hs y.1 y.2) x := by
  obtain ⟨a, ha⟩ := naturalTraceNormal_surjective hs x.1 x.2
  let u := (x, a)
  let Q := fun q : (ℝ × ℝ) × ℝ => q.2 ^ 2 + q.1.1 ^ 2
  let N := fun q : (ℝ × ℝ) × ℝ => naturalTraceNormal s q.1.1 q.2 - q.1.2
  let T := fun q : (ℝ × ℝ) × ℝ => naturalTraceTangent s q.1.1 q.2
  have hQ : 0 < Q u := by
    apply lt_of_le_of_ne (by dsimp [Q, u]; positivity)
    intro h
    have ha₀ : a = 0 := by dsimp [Q, u] at h; nlinarith [sq_nonneg x.1]
    have hb₀ : x.1 = 0 := by dsimp [Q, u] at h; nlinarith [sq_nonneg a]
    apply hx
    refine Prod.ext hb₀ ?_
    change x.2 = 0
    simpa only [naturalTraceNormal, ha₀, zero_mul] using ha.symm
  have hQc : ContDiff ℝ ∞ Q := by dsimp [Q]; fun_prop
  have hP : ContDiffAt ℝ ∞ (fun q => Q q ^ (s / 2)) u :=
    hQc.contDiffAt.rpow_const_of_ne hQ.ne'
  have hNc : ContDiffAt ℝ ∞ N u := by
    unfold N naturalTraceNormal
    change ContDiffAt ℝ ∞ (fun q => q.2 * Q q ^ (s / 2) - q.1.2) u
    exact (contDiffAt_snd.mul hP).sub (contDiffAt_snd.comp u contDiffAt_fst)
  have hTc : ContDiffAt ℝ ∞ T u := by
    unfold T naturalTraceTangent
    change ContDiffAt ℝ ∞ (fun q => q.1.1 * Q q ^ (s / 2)) u
    exact (contDiffAt_fst.comp u contDiffAt_fst).mul hP
  let k := (a ^ 2 + x.1 ^ 2) ^ (s / 2 - 1) * ((1 + s) * a ^ 2 + x.1 ^ 2)
  have hk : 0 < k := by
    change 0 < (Q u) ^ (s / 2 - 1) * ((1 + s) * a ^ 2 + x.1 ^ 2)
    apply mul_pos (Real.rpow_pos_of_pos hQ _)
    have hQa : 0 < a ^ 2 + x.1 ^ 2 := hQ
    nlinarith [mul_nonneg hs (sq_nonneg a)]
  let j : ℝ →L[ℝ] (ℝ × ℝ) × ℝ := ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have hEq : (fderiv ℝ N u).comp j = ContinuousLinearMap.toSpanSingleton ℝ k := by
    have hcurve : HasFDerivAt (fun t : ℝ => (x, t)) j a := by
      have hprod := (hasFDerivAt_const (𝕜 := ℝ) x a).prodMk (hasFDerivAt_id (𝕜 := ℝ) a)
      have hj : j = (0 : ℝ →L[ℝ] ℝ × ℝ).prod (ContinuousLinearMap.id ℝ ℝ) := by
        apply ContinuousLinearMap.ext
        intro t
        rfl
      rw [hj]
      exact hprod
    have hd := ((hNc.differentiableAt (by simp)).hasFDerivAt.comp a hcurve).fderiv
    have hclass := (naturalTraceNormal_hasDerivAt_of_pos s a x.1 hQ).sub_const x.2
    change HasDerivAt (fun t : ℝ => N (x, t)) k a at hclass
    exact hd.symm.trans hclass.hasFDerivAt.fderiv
  have hinv : ((fderiv ℝ N u).comp j).IsInvertible := by
    rw [hEq]
    let jEquiv := (LinearEquiv.smulOfNeZero ℝ ℝ k hk.ne').toContinuousLinearEquiv
    refine ⟨jEquiv, ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change k • t = t • k
    exact mul_comm _ _
  let inv := hNc.implicitFunction (by simp) hinv
  have hInvC : ContDiffAt ℝ ∞ inv x := hNc.contDiffAt_implicitFunction (by simp) hinv
  have hInvx : inv x = a := hNc.implicitFunction_apply_self (by simp) hinv
  have hComp : ContDiffAt ℝ ∞ (fun y => T (y, inv y)) x := by
    have hTarget : ContDiffAt ℝ ∞ T (x, inv x) := by simpa only [hInvx, u] using hTc
    have hInput : ContDiffAt ℝ ∞ (fun y => (y, inv y)) x :=
      contDiffAt_id.prodMk hInvC
    change ContDiffAt ℝ ∞ (T ∘ fun y => (y, inv y)) x
    exact hTarget.comp x hInput
  have he := hNc.eventually_apply_implicitFunction (by simp) hinv
  apply hComp.congr_of_eventuallyEq
  filter_upwards [he] with y hy
  have hNa : naturalTraceNormal s y.1 (inv y) = y.2 := by
    have hz : N u = 0 := sub_eq_zero.mpr ha
    exact sub_eq_zero.mp (hy.trans hz)
  have hh := naturalTraceGraph_read hs (inv y) y.1
  rw [hNa] at hh
  exact hh

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffAt_naturalTraceGraph_of_ne_zero
