import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Conformal rigidity: holomorphic functions vanishing on a regular arc

Local copies (prefixed `cr_`) of `Proof/BoundaryHolomorphicExtension.lean` and
`Proof/ComplexLinearClosure.lean`, which are not compiled in this environment.
A function holomorphic on one side of a regular arc, `C¹` up to the arc and
vanishing on it, vanishes identically (`cr_eqOn_zero_of_regular_arc`).
-/

open Set Filter
open scoped Topology
noncomputable section

namespace PLaplaceGenus


def cr_zeroExtension (A : Set ℂ) (H : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ A then H z else 0

/-- Zero extension is holomorphic when the real derivative and value vanish along the frontier. -/
theorem cr_zeroExtension_differentiable (A U : Set ℂ) (H : ℂ → ℂ)
    (hA : IsClosed A) (hU : IsOpen U)
    (hhol : DifferentiableOn ℂ H (U ∩ interior A))
    (hzero : ∀ z ∈ U ∩ frontier A, H z = 0)
    (hder : ∀ z ∈ U ∩ frontier A, HasFDerivWithinAt H (0 : ℂ →L[ℝ] ℂ) A z) :
    DifferentiableOn ℂ (cr_zeroExtension A H) U := by
  intro z hz
  by_cases hzA : z ∈ A
  · by_cases hzi : z ∈ interior A
    · have hd : DifferentiableAt ℂ H z := (hhol z ⟨hz, hzi⟩).differentiableAt
        ((hU.inter isOpen_interior).mem_nhds ⟨hz, hzi⟩)
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [mem_interior_iff_mem_nhds.mp hzi] with w hw
        simp [cr_zeroExtension, hw])).differentiableWithinAt
    · have hzf : z ∈ U ∩ frontier A := ⟨hz, by rw [hA.frontier_eq]; exact ⟨hzA, hzi⟩⟩
      have hval : H z = 0 := hzero z hzf
      have hleft : HasFDerivWithinAt (cr_zeroExtension A H) (0 : ℂ →L[ℝ] ℂ) A z :=
        (hder z hzf).congr (by intro w hw; simp [cr_zeroExtension, hw]) (by simp [cr_zeroExtension, hzA])
      have hright : HasFDerivWithinAt (cr_zeroExtension A H) (0 : ℂ →L[ℝ] ℂ) Aᶜ z :=
        (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℂ) z Aᶜ).congr
          (by intro w hw; simp [cr_zeroExtension, (show w ∉ A from hw)]) (by simp [cr_zeroExtension, hzA, hval])
      have hr : HasFDerivAt (cr_zeroExtension A H) (0 : ℂ →L[ℝ] ℂ) z := by
        apply (hleft.union hright).hasFDerivAt
        simp
      have hc : HasFDerivAt (cr_zeroExtension A H) (0 : ℂ →L[ℂ] ℂ) z := by
        apply HasFDerivAt.of_isLittleO
        simpa using hr.isLittleO
      exact hc.differentiableAt.differentiableWithinAt
  · have hn : Aᶜ ∈ 𝓝 z := hA.isOpen_compl.mem_nhds hzA
    have hd : DifferentiableAt ℂ (fun _ : ℂ => (0 : ℂ)) z := differentiableAt_const 0
    exact (hd.congr_of_eventuallyEq (by
      filter_upwards [hn] with w hw
      simp [cr_zeroExtension, (show w ∉ A from hw)])).differentiableWithinAt

/-- If the connected region meets the open exterior, the holomorphic extension is zero throughout. -/
theorem cr_zeroExtension_identity (A U : Set ℂ) (H : ℂ → ℂ)
    (hA : IsClosed A) (hU : IsOpen U) (hc : IsPreconnected U)
    (hhol : DifferentiableOn ℂ H (U ∩ interior A))
    (hzero : ∀ z ∈ U ∩ frontier A, H z = 0)
    (hder : ∀ z ∈ U ∩ frontier A, HasFDerivWithinAt H (0 : ℂ →L[ℝ] ℂ) A z)
    (hex : ∃ z ∈ U, z ∉ A) : EqOn H 0 (U ∩ A) := by
  obtain ⟨z, hz, hzA⟩ := hex
  have ha := (cr_zeroExtension_differentiable A U H hA hU hhol hzero hder).analyticOnNhd hU
  have hev : cr_zeroExtension A H =ᶠ[𝓝 z] 0 := by
    filter_upwards [hA.isOpen_compl.mem_nhds hzA] with w hw
    simp [cr_zeroExtension, (show w ∉ A from hw)]
  have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz hev
  intro w hw
  simpa [cr_zeroExtension, hw.2] using hall hw.1


theorem cr_tangent_annihilated (A : Set ℂ) (H : ℂ → ℂ) (γ : ℝ → ℂ)
    (L : ℂ →L[ℝ] ℂ) (t : ℝ) (v : ℂ)
    (hH : HasFDerivWithinAt H L A (γ t)) (hγ : HasDerivAt γ v t)
    (hmem : ∀ᶠ s in 𝓝 t, γ s ∈ A) (hz : ∀ᶠ s in 𝓝 t, H (γ s) = 0) :
    L v = 0 := by
  have h := hH.comp_hasDerivAt t hγ hmem
  have hz' : (H ∘ γ) =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := hz
  have h0 : HasDerivAt (H ∘ γ) 0 t := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hz'
  exact h.unique h0

theorem cr_complex_linear_zero_of_tangent (K : ℂ →L[ℂ] ℂ) (v : ℂ)
    (hv : v ≠ 0) (hKv : K v = 0) : K = 0 := by
  have h : K v = v * K 1 := by
    conv_lhs => rw [← mul_one v, ← smul_eq_mul]
    rw [map_smul]
    rfl
  have hK1 : K 1 = 0 := (mul_eq_zero.mp (h.symm.trans hKv)).resolve_left hv
  apply ContinuousLinearMap.ext
  intro z
  have hz : K z = z * K 1 := by
    conv_lhs => rw [← mul_one z, ← smul_eq_mul]
    rw [map_smul]
    rfl
  simp [hz, hK1]




/-- A continuous real-linear field remains complex-linear at points in the closure
of a set where it is complex-linear. -/
theorem cr_complex_linear_of_mem_closure {X : Type*} [TopologicalSpace X]
    (s : Set X) (x : X) (L : X → (ℂ →L[ℝ] ℂ))
    (hx : x ∈ closure s) (hc : ContinuousWithinAt L s x)
    (hL : ∀ y ∈ s, ∃ K : ℂ →L[ℂ] ℂ, L y = K.restrictScalars ℝ) :
    ∃ K : ℂ →L[ℂ] ℂ, L x = K.restrictScalars ℝ := by
  let S : Set (ℂ →L[ℝ] ℂ) := {T | T Complex.I = Complex.I • T 1}
  have hclosed : IsClosed S := isClosed_eq
    (ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous
    ((continuous_const_smul Complex.I).comp (ContinuousLinearMap.apply ℝ ℂ 1).continuous)
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hxS : L x ∈ S := hclosed.mem_of_tendsto hc.tendsto (by
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨K, hK⟩ := hL y hy
    change L y Complex.I = Complex.I • L y 1
    rw [hK]
    change K Complex.I = Complex.I • K 1
    simpa using (K.map_smul Complex.I (1 : ℂ)))
  refine ⟨(L x).complexOfReal hxS, ?_⟩
  ext z
  rfl

/-- A complex-linear limiting derivative annihilating a nonzero curve tangent is zero. -/
theorem cr_derivative_zero_of_curve_at_closure {X : Type*} [TopologicalSpace X]
    (s : Set X) (x : X) (L : X → (ℂ →L[ℝ] ℂ))
    (hx : x ∈ closure s) (hc : ContinuousWithinAt L s x)
    (hL : ∀ y ∈ s, ∃ K : ℂ →L[ℂ] ℂ, L y = K.restrictScalars ℝ)
    (A : Set ℂ) (H : ℂ → ℂ) (γ : ℝ → ℂ) (t : ℝ) (v : ℂ)
    (hH : HasFDerivWithinAt H (L x) A (γ t)) (hγ : HasDerivAt γ v t)
    (hmem : ∀ᶠ r in 𝓝 t, γ r ∈ A) (hz : ∀ᶠ r in 𝓝 t, H (γ r) = 0)
    (hv : v ≠ 0) : L x = 0 := by
  obtain ⟨K, hK⟩ := cr_complex_linear_of_mem_closure s x L hx hc hL
  have han : L x v = 0 := cr_tangent_annihilated A H γ (L x) t v hH hγ hmem hz
  have hzero : K = 0 := cr_complex_linear_zero_of_tangent K v hv (by simpa [hK] using han)
  simp [hK, hzero]

/-- A holomorphic function on one side of a regular arc vanishes locally
when its boundary values vanish and its real derivative extends continuously
to the arc. -/
theorem cr_eqOn_zero_of_regular_arc (A U : Set ℂ) (H : ℂ → ℂ) (L : ℂ → ℂ →L[ℝ] ℂ)
    (hA : IsClosed A) (hU : IsOpen U) (hc : IsPreconnected U)
    (hhol : DifferentiableOn ℂ H (U ∩ interior A))
    (hder : ∀ z ∈ U ∩ A, HasFDerivWithinAt H (L z) A z)
    (hcont : ContinuousOn L (U ∩ A))
    (hclos : ∀ z ∈ U ∩ frontier A, z ∈ closure (U ∩ interior A))
    (harc : ∀ z ∈ U ∩ frontier A, H z = 0 ∧
      ∃ (γ : ℝ → ℂ) (v : ℂ), γ 0 = z ∧ HasDerivAt γ v 0 ∧ v ≠ 0 ∧
        (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ A ∧ H (γ t) = 0))
    (hex : ∃ z ∈ U, z ∉ A) : EqOn H 0 (U ∩ A) := by
  have hinside : U ∩ interior A ⊆ U ∩ A :=
    inter_subset_inter_right _ interior_subset
  have hLC (z : ℂ) (hz : z ∈ U ∩ interior A) :
      ∃ K : ℂ →L[ℂ] ℂ, L z = K.restrictScalars ℝ := by
    have han := (hhol z hz).differentiableAt ((hU.inter isOpen_interior).mem_nhds hz)
    let K := fderiv ℂ H z
    have hzA : A ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz.2
    have hreal : HasFDerivAt H (K.restrictScalars ℝ) z :=
      han.hasFDerivAt.restrictScalars ℝ
    exact ⟨K, ((hder z (hinside hz)).hasFDerivAt hzA).unique hreal⟩
  refine cr_zeroExtension_identity A U H hA hU hc hhol (fun z hz => (harc z hz).1) ?_ hex
  intro z hz
  have hzA : z ∈ U ∩ A := ⟨hz.1, by
    have h := hz.2
    rw [hA.frontier_eq] at h
    exact h.1⟩
  obtain ⟨_, γ, v, hγz, hγ, hv, hev⟩ := harc z hz
  have hHz : HasFDerivWithinAt H (L z) A (γ 0) := hγz.symm ▸ hder z hzA
  have hzero := cr_derivative_zero_of_curve_at_closure (U ∩ interior A) z L
      (hclos z hz) ((hcont z hzA).mono hinside) hLC A H γ 0 v hHz hγ
      (hev.mono fun _ => And.left) (hev.mono fun _ => And.right) hv
  simpa only [hzero] using hder z hzA

end PLaplaceGenus

#print axioms PLaplaceGenus.cr_eqOn_zero_of_regular_arc
