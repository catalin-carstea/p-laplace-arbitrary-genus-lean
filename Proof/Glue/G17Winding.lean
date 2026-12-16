import Proof.CriticalIndexModel
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Lift-based winding numbers: existence, uniqueness and invariance

Instance-free real analysis used to compare the reference winding `∑ (θ k 1 - θ k 0) / 2π`
with the development's `circleWinding` of the normalised boundary vector, and to transport it
along a reparametrisation of the boundary circle (orientation preserving or reversing) combined
with a positive rescaling of the tangential component.
-/

noncomputable section

open Set Function Complex
open scoped ComplexConjugate

namespace PLaplaceGenus.Genus17

/-- `θ` is a continuous argument of `v`. -/
def IsArgLift (v : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  Continuous θ ∧ ∀ t, v t = (‖v t‖ : ℂ) * exp ((θ t : ℂ) * I)

/-- A continuous real function with integer values is constant. -/
theorem eq_of_continuous_intValued {f : ℝ → ℝ} (hf : Continuous f)
    (hint : ∀ t, ∃ n : ℤ, f t = n) (t : ℝ) : f t = f 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := hint t
  obtain ⟨n, hn⟩ := hint 0
  have hmn : m ≠ n := fun h => hne (by rw [hm, hn, h])
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = min m n := ⟨_, rfl⟩
  set y : ℝ := (q : ℝ) + 1 / 2 with hy
  have hyI : y ∈ uIcc (f 0) (f t) := by
    rw [hm, hn]
    rcases lt_or_gt_of_ne hmn with h | h
    · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [uIcc_of_ge (by exact_mod_cast h.le), hy, hq, min_eq_left h.le]
      constructor <;> linarith
    · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [uIcc_of_le (by exact_mod_cast h.le), hy, hq, min_eq_right h.le]
      constructor <;> linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hf.continuousOn hyI
  obtain ⟨k, hk⟩ := hint s
  have hk' : ((k - q : ℤ) : ℝ) = 1 / 2 := by
    push_cast
    rw [← hk, hs, hy]
    ring
  rcases le_or_gt (k - q) 0 with h | h
  · have : ((k - q : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have : (1 : ℝ) ≤ ((k - q : ℤ) : ℝ) := by exact_mod_cast h
    linarith

/-- Two continuous arguments of a nonvanishing function differ by a constant multiple of `2π`. -/
theorem IsArgLift.exists_eq_add {v : ℝ → ℂ} (hv : ∀ t, v t ≠ 0) {θ₁ θ₂ : ℝ → ℝ}
    (h₁ : IsArgLift v θ₁) (h₂ : IsArgLift v θ₂) :
    ∃ n : ℤ, ∀ t, θ₁ t = θ₂ t + n * (2 * Real.pi) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hpt : ∀ t, ∃ n : ℤ, (θ₁ t - θ₂ t) / (2 * Real.pi) = n := by
    intro t
    have hnorm : (‖v t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hv t)
    have he : exp ((θ₁ t : ℂ) * I) = exp ((θ₂ t : ℂ) * I) :=
      mul_left_cancel₀ hnorm ((h₁.2 t).symm.trans (h₂.2 t))
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he
    refine ⟨n, ?_⟩
    have him := congrArg Complex.im hn
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, add_im,
      intCast_re, intCast_im, re_ofNat, im_ofNat, zero_mul, sub_zero, mul_re, ofReal_re] at him
    field_simp
    linarith
  have hc : Continuous fun t => (θ₁ t - θ₂ t) / (2 * Real.pi) :=
    (h₁.1.sub h₂.1).div_const _
  obtain ⟨n, hn⟩ := hpt 0
  refine ⟨n, fun t => ?_⟩
  have h := eq_of_continuous_intValued hc hpt t
  rw [hn] at h
  field_simp at h
  linarith

/-- Existence of a continuous argument. -/
theorem exists_isArgLift {v : ℝ → ℂ} (hv : Continuous v) (hv0 : ∀ t, v t ≠ 0) :
    ∃ θ, IsArgLift v θ := by
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  let f : C(ℝ, Circle) := ⟨fun t => normalizeComplex (v t) (hv0 t),
    continuous_normalizeComplex v hv hv0⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (f 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 a ha
  refine ⟨F, F.continuous, fun t => ?_⟩
  have h := congrArg (fun z : Circle => (z : ℂ)) (congrFun hF t)
  simp only [comp_apply, Circle.coe_exp] at h
  change exp ((F t : ℂ) * I) = (normalizeComplex (v t) (hv0 t) : ℂ) at h
  rw [coe_normalizeComplex] at h
  have hnorm : (‖v t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hv0 t)
  rw [h]
  field_simp

theorem IsArgLift.comp {v : ℝ → ℂ} {θ : ℝ → ℝ} (h : IsArgLift v θ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) : IsArgLift (v ∘ φ) (θ ∘ φ) :=
  ⟨h.1.comp hφ, fun t => h.2 (φ t)⟩

theorem IsArgLift.conj {v : ℝ → ℂ} {θ : ℝ → ℝ} (h : IsArgLift v θ) :
    IsArgLift (fun t => conj (v t)) (fun t => -θ t) := by
  refine ⟨h.1.neg, fun t => ?_⟩
  have hv := h.2 t
  simp only [Complex.norm_conj]
  conv_lhs => rw [hv]
  rw [map_mul, ← exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- For a `1`-periodic nonvanishing function the increment of an argument over a period does
not depend on the starting point. -/
theorem IsArgLift.increment_eq {v : ℝ → ℂ} (hv : ∀ t, v t ≠ 0) (hper : ∀ t, v (t + 1) = v t)
    {θ : ℝ → ℝ} (h : IsArgLift v θ) (t : ℝ) : θ (t + 1) - θ t = θ 1 - θ 0 := by
  have h' : IsArgLift v (fun s => θ (s + 1)) :=
    ⟨h.1.comp (continuous_id.add continuous_const), fun s => by rw [← hper s]; exact h.2 (s + 1)⟩
  obtain ⟨n, hn⟩ := h'.exists_eq_add hv h
  have h0 := hn 0
  have ht := hn t
  simp only [zero_add] at h0
  linarith

/-- Rescaling of the imaginary part. -/
def scaleIm (lam : ℝ) (z : ℂ) : ℂ := (z.re : ℂ) + ((lam * z.im : ℝ) : ℂ) * I

@[simp] theorem scaleIm_re (lam : ℝ) (z : ℂ) : (scaleIm lam z).re = z.re := by simp [scaleIm]
@[simp] theorem scaleIm_im (lam : ℝ) (z : ℂ) : (scaleIm lam z).im = lam * z.im := by simp [scaleIm]

theorem continuous_scaleIm {lam : ℝ → ℝ} (hlam : Continuous lam) {v : ℝ → ℂ} (hv : Continuous v) :
    Continuous fun t => scaleIm (lam t) (v t) := by
  unfold scaleIm
  fun_prop

theorem scaleIm_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {z : ℂ} (hz : z ≠ 0) : scaleIm lam z ≠ 0 := by
  intro h
  apply hz
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [scaleIm_re, scaleIm_im, zero_re, zero_im] at h1 h2
  exact Complex.ext h1 ((mul_eq_zero.mp h2).resolve_left hlam)

theorem re_scaleIm_mul_conj_pos {lam : ℝ} (hlam : 0 < lam) {z : ℂ} (hz : z ≠ 0) :
    0 < (scaleIm lam z * conj z).re := by
  simp only [mul_re, scaleIm_re, scaleIm_im, conj_re, conj_im]
  rcases eq_or_ne z.re 0 with h | h
  · have hi : z.im ≠ 0 := fun hi => hz (Complex.ext h hi)
    rw [h]
    have := pow_pos (abs_pos.mpr hi) 2
    rw [sq_abs] at this
    nlinarith
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg z.im]

theorem conj_scaleIm (lam : ℝ) (z : ℂ) : conj (scaleIm lam z) = scaleIm (-lam) z := by
  apply Complex.ext <;> simp

/-- A continuous argument of a positive rescaling of the imaginary part. -/
theorem IsArgLift.rescale {v : ℝ → ℂ} (hvc : Continuous v) (hv : ∀ t, v t ≠ 0) {θ : ℝ → ℝ}
    (h : IsArgLift v θ) {lam : ℝ → ℝ} (hlamc : Continuous lam) (hlam : ∀ t, 0 < lam t) :
    IsArgLift (fun t => scaleIm (lam t) (v t))
      (fun t => θ t + arg (scaleIm (lam t) (v t) * conj (v t))) := by
  have hw := continuous_scaleIm hlamc hvc
  have hψ : Continuous fun t => arg (scaleIm (lam t) (v t) * conj (v t)) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hf : Continuous fun s => scaleIm (lam s) (v s) * conj (v s) :=
      hw.mul (Complex.continuous_conj.comp hvc)
    exact ContinuousAt.comp (g := arg) (f := fun s => scaleIm (lam s) (v s) * conj (v s))
      (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (re_scaleIm_mul_conj_pos (hlam t) (hv t)))))
      hf.continuousAt
  refine ⟨h.1.add hψ, fun t => ?_⟩
  beta_reduce
  set w := scaleIm (lam t) (v t)
  have hconj : conj (v t) = (‖v t‖ : ℂ) * exp ((-θ t : ℝ) * I) := by
    have := h.conj.2 t
    rwa [Complex.norm_conj] at this
  have hnorm : (‖v t‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr (hv t)
  have e1 : conj (v t) * exp ((θ t : ℂ) * I) = ‖v t‖ := by
    rw [hconj, mul_assoc, ← exp_add]
    push_cast
    simp
  have e2 : w = (w * conj (v t)) * exp ((θ t : ℂ) * I) / ‖v t‖ := by
    rw [mul_assoc, e1]
    field_simp
  conv_lhs => rw [e2, ← norm_mul_exp_arg_mul_I (w * conj (v t))]
  rw [norm_mul, Complex.norm_conj]
  push_cast
  rw [add_mul, exp_add]
  field_simp

/-- **Winding transfer.**  Let `v` be continuous, nonvanishing and `1`-periodic, let `φ` be a
continuous reparametrisation with `φ (t + 1) = φ t + ε` (`ε = ±1`) and let `lam` be continuous
with sign `ε` and `lam 1 = lam 0`.  Then any continuous argument of
`t ↦ Re v(φ t) + i lam(t) Im v(φ t)` has the same increment over `[0, 1]` as any continuous
argument of `v`. -/
theorem increment_eq_of_reparam {v : ℝ → ℂ} (hvc : Continuous v) (hv : ∀ t, v t ≠ 0)
    (hper : ∀ t, v (t + 1) = v t) {φ : ℝ → ℝ} (hφ : Continuous φ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hφper : ∀ t, φ (t + 1) = φ t + ε)
    {lam : ℝ → ℝ} (hlamc : Continuous lam) (hlam : ∀ t, 0 < ε * lam t) (hlamper : lam 1 = lam 0)
    {θv θw : ℝ → ℝ} (hθv : IsArgLift v θv)
    (hθw : IsArgLift (fun t => scaleIm (lam t) (v (φ t))) θw) :
    θw 1 - θw 0 = θv 1 - θv 0 := by
  have hu := hθv.comp hφ
  have huc : Continuous (v ∘ φ) := hvc.comp hφ
  have hu0 : ∀ t, (v ∘ φ) t ≠ 0 := fun t => hv (φ t)
  have hu1 : (v ∘ φ) 1 = (v ∘ φ) 0 := by
    have := hφper 0
    simp only [zero_add] at this
    simp only [comp_apply, this]
    rcases hε with rfl | rfl
    · exact hper _
    · have := hper (φ 0 + -1)
      rwa [show φ 0 + -1 + 1 = φ 0 by ring, eq_comm] at this
  have hφ1 : φ 1 = φ 0 + ε := by simpa using hφper 0
  have hθu : θv (φ 1) - θv (φ 0) = ε * (θv 1 - θv 0) := by
    rw [hφ1]
    rcases hε with rfl | rfl
    · rw [hθv.increment_eq hv hper]; ring
    · have := hθv.increment_eq hv hper (φ 0 + -1)
      rw [show φ 0 + -1 + 1 = φ 0 by ring] at this
      linarith
  rcases hε with rfl | rfl
  · -- orientation preserving
    have hlam : ∀ t, 0 < lam t := fun t => by simpa using hlam t
    have hL := hu.rescale huc hu0 hlamc hlam
    have hw0 : ∀ t, scaleIm (lam t) (v (φ t)) ≠ 0 := fun t => scaleIm_ne_zero (hlam t).ne' (hv _)
    obtain ⟨n, hn⟩ := hθw.exists_eq_add hw0 hL
    have h1 := hn 1
    have h0 := hn 0
    simp only [comp_apply] at h1 h0 hu1
    rw [hu1, hlamper] at h1
    linarith
  · -- orientation reversing: conjugate of a positive rescaling
    have hlam : ∀ t, 0 < -lam t := fun t => by simpa using hlam t
    have hL := (hu.rescale huc hu0 hlamc.neg hlam).conj
    have hw0 : ∀ t, scaleIm (lam t) (v (φ t)) ≠ 0 := fun t =>
      scaleIm_ne_zero (by linarith [hlam t]) (hv _)
    have hL' : IsArgLift (fun t => scaleIm (lam t) (v (φ t)))
        (fun t => -((θv ∘ φ) t + arg (scaleIm (-lam t) ((v ∘ φ) t) * conj ((v ∘ φ) t)))) := by
      refine ⟨hL.1, fun t => ?_⟩
      have := hL.2 t
      simp only [conj_scaleIm, comp_apply, Pi.neg_apply, neg_neg] at this ⊢
      exact this
    obtain ⟨n, hn⟩ := hθw.exists_eq_add hw0 hL'
    have h1 := hn 1
    have h0 := hn 0
    simp only [comp_apply] at h1 h0 hu1
    rw [hu1, hlamper] at h1
    linarith

end PLaplaceGenus.Genus17
