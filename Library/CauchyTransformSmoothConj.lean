import CauchyTransformSmooth

open MeasureTheory Set Metric Function Filter ComplexConjugate
open scoped Topology

namespace PLaplaceGenus

/-- The conjugate Cauchy transform, with kernel `conj (w - z)⁻¹`. -/
noncomputable def cauchyTransformConj (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  conj (TauCeti.cauchyTransform (fun z => conj (f z)) w)

theorem cauchyTransformConj_eq (f : ℂ → ℂ) (w : ℂ) :
    cauchyTransformConj f w = (Real.pi : ℂ)⁻¹ • ∫ z, conj (w - z)⁻¹ • f z := by
  simp only [cauchyTransformConj, TauCeti.cauchyTransform_apply, smul_eq_mul]
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  simp only [map_mul, Complex.conj_conj]

/-- `∂` of a conjugate is the conjugate of `bar∂`. -/
theorem wirtingerDeriv_conj_apply_one {u : ℂ → ℂ} {x : ℂ} (hu : DifferentiableAt ℝ u x) :
    TauCeti.wirtingerDeriv (fun z => conj (u z)) x 1 =
      conj (TauCeti.conjWirtingerDeriv u x 1) := by
  have hd : HasFDerivAt (fun z => conj (u z))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u x)) x :=
    Complex.conjCLE.hasFDerivAt.comp x hu.hasFDerivAt
  rw [TauCeti.wirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_eq_mul]
  simp [Complex.ext_iff]
  constructor <;> ring

/-- Local smoothness of the conjugate Cauchy transform. -/
theorem contDiffOn_cauchyTransformConj {f : ℂ → ℂ} (hf : Integrable f)
    (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hc : HasCompactSupport f) {V : Set ℂ} (hV : IsOpen V)
    {n : ℕ∞} (hs : ContDiffOn ℝ n f V) : ContDiffOn ℝ n (cauchyTransformConj f) V := by
  have h1 : ContDiffOn ℝ n (fun z => conj (f z)) V :=
    Complex.conjCLE.contDiff.comp_contDiffOn hs
  have h2 := contDiffOn_cauchyTransform (f := fun z => conj (f z)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf)
    (by obtain ⟨C, hC⟩ := hb; exact ⟨C, fun z => by simpa using hC z⟩)
    (hc.comp_left (g := conj) (map_zero _)) hV h1
  exact Complex.conjCLE.contDiff.comp_contDiffOn h2

/-- **The `∂` identity for the conjugate Cauchy transform.** -/
theorem wirtingerDeriv_cauchyTransformConj_apply_one {f : ℂ → ℂ} (hf : Integrable f)
    (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hc : HasCompactSupport f) {V : Set ℂ} (hV : IsOpen V)
    (hs : ContDiffOn ℝ 1 f V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    TauCeti.wirtingerDeriv (cauchyTransformConj f) z₀ 1 = f z₀ := by
  have h1 : ContDiffOn ℝ 1 (fun z => conj (f z)) V :=
    Complex.conjCLE.contDiff.comp_contDiffOn hs
  have hb' : ∃ C, ∀ z, ‖conj (f z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb; exact ⟨C, fun z => by simpa using hC z⟩
  have hc' : HasCompactSupport (fun z => conj (f z)) := by
    exact hc.comp_left (g := conj) (map_zero _)
  have h2 := contDiffOn_cauchyTransform (f := fun z => conj (f z))
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf) hb' hc' hV h1
  have hd : DifferentiableAt ℝ (TauCeti.cauchyTransform fun z => conj (f z)) z₀ :=
    (h2.contDiffAt (hV.mem_nhds hz₀)).differentiableAt (by simp)
  have := wirtingerDeriv_conj_apply_one hd
  have h3 := conjWirtingerDeriv_cauchyTransform_apply_one (f := fun z => conj (f z)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf)
    hb' hc' hV h1 hz₀
  exact this.trans (by rw [h3, Complex.conj_conj])

/-- Modulus of continuity transfers to the conjugate Cauchy transform. -/
theorem norm_cauchyTransformConj_sub_le {f : ℂ → ℂ} {c z z' : ℂ} {R M K h : ℝ}
    (hf : AEStronglyMeasurable f volume) (hK : ∀ w, ‖f w‖ ≤ K)
    (hsupp : support f ⊆ closedBall c R) (hR : 0 < R) (hz : ‖z - c‖ ≤ M)
    (hh : ‖z - z'‖ = h) (h0 : 0 < h) (h1 : h ≤ 1 / 2) :
    ‖cauchyTransformConj f z - cauchyTransformConj f z'‖ ≤
      Real.pi⁻¹ * K * cauchyModulusConst R M * h * (1 + |Real.log h|) := by
  have := norm_cauchyTransform_sub_le (f := fun w => conj (f w)) (c := c) (z := z) (z' := z')
    (R := R) (M := M) (K := K) (h := h)
    (Complex.continuous_conj.comp_aestronglyMeasurable hf)
    (fun w => by simpa using hK w)
    (fun w hw => hsupp (by simpa using hw)) hR hz hh h0 h1
  rw [cauchyTransformConj, cauchyTransformConj, ← map_sub, RCLike.norm_conj]
  exact this

#print axioms contDiffOn_cauchyTransformConj
#print axioms cauchyTransformConj_eq
#print axioms wirtingerDeriv_cauchyTransformConj_apply_one
#print axioms norm_cauchyTransformConj_sub_le

end PLaplaceGenus
