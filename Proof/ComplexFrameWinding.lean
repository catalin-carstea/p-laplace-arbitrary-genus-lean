import Proof.ComplexLinearWinding
import Mathlib.Analysis.Convex.Basic

noncomputable section

open Set unitInterval Function

namespace PLaplaceGenus

/-- A nonvanishing coefficient defined on a convex filling has zero
winding along every loop in that filling. -/
theorem normalizedComplexLoop_winding_eq_zero_of_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : Convex ℝ U) (q : C(I,U)) (hq : q 0 = q 1)
    (a : C(U,ℂ)) (ha : ∀ x, a x ≠ 0) :
    circleWinding (normalizedComplexLoop (a.comp q) (congrArg a hq) (fun t => ha (q t))) = 0 := by
  let v (s t : I) : U := ⟨(1-(s : ℝ)) • (q 0 : E) + (s : ℝ) • (q t : E),
    hU (q 0).property (q t).property (sub_nonneg.mpr s.property.2) s.property.1
      (sub_add_cancel 1 (s : ℝ))⟩
  have hv : Continuous (fun z : I × I => v z.1 z.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun z : I × I =>
      (1-(z.1 : ℝ)) • (q 0 : E) + (z.1 : ℝ) • (q z.2 : E))
    have hs : Continuous (fun z : I × I => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have ht : Continuous (fun z : I × I => (q z.2 : E)) :=
      continuous_subtype_val.comp (q.continuous.comp continuous_snd)
    exact ((continuous_const.sub hs).smul continuous_const).add (hs.smul ht)
  have hv₀ (t : I) : v 0 t = q 0 := by apply Subtype.ext; simp [v]
  have hv₁ (t : I) : v 1 t = q t := by apply Subtype.ext; simp [v]
  have hvper (s : I) : v s 0 = v s 1 := by
    apply Subtype.ext
    change (1-(s : ℝ)) • (q 0 : E) + (s : ℝ) • (q 0 : E) =
      (1-(s : ℝ)) • (q 0 : E) + (s : ℝ) • (q 1 : E)
    nth_rw 2 [hq]
  let H : C(I × I,Circle) :=
    ⟨fun z => normalizeComplex (a (v z.1 z.2)) (ha _),
      continuous_normalizeComplex _ (a.continuous.comp hv) _⟩
  let c := Path.refl (normalizeComplex (a (q 0)) (ha (q 0)))
  have he := circleWinding_free_homotopy c
    (normalizedComplexLoop (a.comp q) (congrArg a hq) (fun t => ha (q t))) H
    (fun t => by
      change normalizeComplex (a (v 0 t)) (ha (v 0 t)) = normalizeComplex (a (q 0)) (ha (q 0))
      exact congrArg (fun w : U => normalizeComplex (a w) (ha w)) (hv₀ t))
    (fun t => by
      change normalizeComplex (a (v 1 t)) (ha (v 1 t)) = normalizeComplex (a (q t)) (ha (q t))
      exact congrArg (fun w : U => normalizeComplex (a w) (ha w)) (hv₁ t))
    (fun s => by
      change normalizeComplex (a (v s 0)) (ha (v s 0)) = normalizeComplex (a (v s 1)) (ha (v s 1))
      exact congrArg (fun w : U => normalizeComplex (a w) (ha w)) (hvper s))
  rw [circleWinding_refl] at he
  exact he.symm

/-- An orientation-preserving change of complex frame defined through the
filled loop preserves the winding of the field around the loop. -/
theorem complexWinding_eq_of_positive_frame_on_convex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : Convex ℝ U) (q : C(I,U)) (hq : q 0 = q 1)
    (a b : C(U,ℂ)) (hab : ∀ x, ‖b x‖ < ‖a x‖)
    (f : C(I,ℂ)) (hf : f 0 = f 1) (hn : ∀ t, f t ≠ 0)
    {z : Circle} (γ : Path z z)
    (hγ : ∀ t,
      let g := a (q t) * f t + b (q t) * star (f t)
      (γ t : ℂ) = g / ‖g‖) :
    circleWinding γ = circleWinding (normalizedComplexLoop f hf hn) := by
  obtain ⟨_,η,hη,ha,hwind⟩ := complexWinding_add_antilinear_of_dominance
    (a.comp q) (b.comp q) f (congrArg a hq) (congrArg b hq) hf (fun t => hab (q t)) hn
  have hz := normalizedComplexLoop_winding_eq_zero_of_convex hU q hq a
    (fun x => norm_pos_iff.mp ((norm_nonneg (b x)).trans_lt (hab x)))
  rw [circleWinding_eq_of_pointwise_eq γ η (fun t => Subtype.ext ((hγ t).trans (hη t).symm)),
    hwind, hz, zero_add]

end PLaplaceGenus

#print axioms PLaplaceGenus.complexWinding_eq_of_positive_frame_on_convex
