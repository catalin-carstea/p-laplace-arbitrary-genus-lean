import HolomorphicTraceAnalyticAlgebra

/-!
# Lemma 9, surface 2 analytic data: a primitive of a closed form on a half strip

For a smooth `1`-form `θ = θx dx + θy dy` on `ℝ²`, the function
`h (x, y) = ∫₀ˣ θx (r, 0) dr + ∫₀ʸ θy (x, s) ds` is smooth, and at every point with `y ≥ 0` at
which `θ` is closed on the vertical segment `(x, (0, y])` its derivative is `θ`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory intervalIntegral
open scoped ContDiff Topology

namespace PLaplaceGenus

/-- A primitive along a smooth upper limit is smooth. -/
theorem contDiff_integral_upper {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {u : X → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ fun x => ∫ s in (0 : ℝ)..u x, F (x, s) := by
  have heq : (fun x => ∫ s in (0 : ℝ)..u x, F (x, s)) =
      fun x => u x • ∫ τ in (0 : ℝ)..1, F (x, u x * τ) := by
    funext x
    have h := smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (fun s => F (x, s)) (u x)
    simp only [mul_zero, mul_one] at h
    exact h.symm
  rw [heq]
  refine hu.smul ?_
  have hG : ContDiff ℝ ∞ fun q : X × ℝ => F (q.1, u q.1 * q.2) :=
    hF.comp (contDiff_fst.prodMk ((hu.comp contDiff_fst).mul contDiff_snd))
  exact hG.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1)

/-- The boundary primitive `ht x = ∫₀ˣ θx (r, 0) dr`. -/
def stripBoundaryPrimitive (θx : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in (0 : ℝ)..x, θx (r, 0)

/-- The strip primitive `h (x, y) = ht x + ∫₀ʸ θy (x, s) ds`. -/
def stripPrimitive (θx θy : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  stripBoundaryPrimitive θx p.1 + ∫ s in (0 : ℝ)..p.2, θy (p.1, s)

theorem contDiff_stripBoundaryPrimitive {θx : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θx) :
    ContDiff ℝ ∞ (stripBoundaryPrimitive θx) := by
  have h := contDiff_integral_upper (X := ℝ) (F := fun q : ℝ × ℝ => θx (q.2, 0))
    (hθ.comp (contDiff_snd.prodMk contDiff_const)) contDiff_id
  exact h

theorem hasDerivAt_stripBoundaryPrimitive {θx : ℝ × ℝ → ℝ} (hθ : Continuous θx) (x : ℝ) :
    HasDerivAt (stripBoundaryPrimitive θx) (θx (x, 0)) x :=
  ((hθ.comp (continuous_id.prodMk continuous_const)).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem contDiff_stripPrimitive {θx θy : ℝ × ℝ → ℝ} (hx : ContDiff ℝ ∞ θx)
    (hy : ContDiff ℝ ∞ θy) : ContDiff ℝ ∞ (stripPrimitive θx θy) := by
  refine ((contDiff_stripBoundaryPrimitive hx).comp contDiff_fst).add ?_
  exact contDiff_integral_upper (X := ℝ × ℝ) (F := fun q : (ℝ × ℝ) × ℝ => θy (q.1.1, q.2))
    (hy.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)) contDiff_snd

/-- Differentiation under the integral in the horizontal variable. -/
theorem hasDerivAt_integral_horizontal {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (x y : ℝ) :
    HasDerivAt (fun x' => ∫ s in (0 : ℝ)..y, θ (x', s))
      (∫ s in (0 : ℝ)..y, fderiv ℝ θ (x, s) (1, 0)) x := by
  have hC1 : ContDiff ℝ 1 θ := hθ.of_le (by norm_cast)
  have hunc : ContDiffOn ℝ 1 (Function.uncurry fun (x' : ℝ) (s : ℝ) => θ (x', s))
      (univ ×ˢ uIcc 0 y) := by
    have : (Function.uncurry fun (x' : ℝ) (s : ℝ) => θ (x', s)) = θ := by
      funext q; rfl
    rw [this]; exact hC1.contDiffOn
  have h := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x) (u := univ)
    Filter.univ_mem hunc
  have hfd : ∀ s, fderiv ℝ (fun x' => θ (x', s)) x =
      (fderiv ℝ θ (x, s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    intro s
    have hd : HasFDerivAt (fun x' : ℝ => ((x', s) : ℝ × ℝ))
        (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    exact ((hC1.differentiable one_ne_zero (x, s)).hasFDerivAt.comp x hd).fderiv
  have hcont : Continuous fun s => fderiv ℝ (fun x' => θ (x', s)) x := by
    simp_rw [hfd]
    have hD : Continuous (fderiv ℝ θ) := hC1.continuous_fderiv one_ne_zero
    exact (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)
      |>.continuous.comp (hD.comp (continuous_const.prodMk continuous_id))
  have h1 := h.hasDerivAt
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 y) 1] at h1
  convert h1 using 1
  refine integral_congr fun s _ => ?_
  rw [hfd s]
  simp

/-- **The strip primitive has derivative `θ` where `θ` is closed.** -/
theorem hasFDerivAt_stripPrimitive {θx θy : ℝ × ℝ → ℝ} (hx : ContDiff ℝ ∞ θx)
    (hy : ContDiff ℝ ∞ θy) {p : ℝ × ℝ} (hp : 0 ≤ p.2)
    (hclosed : ∀ s ∈ Ioc 0 p.2, fderiv ℝ θx (p.1, s) (0, 1) = fderiv ℝ θy (p.1, s) (1, 0)) :
    fderiv ℝ (stripPrimitive θx θy) p (1, 0) = θx p ∧
      fderiv ℝ (stripPrimitive θx θy) p (0, 1) = θy p := by
  have hC1x : ContDiff ℝ 1 θx := hx.of_le (by norm_cast)
  have hD : DifferentiableAt ℝ (stripPrimitive θx θy) p :=
    (contDiff_stripPrimitive hx hy).differentiable (by simp) p
  obtain ⟨x, y⟩ := p
  simp only at hp hclosed ⊢
  -- horizontal derivative
  have hxline : HasDerivAt (fun x' => stripPrimitive θx θy (x', y))
      (θx (x, 0) + ∫ s in (0 : ℝ)..y, fderiv ℝ θy (x, s) (1, 0)) x :=
    (hasDerivAt_stripBoundaryPrimitive hx.continuous x).add (hasDerivAt_integral_horizontal hy x y)
  have hvert : ∀ s, HasDerivAt (fun s' => θx (x, s')) (fderiv ℝ θx (x, s) (0, 1)) s := by
    intro s
    have hd : HasDerivAt (fun s' : ℝ => ((x, s') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
    exact (hC1x.differentiable one_ne_zero (x, s)).hasFDerivAt.comp_hasDerivAt s hd
  have hcontv : Continuous fun s => fderiv ℝ θx (x, s) (0, 1) :=
    ((hC1x.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hint : ∫ s in (0 : ℝ)..y, fderiv ℝ θy (x, s) (1, 0) = θx (x, y) - θx (x, 0) := by
    rw [← integral_eq_sub_of_hasDerivAt (fun s _ => hvert s) (hcontv.intervalIntegrable 0 y)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s hs => ?_)
    rw [uIoc_of_le hp] at hs
    exact (hclosed s hs).symm
  rw [hint, add_sub_cancel] at hxline
  have hyline : HasDerivAt (fun y' => stripPrimitive θx θy (x, y')) (θy (x, y)) y := by
    have hc : Continuous fun s : ℝ => θy (x, s) :=
      hy.continuous.comp (continuous_const.prodMk continuous_id)
    have h := (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
    have h2 := (hasDerivAt_const y (stripBoundaryPrimitive θx x)).add h
    rw [zero_add] at h2
    exact h2
  constructor
  · have hcomp : HasDerivAt (fun x' => stripPrimitive θx θy (x', y))
        (fderiv ℝ (stripPrimitive θx θy) (x, y) (1, 0)) x := by
      have hd : HasDerivAt (fun x' : ℝ => ((x', y) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      exact hD.hasFDerivAt.comp_hasDerivAt x hd
    exact hcomp.unique hxline
  · have hcomp : HasDerivAt (fun y' => stripPrimitive θx θy (x, y'))
        (fderiv ℝ (stripPrimitive θx θy) (x, y) (0, 1)) y := by
      have hd : HasDerivAt (fun y' : ℝ => ((x, y') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact hD.hasFDerivAt.comp_hasDerivAt y hd
    exact hcomp.unique hyline

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiff_integral_upper
#print axioms PLaplaceGenus.contDiff_stripBoundaryPrimitive
#print axioms PLaplaceGenus.hasDerivAt_stripBoundaryPrimitive
#print axioms PLaplaceGenus.contDiff_stripPrimitive
#print axioms PLaplaceGenus.hasDerivAt_integral_horizontal
#print axioms PLaplaceGenus.hasFDerivAt_stripPrimitive
