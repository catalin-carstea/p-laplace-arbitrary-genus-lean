import ReconstructionSchauderFaceScaling

/-!
# Reconstruction, G1 face premise: local estimates at small scales

The face premise `ReconstructionFlatDivergenceSchauderFacePremise` is reduced (in
`ReconstructionSchauderFaceAbsorb`) to its **constant-coefficient case** on the unit patch,
`ReconstructionFlatDivergenceSchauderConstFacePremise` (Gilbarg–Trudinger, Theorem 8.33 for a
flat boundary portion and constant coefficients; it is the special case `a = const`, `r = 1` of
the face premise, `reconstructionFlatDivergenceSchauderConstFacePremise_of_face`).

This module proves the two scale-explicit local estimates used there, for `0 < ρ ≤ 1`:

* `rs_local_interior`: on an interior ball (`ρ < c 0`) the gradient is Hölder on the half ball
  with constant `C M ρ⁻¹ ρ^{-β}` (from `rs_interior_seminorm` on the unit ball by dilation);
* `rs_local_face`: on a flat half ball of radius `ρ` at a face point `p` (the estimate holds on
  the half ball of radius `θ ρ`, `θ` from the premise), freezing the coefficients at `p`
  (`f ↦ F = (a - a(p)) g + f`, so that `a(p) g + F = a g + f`), the constant-coefficient premise
  gives the Hölder constant `C (M ρ⁻¹ ρ^{-β} + L G + L ρ^β Φ)`, where `L = Λ⁺`, `G` bounds `‖g‖`
  and `Φ` is any Hölder constant of `g` on the half ball. The factor `ρ^β` in front of `Φ` is
  what makes the later absorption possible.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **Constant-coefficient flat-boundary Schauder premise** on the unit half ball (open;
Gilbarg–Trudinger, Theorem 8.33, flat boundary, constant coefficients, zero Dirichlet data,
a-priori form). -/
def ReconstructionFlatDivergenceSchauderConstFacePremise : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (lam Lam : ℝ), 0 < lam → ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
  ∀ (q₀ : ChartPlane) (A : Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
    q₀ 0 = 0 → RSZeroData β lam Lam 1 q₀ (fun _ => A) f g w M Kg →
    HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ θ)

/-- The constant-coefficient premise is a special case of the face premise. -/
theorem reconstructionFlatDivergenceSchauderConstFacePremise_of_face
    (h : ReconstructionFlatDivergenceSchauderFacePremise) :
    ReconstructionFlatDivergenceSchauderConstFacePremise := by
  intro β hβ hβ1 lam Lam hlam
  obtain ⟨C, hC⟩ := h β hβ hβ1 lam Lam 1 hlam one_pos
  exact ⟨1 / 2, C, by norm_num, le_rfl, fun q₀ A f g w M Kg h0 d => hC q₀ _ f g w M Kg h0 d⟩

/-- A Hölder bound with constant `(C M).toNNReal` as a distance bound with `max C 0`. -/
theorem rs_dist_le_of_holder {β : ℝ≥0} {s : Set ChartPlane} {g : ChartPlane → Covector}
    {C X : ℝ} (hX : 0 ≤ X) (h : HolderOnWith (C * X).toNNReal β g s) {x y : ChartPlane}
    (hx : x ∈ s) (hy : y ∈ s) : dist (g x) (g y) ≤ max C 0 * X * dist x y ^ (β : ℝ) := by
  refine (h.dist_le hx hy).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  rw [Real.coe_toNNReal']
  exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) (by positivity)

/-- **Local interior estimate** at scale `ρ ≤ 1`. -/
theorem rs_local_interior (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1) (lam Lam : ℝ) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ChartPlane) (ρ : ℝ) (a : ChartPlane → Covector →L[ℝ] Covector)
      (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
      0 < ρ → ρ ≤ 1 → ρ < c 0 → RSZeroData β lam Lam ρ c a f g w M Kg →
      ∀ x ∈ rrClosedPatch c (ρ / 2), ∀ y ∈ rrClosedPatch c (ρ / 2),
        dist (g x) (g y) ≤ C * (M * ρ⁻¹ * ρ ^ (-(β : ℝ))) * dist x y ^ (β : ℝ) := by
  obtain ⟨CI, hCI⟩ := rs_interior_seminorm β hβ hβ1 lam Lam 1 hlam one_pos
  refine ⟨max CI 0, le_max_right _ _, ?_⟩
  intro c ρ a f g w M Kg hρ hρ1 hc d x hx y hy
  set M' : ℝ≥0 := (M / ρ : ℝ).toNNReal
  have hM' : (M' : ℝ) = M / ρ := Real.coe_toNNReal _ (by positivity)
  have hMρ : (M : ℝ) ≤ M / ρ := le_div_self M.coe_nonneg hρ hρ1
  have hβρ : ρ ^ (β : ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρ1 β.coe_nonneg
  have d' := rs_dilate hρ hρ1 d (Mw := M) (Mf := M) (Hf := M) (M' := M') d.wbd d.fbd d.fhol
    (by rw [hM', mul_div_cancel₀ _ hρ.ne'])
    (by rw [← NNReal.coe_le_coe, hM']; exact hMρ)
    (by rw [hM']; nlinarith [M.coe_nonneg])
  have hc' : 1 < (ρ⁻¹ • c) 0 := by
    rw [rs_smul_apply, inv_mul_eq_div, one_lt_div hρ]; exact hc
  have hH := rs_holder_undilate hρ (hCI _ _ _ _ _ _ _ hc' d')
  rw [mul_assoc, mul_one_div] at hH
  have h := rs_dist_le_of_holder (C := CI) (X := M' * ρ ^ (-(β : ℝ))) (by positivity) hH hx hy
  refine h.trans (le_of_eq ?_)
  rw [hM']
  ring

/-- **Local face estimate** at scale `ρ ≤ 1`, from the constant-coefficient premise by freezing
the coefficients at the face point. -/
theorem rs_local_face (hCC : ReconstructionFlatDivergenceSchauderConstFacePremise)
    (β : ℝ≥0) (hβ : 0 < β) (hβ1 : β < 1) (lam Lam : ℝ) (hlam : 0 < lam) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ (p : ChartPlane) (ρ : ℝ)
      (a : ChartPlane → Covector →L[ℝ] Covector)
      (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg G Φ : ℝ≥0),
      0 < ρ → ρ ≤ 1 → p 0 = 0 → RSZeroData β lam Lam ρ p a f g w M Kg →
      (∀ q ∈ rrClosedPatch p ρ, ‖g q‖ ≤ G) → HolderOnWith Φ β g (rrClosedPatch p ρ) →
      ∀ x ∈ rrClosedPatch p (ρ * θ), ∀ y ∈ rrClosedPatch p (ρ * θ),
        dist (g x) (g y) ≤ C * (M * ρ⁻¹ * ρ ^ (-(β : ℝ)) + Lam.toNNReal * G +
          Lam.toNNReal * ρ ^ (β : ℝ) * Φ) * dist x y ^ (β : ℝ) := by
  obtain ⟨θ, CF, hθ, hθ2, hCF⟩ := hCC β hβ hβ1 lam Lam hlam
  refine ⟨θ, 3 * max CF 0, hθ, hθ2, by positivity, ?_⟩
  intro p ρ a f g w M Kg G Φ hρ hρ1 hp d hG hΦ x hx y hy
  set L : ℝ≥0 := Lam.toNNReal
  set K := rrClosedPatch p ρ
  have hLam : ∀ q ∈ K, ‖a q‖ ≤ (L : ℝ) := fun q hq => (d.abd q hq).trans (Real.le_coe_toNNReal _)
  have hpK : p ∈ K := ⟨mem_closedBall_self hρ.le, hp.ge⟩
  have hβρ : ρ ^ (β : ℝ) ≤ 1 := Real.rpow_le_one hρ.le hρ1 β.coe_nonneg
  have hβρ0 : 0 ≤ ρ ^ (β : ℝ) := Real.rpow_nonneg hρ.le _
  -- The coefficient oscillation on the half ball.
  have hosc : ∀ q ∈ K, ‖a q - a p‖ ≤ L * ρ ^ (β : ℝ) := fun q hq => by
    have h1 := d.ahol.dist_le hq hpK
    rw [dist_eq_norm] at h1
    refine h1.trans ?_
    have hqp : dist q p ≤ ρ := hq.1
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hqp β.coe_nonneg) L.coe_nonneg
  -- The frozen data.
  set F : ChartPlane → Covector := fun q => (a q - a p) (g q) + f q
  have hFb : ∀ q ∈ K, ‖F q‖ ≤ ((M + L * ρ ^ (β : ℝ) * G : ℝ).toNNReal : ℝ) := fun q hq => by
    rw [Real.coe_toNNReal _ (by positivity)]
    calc ‖F q‖ ≤ ‖a q - a p‖ * ‖g q‖ + ‖f q‖ :=
          (norm_add_le _ _).trans (add_le_add ((a q - a p).le_opNorm _) le_rfl)
      _ ≤ L * ρ ^ (β : ℝ) * G + M :=
          add_le_add (mul_le_mul (hosc q hq) (hG q hq) (norm_nonneg _) (by positivity))
            (d.fbd q hq)
      _ = _ := by ring
  have hFh : HolderOnWith (M + L * G + L * (ρ ^ (β : ℝ)).toNNReal * Φ) β F K := by
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    have hd : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
    have hsplit : F x - F y = (a x - a y) (g x) + (a y - a p) (g x - g y) + (f x - f y) := by
      simp only [F, map_sub, sub_apply]
      abel
    rw [dist_eq_norm, hsplit]
    have h1 : ‖a x - a y‖ ≤ L * dist x y ^ (β : ℝ) := by
      rw [← dist_eq_norm]; exact d.ahol.dist_le hx hy
    have h2 : ‖g x - g y‖ ≤ Φ * dist x y ^ (β : ℝ) := by
      rw [← dist_eq_norm]; exact hΦ.dist_le hx hy
    have h3 : ‖f x - f y‖ ≤ M * dist x y ^ (β : ℝ) := by
      rw [← dist_eq_norm]; exact d.fhol.dist_le hx hy
    calc ‖(a x - a y) (g x) + (a y - a p) (g x - g y) + (f x - f y)‖
        ≤ ‖a x - a y‖ * ‖g x‖ + ‖a y - a p‖ * ‖g x - g y‖ + ‖f x - f y‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((a x - a y).le_opNorm _) ((a y - a p).le_opNorm _))) le_rfl)
      _ ≤ (L * dist x y ^ (β : ℝ)) * G + (L * ρ ^ (β : ℝ)) * (Φ * dist x y ^ (β : ℝ)) +
            M * dist x y ^ (β : ℝ) := by
          gcongr
          · exact hG x hx
          · exact hosc y hy
      _ = _ := by
          push_cast
          rw [Real.coe_toNNReal _ hβρ0]
          ring
  set Mb : ℝ≥0 := M + L * G + L * Φ
  have hdF : RSZeroData β lam Lam ρ p (fun _ => a p) F g w Mb Kg := by
    refine ⟨fun q _ => d.ell p hpK, fun q _ => d.abd p hpK, HolderOnWith.of_dist_le
      fun x _ y _ => by simp only [dist_self]; positivity, fun q hq => (hFb q hq).trans ?_, hFh.mono_const ?_, d.wcont,
      fun q hq => (d.wbd q hq).trans ?_, d.wdiff, d.ghol, d.face, fun χ hχ hχs => ?_⟩
    · rw [Real.coe_toNNReal _ (by positivity)]
      simp only [Mb]; push_cast
      have : (L : ℝ) * ρ ^ (β : ℝ) * G ≤ L * G := by
        have := mul_le_mul_of_nonneg_left hβρ (by positivity : (0 : ℝ) ≤ L * G)
        nlinarith
      nlinarith [L.coe_nonneg, G.coe_nonneg, Φ.coe_nonneg]
    · simp only [Mb]
      have h1 : (ρ ^ (β : ℝ)).toNNReal ≤ 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hβρ0]; exact_mod_cast hβρ
      have h2 : L * (ρ ^ (β : ℝ)).toNNReal * Φ ≤ L * Φ := by
        calc L * (ρ ^ (β : ℝ)).toNNReal * Φ ≤ L * 1 * Φ := by gcongr
          _ = L * Φ := by ring
      exact add_le_add le_rfl h2
    · simp only [Mb]; push_cast; nlinarith [L.coe_nonneg, G.coe_nonneg, Φ.coe_nonneg]
    · rw [← d.weak χ hχ hχs]
      congr 1
      funext q
      congr 2
      simp only [F, sub_apply]
      abel
  -- Dilation to the unit half ball.
  set X : ℝ := M / ρ + M + 2 * (L * ρ ^ (β : ℝ) * G) + ρ ^ (β : ℝ) * M +
    L * ρ ^ (β : ℝ) * ρ ^ (β : ℝ) * Φ
  have hX : 0 ≤ X := by positivity
  set M' : ℝ≥0 := X.toNNReal
  have hM' : (M' : ℝ) = X := Real.coe_toNNReal _ hX
  have hd' := rs_dilate hρ hρ1 hdF (Mw := M) (Mf := (M + L * ρ ^ (β : ℝ) * G : ℝ).toNNReal)
    (Hf := M + L * G + L * (ρ ^ (β : ℝ)).toNNReal * Φ) (M' := M') d.wbd hFb hFh
    (by
      rw [hM']
      have : ρ * X = M + ρ * (M + 2 * (L * ρ ^ (β : ℝ) * G) + ρ ^ (β : ℝ) * M +
          L * ρ ^ (β : ℝ) * ρ ^ (β : ℝ) * Φ) := by
        simp only [X]; field_simp; ring
      rw [this]
      have : 0 ≤ ρ * (M + 2 * (L * ρ ^ (β : ℝ) * G) + ρ ^ (β : ℝ) * M +
          L * ρ ^ (β : ℝ) * ρ ^ (β : ℝ) * Φ) := by positivity
      linarith)
    (by
      rw [← NNReal.coe_le_coe, hM', Real.coe_toNNReal _ (by positivity)]
      have : 0 ≤ M / ρ := by positivity
      have : 0 ≤ L * ρ ^ (β : ℝ) * G := by positivity
      have : 0 ≤ ρ ^ (β : ℝ) * M := by positivity
      have : 0 ≤ L * ρ ^ (β : ℝ) * ρ ^ (β : ℝ) * Φ := by positivity
      simp only [X]; linarith)
    (by
      rw [hM']
      push_cast
      rw [Real.coe_toNNReal _ hβρ0]
      have e : ρ ^ (β : ℝ) * (M + L * G + L * ρ ^ (β : ℝ) * Φ) = ρ ^ (β : ℝ) * M +
          L * ρ ^ (β : ℝ) * G + L * ρ ^ (β : ℝ) * ρ ^ (β : ℝ) * Φ := by ring
      rw [e]
      have : 0 ≤ (L : ℝ) * ρ ^ (β : ℝ) * G := by positivity
      have : 0 ≤ M / ρ := by positivity
      have : (0 : ℝ) ≤ M := M.coe_nonneg
      simp only [X]
      linarith)
  have hp' : (ρ⁻¹ • p) 0 = 0 := by rw [rs_smul_apply, hp, mul_zero]
  have hH := rs_holder_undilate hρ (hCF _ _ _ _ _ _ _ hp' hd')
  rw [mul_assoc] at hH
  have h := rs_dist_le_of_holder (C := CF) (X := M' * ρ ^ (-(β : ℝ))) (by positivity) hH hx hy
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
  rw [hM']
  -- Bounding `X ρ^{-β}`.
  have hCF0 : 0 ≤ max CF 0 := le_max_right _ _
  have hρβ : ρ ^ (β : ℝ) * ρ ^ (-(β : ℝ)) = 1 := by
    rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
  have hρm : 0 ≤ ρ ^ (-(β : ℝ)) := Real.rpow_nonneg hρ.le _
  have hρm1 : 1 ≤ ρ ^ (-(β : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1
    (by simp)
  have hρi : 1 ≤ ρ⁻¹ := one_le_inv₀ hρ |>.2 hρ1
  have hkey : X * ρ ^ (-(β : ℝ)) ≤ 3 * (M * ρ⁻¹ * ρ ^ (-(β : ℝ))) + 2 * (L * G) +
      L * ρ ^ (β : ℝ) * Φ := by
    have e : X * ρ ^ (-(β : ℝ)) = M * ρ⁻¹ * ρ ^ (-(β : ℝ)) + M * ρ ^ (-(β : ℝ)) +
        2 * (L * G) * (ρ ^ (β : ℝ) * ρ ^ (-(β : ℝ))) + M * (ρ ^ (β : ℝ) * ρ ^ (-(β : ℝ))) +
        L * ρ ^ (β : ℝ) * Φ * (ρ ^ (β : ℝ) * ρ ^ (-(β : ℝ))) := by
      simp only [X]; ring
    rw [e, hρβ]
    have h1 : (M : ℝ) * ρ ^ (-(β : ℝ)) ≤ M * ρ⁻¹ * ρ ^ (-(β : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hρi (by positivity : (0 : ℝ) ≤ M)
      nlinarith
    have h2 : (M : ℝ) ≤ M * ρ⁻¹ * ρ ^ (-(β : ℝ)) := by
      have h3 : (1 : ℝ) ≤ ρ⁻¹ * ρ ^ (-(β : ℝ)) := by nlinarith
      nlinarith [M.coe_nonneg]
    nlinarith
  calc max CF 0 * (X * ρ ^ (-(β : ℝ)))
      ≤ max CF 0 * (3 * (M * ρ⁻¹ * ρ ^ (-(β : ℝ))) + 2 * (L * G) + L * ρ ^ (β : ℝ) * Φ) :=
        mul_le_mul_of_nonneg_left hkey hCF0
    _ ≤ 3 * max CF 0 * (M * ρ⁻¹ * ρ ^ (-(β : ℝ)) + L * G + L * ρ ^ (β : ℝ) * Φ) := by
        have : 0 ≤ L * ρ ^ (β : ℝ) * (Φ : ℝ) := by positivity
        have : 0 ≤ (L : ℝ) * G := by positivity
        nlinarith

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderConstFacePremise_of_face
#print axioms PLaplaceGenus.rs_dist_le_of_holder
#print axioms PLaplaceGenus.rs_local_interior
#print axioms PLaplaceGenus.rs_local_face
