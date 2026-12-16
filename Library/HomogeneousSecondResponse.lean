import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace PLaplaceGenus

open Asymptotics Filter Set
open scoped Topology

/-- A fractional-linear shift of the scalar time parameter has the same first
derivative, with the indicated correction to second order. -/
theorem isLittleO_fractional_time_shift {F : ℝ → ℝ} {d : ℝ}
    (hF : HasStrictDerivAt F d 0) (c : ℝ) :
    (fun t : ℝ => F (t / (1 + c * t)) - F t + c * d * t ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
  let q (t : ℝ) := 1 + c * t
  have hq : Tendsto q (𝓝 0) (𝓝 1) := by
    have : Continuous q := by unfold q; fun_prop
    simpa [q] using this.tendsto (0 : ℝ)
  have hqne : ∀ᶠ t in 𝓝 (0 : ℝ), q t ≠ 0 :=
    hq.eventually_ne (by norm_num)
  have hprod : Tendsto (fun t : ℝ => (t / q t, t)) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ))) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    have hdiv : Tendsto (fun t : ℝ => t / q t) (𝓝 0) (𝓝 0) := by
      simpa only [zero_div, Pi.div_def] using ht.div hq one_ne_zero
    exact hdiv.prodMk_nhds ht
  have hS : (fun z : ℝ × ℝ => F z.1 - F z.2 - (z.1 - z.2) * d)
      =o[𝓝 ((0 : ℝ), (0 : ℝ))] (fun z : ℝ × ℝ => z.1 - z.2) := by
    simpa only [smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] using hF.isLittleO
  have hshift : (fun t : ℝ => t / q t - t)
      =ᶠ[𝓝 0] (fun t : ℝ => (-c / q t) * t ^ 2) := by
    filter_upwards [hqne] with t ht
    calc
      _ = (t - t * q t) / q t := by rw [sub_div, mul_div_cancel_right₀ _ ht]
      _ = _ := by rw [div_mul_eq_mul_div]; congr 1; dsimp [q]; ring
  have hfactor : (fun t : ℝ => -c / q t) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (tendsto_const_nhds.div hq one_ne_zero).isBigO_one ℝ
  have hbig : (fun t : ℝ => t / q t - t) =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
    simpa only [one_mul] using (hfactor.mul (isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0))).congr'
      hshift.symm (EventuallyEq.rfl)
  have herr := (hS.comp_tendsto hprod).trans_isBigO hbig
  have hzero : Tendsto (fun t : ℝ => (-c / q t) * d + c * d) (𝓝 0) (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := -c)).div hq one_ne_zero).mul
      (tendsto_const_nhds (x := d))).add (tendsto_const_nhds (x := c * d))
  have hsmall : (fun t : ℝ => (-c / q t) * d + c * d) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (isLittleO_one_iff (F := ℝ)).2 hzero
  have hcorrection : (fun t : ℝ => ((-c / q t) * d + c * d) * t ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    simpa only [one_mul] using hsmall.mul_isBigO (isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0))
  refine (herr.add hcorrection).congr' ?_ EventuallyEq.rfl
  · filter_upwards [hshift] with t ht
    dsimp [Function.comp_def, q] at ht ⊢
    rw [ht]
    ring

/-- Second-order expansion of the positive real power near one. -/
theorem isLittleO_rpow_second_at_one (p : ℝ) :
    (fun x : ℝ => x ^ p - 1 - p * (x - 1) - (p * (p - 1) / 2) * (x - 1) ^ 2)
      =o[𝓝 1] (fun x : ℝ => (x - 1) ^ 2) := by
  let A (x : ℝ) := x ^ p - 1 - p * (x - 1) - (p * (p - 1) / 2) * (x - 1) ^ 2
  let B (x : ℝ) := p * x ^ (p - 1) - p - p * (p - 1) * (x - 1)
  have h₁ : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
  have hl : 𝓝[Ioi (0 : ℝ)] (1 : ℝ) = 𝓝 1 := nhdsWithin_eq_nhds.2 (Ioi_mem_nhds h₁)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt A (B x) (Ioi 0) x := by
    intro x hx
    have hb := (hasDerivAt_id x).sub_const (1 : ℝ)
    have hr := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (ne_of_gt hx))).sub_const 1
    have h := (hr.sub (hb.const_mul p)).sub ((hb.pow 2).const_mul (p * (p - 1) / 2))
    have hval : B x = p * x ^ (p - 1) - p * 1 -
        p * (p - 1) / 2 * ((↑(2 : ℕ) : ℝ) * (id x - 1) ^ (2 - 1 : ℕ) * 1) := by
      dsimp [B, id]
      norm_num
      ring
    rw [hval]
    exact h.hasDerivWithinAt
  have hd : HasDerivAt (fun x : ℝ => p * x ^ (p - 1)) (p * (p - 1)) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := p - 1) (Or.inl one_ne_zero)).const_mul p
  have hb : B =o[𝓝[Ioi (0 : ℝ)] (1 : ℝ)] (fun x : ℝ => (x - 1) ^ 1) := by
    rw [hl]
    simpa only [Real.one_rpow, mul_one, pow_one, smul_eq_mul, B, mul_comm (p * (p - 1))] using hd.isLittleO
  have h := (convex_Ioi (0 : ℝ)).isLittleO_pow_succ_real h₁ hderiv hb
  simpa [hl, A] using h

private theorem isLittleO_weighted_time_shift {F : ℝ → ℝ} {d : ℝ}
    (hF : HasStrictDerivAt F d 0) (p c : ℝ) :
    (fun t : ℝ => (1 + c * t) ^ p * F (t / (1 + c * t)) - F t -
      p * c * F 0 * t -
      (c * (p - 1) * d + p * (p - 1) * c ^ 2 / 2 * F 0) * t ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
  let q (t : ℝ) := 1 + c * t
  let P (t : ℝ) := q t ^ p
  let A := p * c
  let B := p * (p - 1) * c ^ 2 / 2
  have hq : Tendsto q (𝓝 0) (𝓝 1) := by
    have : Continuous q := by unfold q; fun_prop
    simpa [q] using this.tendsto (0 : ℝ)
  have hP : Tendsto P (𝓝 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)).continuousAt
    simpa only [Real.one_rpow, Function.comp_def, P] using h.tendsto.comp hq
  have hPt := (isLittleO_rpow_second_at_one p).comp_tendsto hq
  have hPerr : (fun t : ℝ => P t - 1 - A * t - B * t ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    have hden : (fun t : ℝ => (q t - 1) ^ 2) =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
      refine ((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left (c ^ 2)).congr_left ?_
      intro t
      dsimp [q]
      ring
    refine (hPt.trans_isBigO hden).congr_left ?_
    intro t
    dsimp [Function.comp_def, P, q, A, B]
    ring
  have hF0 := hF.hasDerivAt.continuousAt.tendsto
  have hPf := (hP.isBigO_one ℝ)
  have hFf := (hF0.isBigO_one ℝ)
  have hPsmall : (fun t => P t - 1) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (isLittleO_one_iff (F := ℝ)).2 (by simpa using hP.sub (tendsto_const_nhds (x := (1 : ℝ))))
  have hFsmall : (fun t => F t - F 0) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (isLittleO_one_iff (F := ℝ)).2 (by simpa using hF0.sub (tendsto_const_nhds (x := F 0)))
  have hFerr : (fun t : ℝ => F t - F 0 - d * t) =o[𝓝 0] (fun t : ℝ => t) := by
    simpa only [sub_zero, smul_eq_mul, mul_comm d] using hF.hasDerivAt.isLittleO
  have h₁ := hPf.mul_isLittleO (isLittleO_fractional_time_shift hF c)
  have h₂ := hPerr.mul_isBigO hFf
  have h₃ := ((isBigO_refl (fun t : ℝ => t) (𝓝 0)).const_mul_left A).mul_isLittleO hFerr
  have h₄ := ((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left B).mul_isLittleO hFsmall
  have h₅ := ((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).const_mul_left (c * d)).mul_isLittleO hPsmall
  simp only [mul_one, one_mul, ← pow_two] at h₁ h₂ h₃ h₄ h₅
  refine ((((h₁.add h₂).add h₃).add h₄).sub h₅).congr_left ?_
  intro t
  dsimp [P, q, A, B]
  ring

/-- The symmetric second difference quotient along a line. -/
noncomputable def symmetricSecondQuotient {X : Type*} [AddCommGroup X] [Module ℝ X]
    (E : X → ℝ) (f k : X) (t : ℝ) : ℝ :=
  (E (f + t • k) + E (f + (-t) • k) - 2 * E f) / t ^ 2

/-- Differentiating the first variation along a line determines the symmetric
second response, using the first variation at nearby points. -/
theorem tendsto_symmetricSecondQuotient_of_hasDerivAt
    {X : Type*} [AddCommGroup X] [Module ℝ X] {E : X → ℝ} {f k : X}
    {g : ℝ → ℝ} {d : ℝ}
    (hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ => E (f + s • k)) (g t) t)
    (hg : HasDerivAt g d 0) :
    Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 d) := by
  let F (t : ℝ) := E (f + t • k)
  let R (t : ℝ) := F t - F 0 - g 0 * t - (d / 2) * t ^ 2
  let q (t : ℝ) := g t - g 0 - d * t
  have hR (t : ℝ) : HasDerivAt R (q t) t := by
    have hlin := (hasDerivAt_id t).const_mul (g 0)
    have hquad := ((hasDerivAt_id t).pow 2).const_mul (d / 2)
    have h := (((hF t).sub_const (F 0)).sub hlin).sub hquad
    have hq_eq : q t = g t - g 0 * 1 - (d / 2) * ((↑(2 : ℕ) : ℝ) * id t ^ (2 - 1 : ℕ) * 1) := by
      dsimp [q, id]
      norm_num
      ring
    rw [hq_eq]
    exact h
  have hq : q =o[𝓝 0] (fun t : ℝ => (t - 0) ^ (1 : ℕ)) := by
    simpa only [q, smul_eq_mul, sub_zero, pow_one, mul_comm d] using hg.isLittleO
  have hRerr : R =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).isLittleO_pow_succ_real
      (x₀ := 0) (n := 1) (mem_univ _) (fun t _ => (hR t).hasDerivWithinAt)
      (by simpa only [nhdsWithin_univ] using hq)
    simpa [nhdsWithin_univ, R] using h
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0
  have hsym : (fun t : ℝ => F t + F (-t) - 2 * F 0 - d * t ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    refine (hRerr.add ((hRerr.comp_tendsto hneg).congr_right neg_sq)).congr_left ?_
    intro t
    dsimp [R]
    ring
  have hl := hsym.tendsto_div_nhds_zero.mono_left
    (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hl' : Tendsto (fun t : ℝ => (F t + F (-t) - 2 * F 0 - d * t ^ 2) / t ^ 2 + d)
      (𝓝[≠] 0) (𝓝 d) := by
    simpa only [zero_add] using hl.add (tendsto_const_nhds (x := d))
  refine hl'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ ({0} : Set ℝ)ᶜ)
  have ht' : t ≠ 0 := by simpa using ht
  dsimp [symmetricSecondQuotient, F]
  rw [zero_smul, add_zero]
  field_simp [ht']
  ring

/-- Inserting a radial component into a direction shifts the second symmetric
response by a term determined by the first derivative and the energy. -/
theorem tendsto_symmetricSecondQuotient_add_smul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : X → ℝ}
    {f k : X} {L : X →L[ℝ] ℝ} {p S : ℝ}
    (hE : HasStrictFDerivAt E L f)
    (hhom : ∀ (a : ℝ), 0 < a → ∀ x : X, E (a • x) = a ^ p * E x)
    (hS : Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 S)) (c : ℝ) :
    Tendsto (symmetricSecondQuotient E f (k + c • f)) (𝓝[≠] 0)
      (𝓝 (S + 2 * c * (p - 1) * L k + c ^ 2 * p * (p - 1) * E f)) := by
  let F (t : ℝ) := E (f + t • k)
  let G (t : ℝ) := E (f + t • (k + c • f))
  let C := c * (p - 1) * L k + p * (p - 1) * c ^ 2 / 2 * E f
  have hline : HasStrictDerivAt (fun t : ℝ => f + t • k) k 0 := by
    simpa using ((hasStrictDerivAt_id (0 : ℝ)).smul_const k).const_add f
  have hF : HasStrictDerivAt F (L k) 0 :=
    hE.comp_hasStrictDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), 1 + c * t ∈ Ioi (0 : ℝ) := by
    have hct : Continuous (fun t : ℝ => 1 + c * t) := by fun_prop
    have ht : Tendsto (fun t : ℝ => 1 + c * t) (𝓝 0) (𝓝 1) := by
      simpa using hct.tendsto (0 : ℝ)
    exact ht.eventually (Ioi_mem_nhds zero_lt_one)
  have hside : (fun t : ℝ => G t - F t - p * c * E f * t - C * t ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    refine (isLittleO_weighted_time_shift hF p c).congr' ?_ EventuallyEq.rfl
    filter_upwards [hq] with t ht
    have ha : 0 < 1 + c * t := mem_Ioi.mp ht
    have hrepl : G t = (1 + c * t) ^ p * F (t / (1 + c * t)) := by
      dsimp [G, F]
      rw [← hhom _ ha]
      congr 1
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne']
      module
    simp only [hrepl, C, F, zero_smul, add_zero]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0
  have hnegside : (fun t : ℝ => G (-t) - F (-t) - p * c * E f * (-t) - C * (-t) ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) :=
    (hside.comp_tendsto hneg).congr_right (fun t => neg_sq t)
  have hsym : (fun t : ℝ => G t + G (-t) - (F t + F (-t)) - (2 * C) * t ^ 2)
      =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    refine (hside.add hnegside).congr_left ?_
    intro t
    ring
  have hl := hsym.tendsto_div_nhds_zero.mono_left
    (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hl' := (hS.add hl).add
    (tendsto_const_nhds (x := (2 * C)))
  have hlim : S + (0 : ℝ) + 2 * C =
      S + 2 * c * (p - 1) * L k + c ^ 2 * p * (p - 1) * E f := by
    dsimp [C]
    ring
  rw [← hlim]
  refine hl'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ ({0} : Set ℝ)ᶜ)
  have ht' : t ≠ 0 := by simpa using ht
  dsimp [symmetricSecondQuotient, F, G]
  field_simp [ht']
  ring

/-- The shift formula for a (C^1) homogeneous energy. -/
theorem tendsto_symmetricSecondQuotient_add_smul_of_contDiffAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : X → ℝ}
    {f k : X} {p S : ℝ}
    (hE : ContDiffAt ℝ 1 E f)
    (hhom : ∀ (a : ℝ), 0 < a → ∀ x : X, E (a • x) = a ^ p * E x)
    (hS : Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 S)) (c : ℝ) :
    Tendsto (symmetricSecondQuotient E f (k + c • f)) (𝓝[≠] 0)
      (𝓝 (S + 2 * c * (p - 1) * fderiv ℝ E f k + c ^ 2 * p * (p - 1) * E f)) :=
  tendsto_symmetricSecondQuotient_add_smul
    (hE.hasStrictFDerivAt_fderiv (by simp)) hhom hS c

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_symmetricSecondQuotient_add_smul_of_contDiffAt
#print axioms PLaplaceGenus.tendsto_symmetricSecondQuotient_of_hasDerivAt
