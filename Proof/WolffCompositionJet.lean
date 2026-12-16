module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open Set Function
open scoped ContDiff BigOperators

namespace PLaplaceGenus.Wolff

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chain rule and the bilinear Leibniz bound, keeping each derivative
order of the inner function separate. -/
theorem norm_iteratedFDerivWithin_comp_succ_le
    {f : D → E} {g : E → F} {S : Set D} {T : Set E} {x : D} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f S) (hg : ContDiffOn ℝ (n + 1 : ℕ) g T)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hmap : MapsTo f S T) (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ (n + 1) (g ∘ f) S x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ g T ∘ f) S x‖ *
        ‖iteratedFDerivWithin ℝ (n - i + 1) f S x‖ := by
  have hle : (n : ℕ∞ω) + 1 ≤ ↑(n + 1 : ℕ) := by simp
  have hfd : ContDiffOn ℝ n (fderivWithin ℝ f S) S := hf.fderivWithin hS hle
  have hgd : ContDiffOn ℝ n (fderivWithin ℝ g T ∘ f) S :=
    (hg.fderivWithin hT hle).comp (hf.of_le (by simp)) hmap
  have hformula : iteratedFDerivWithin ℝ n (fderivWithin ℝ (g ∘ f) S) S x =
      iteratedFDerivWithin ℝ n
        (fun y => ContinuousLinearMap.compL ℝ D E F
          ((fderivWithin ℝ g T ∘ f) y) (fderivWithin ℝ f S y)) S x := by
    apply iteratedFDerivWithin_congr (fun y hy => ?_) hx
    exact fderivWithin_comp y
      (hg.differentiableOn (by positivity) _ (hmap hy))
      (hf.differentiableOn (by positivity) _ hy) hmap (hS y hy)
  rw [← norm_iteratedFDerivWithin_fderivWithin hS hx, hformula]
  simpa only [norm_iteratedFDerivWithin_fderivWithin hS hx] using
    (ContinuousLinearMap.compL ℝ D E F).norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
      hgd hfd hS hx le_rfl (ContinuousLinearMap.norm_compL_le ℝ D E F)

private theorem norm_iteratedFDerivWithin_comp_one_le
    {f : D → E} {g : E → F} {S : Set D} {T : Set E} {x : D}
    (hf : ContDiffOn ℝ 1 f S) (hg : ContDiffOn ℝ 1 g T)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hmap : MapsTo f S T) (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ 1 (g ∘ f) S x‖ ≤
      ‖iteratedFDerivWithin ℝ 1 g T (f x)‖ * ‖iteratedFDerivWithin ℝ 1 f S x‖ := by
  have h := norm_iteratedFDerivWithin_comp_succ_le (n := 0) hf hg hS hT hmap hx
  rw [← norm_iteratedFDerivWithin_fderivWithin hT (hmap hx)]
  simpa [Finset.sum_range_succ] using h

/-- First through third derivatives of a composition. At order three each
term has at most one second- or third-order derivative of the inner function. -/
theorem norm_iteratedFDerivWithin_comp_three
    {f : D → E} {g : E → F} {S : Set D} {T : Set E} {x : D}
    (hf : ContDiffOn ℝ 3 f S) (hg : ContDiffOn ℝ 3 g T)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (hmap : MapsTo f S T) (hx : x ∈ S) :
    let A (i : ℕ) := ‖iteratedFDerivWithin ℝ i f S x‖
    let B (i : ℕ) := ‖iteratedFDerivWithin ℝ i g T (f x)‖
    ‖iteratedFDerivWithin ℝ 1 (g ∘ f) S x‖ ≤ B 1 * A 1 ∧
      ‖iteratedFDerivWithin ℝ 2 (g ∘ f) S x‖ ≤ B 1 * A 2 + B 2 * A 1 ^ 2 ∧
      ‖iteratedFDerivWithin ℝ 3 (g ∘ f) S x‖ ≤ B 1 * A 3 + 3 * B 2 * A 2 * A 1 +
        B 3 * A 1 ^ 3 := by
  let A (i : ℕ) := ‖iteratedFDerivWithin ℝ i f S x‖
  let B (i : ℕ) := ‖iteratedFDerivWithin ℝ i g T (f x)‖
  let Dg := fderivWithin ℝ g T
  let DDg := fderivWithin ℝ Dg T
  let G (i : ℕ) := ‖iteratedFDerivWithin ℝ i (Dg ∘ f) S x‖
  let H (i : ℕ) := ‖iteratedFDerivWithin ℝ i (DDg ∘ f) S x‖
  have hDg : ContDiffOn ℝ 2 Dg T := hg.fderivWithin hT (by norm_num)
  have hDDg : ContDiffOn ℝ 1 DDg T := hDg.fderivWithin hT (by norm_num)
  have hG₀ : G 0 = B 1 := by
    dsimp only [G, B, Dg]
    rw [← norm_iteratedFDerivWithin_fderivWithin hT (hmap hx)]
    simp
  have hH₀ : H 0 = B 2 := by
    dsimp only [H, B, DDg, Dg]
    rw [← norm_iteratedFDerivWithin_fderivWithin hT (hmap hx),
      ← norm_iteratedFDerivWithin_fderivWithin hT (hmap hx)]
    simp
  have hH₁ : H 1 ≤ B 3 * A 1 := by
    have h := norm_iteratedFDerivWithin_comp_one_le (hf.of_le (by norm_num))
      hDDg hS hT hmap hx
    dsimp only [B, Dg, DDg]
    rw [← norm_iteratedFDerivWithin_fderivWithin hT (hmap hx),
      ← norm_iteratedFDerivWithin_fderivWithin hT (hmap hx)]
    exact h
  have hG₁ : G 1 ≤ B 2 * A 1 := by
    have h := norm_iteratedFDerivWithin_comp_succ_le (n := 0)
      (hf.of_le (by norm_num)) (hDg.of_le (by norm_num)) hS hT hmap hx
    change G 1 ≤ _ at h
    have h' : G 1 ≤ H 0 * A 1 := by
      simpa [Finset.sum_range_succ, H, A, DDg] using h
    simpa only [hH₀] using h'
  have hG₂ : G 2 ≤ B 2 * A 2 + B 3 * A 1 ^ 2 := by
    have h := norm_iteratedFDerivWithin_comp_succ_le (n := 1)
      (hf.of_le (by norm_num)) hDg hS hT hmap hx
    change G 2 ≤ _ at h
    have h' : G 2 ≤ H 0 * A 2 + H 1 * A 1 := by
      simpa [Finset.sum_range_succ, H, A, DDg] using h
    rw [hH₀] at h'
    refine h'.trans ?_
    calc
      _ ≤ B 2 * A 2 + (B 3 * A 1) * A 1 := by gcongr
      _ = _ := by ring
  have main (n : ℕ) (hn : n ≤ 2) :
      ‖iteratedFDerivWithin ℝ (n + 1) (g ∘ f) S x‖ ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * G i * A (n - i + 1) :=
    norm_iteratedFDerivWithin_comp_succ_le (hf.of_le (by exact_mod_cast Nat.succ_le_succ hn))
      (hg.of_le (by exact_mod_cast Nat.succ_le_succ hn)) hS hT hmap hx
  change _ ≤ B 1 * A 1 ∧ _ ≤ B 1 * A 2 + B 2 * A 1 ^ 2 ∧
    _ ≤ B 1 * A 3 + 3 * B 2 * A 2 * A 1 + B 3 * A 1 ^ 3
  constructor
  · simpa [Finset.sum_range_succ, hG₀] using main 0 (by decide)
  constructor
  · have h := main 1 (by decide)
    simp [Finset.sum_range_succ, hG₀] at h
    refine h.trans ?_
    calc
      _ ≤ B 1 * A 2 + (B 2 * A 1) * A 1 := by gcongr
      _ = _ := by ring
  · have h : ‖iteratedFDerivWithin ℝ 3 (g ∘ f) S x‖ ≤ B 1 * A 3 + 2 * G 1 * A 2 + G 2 * A 1 := by
      simpa [Finset.sum_range_succ, hG₀] using main 2 (by decide)
    refine h.trans ?_
    calc
      _ ≤ B 1 * A 3 + 2 * (B 2 * A 1) * A 2 + (B 2 * A 2 + B 3 * A 1 ^ 2) * A 1 := by
        gcongr
      _ = _ := by ring

/-- A uniform bound on the first inner derivative leaves only a linear
dependence on the second and third inner derivative norms. -/
theorem norm_iteratedFDeriv_comp_le_tame_three
    {f : D → E} {g : E → F} {S : Set D} {T : Set E} {x : D}
    (hf : ContDiffOn ℝ 3 f S) (hg : ContDiffOn ℝ 3 g T)
    (hS : IsOpen S) (hT : IsOpen T) (hmap : MapsTo f S T) (hx : x ∈ S)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B)
    (hgM : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n g (f x)‖ ≤ M)
    (hfB : ‖iteratedFDeriv ℝ 1 f x‖ ≤ B) {n : ℕ} (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      (3 * M * B ^ 3) * (1 + ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 3 f x‖) := by
  have h := norm_iteratedFDerivWithin_comp_three hf hg hS.uniqueDiffOn hT.uniqueDiffOn hmap hx
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx, iteratedFDerivWithin_of_isOpen _ hT (hmap hx)] at h
  let A₂ := ‖iteratedFDeriv ℝ 2 f x‖
  let A₃ := ‖iteratedFDeriv ℝ 3 f x‖
  have hA₂ : 0 ≤ A₂ := norm_nonneg _
  have hA₃ : 0 ≤ A₃ := norm_nonneg _
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hB₃ : B ≤ B ^ 3 := by
    calc
      B = B * 1 := (mul_one B).symm
      _ ≤ B * B ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hB) hb
      _ = _ := by ring
  have h1B : 1 ≤ B ^ 3 := hB.trans hB₃
  let C := 3 * M * B ^ 3
  have hBudget : C * (1 + A₂ + A₃) = C + C * A₂ + C * A₃ := by ring
  have hCB : M * B ^ 3 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hM (pow_nonneg hb 3)]
  have hCB₁ : M * B ≤ C := (mul_le_mul_of_nonneg_left hB₃ hM).trans hCB
  have hCM : M ≤ C := (by simpa using mul_le_mul_of_nonneg_left h1B hM : M ≤ M * B ^ 3).trans hCB
  have hCB₂ : M * B ^ 2 ≤ C := by
    have hpow : B ^ 2 ≤ B ^ 3 := by
      simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hB (pow_nonneg hb 2)
    exact (mul_le_mul_of_nonneg_left hpow hM).trans hCB
  have hCB₂' : 3 * M * B ≤ C := mul_le_mul_of_nonneg_left hB₃ (by positivity)
  have hC : 0 ≤ C := hM.trans hCM
  have hbudget : C ≤ C + C * A₂ + C * A₃ := by
    linarith [mul_nonneg hC hA₂, mul_nonneg hC hA₃]
  change _ ≤ C * (1 + A₂ + A₃)
  rw [hBudget]
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    have h₀ := hgM 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at h₀
    exact h₀.trans (hCM.trans hbudget)
  · refine h.1.trans ?_
    have hh : ‖iteratedFDeriv ℝ 1 g (f x)‖ * ‖iteratedFDeriv ℝ 1 f x‖ ≤ M * B := by
      gcongr
      exact hgM 1 (by decide)
    exact hh.trans (hCB₁.trans hbudget)
  · refine h.2.1.trans ?_
    calc
      _ ≤ M * A₂ + M * B ^ 2 := by
        gcongr <;> exact hgM _ (by decide)
      _ ≤ C * A₂ + C := add_le_add (mul_le_mul_of_nonneg_right hCM hA₂) hCB₂
      _ ≤ _ := by linarith [mul_nonneg hC hA₃]
  · refine h.2.2.trans ?_
    calc
      _ ≤ M * A₃ + 3 * M * A₂ * B + M * B ^ 3 := by
        gcongr <;> exact hgM _ (by decide)
      _ = M * A₃ + (3 * M * B) * A₂ + M * B ^ 3 := by ring
      _ ≤ C * A₃ + C * A₂ + C := by gcongr
      _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_iteratedFDerivWithin_comp_succ_le

#print axioms PLaplaceGenus.Wolff.norm_iteratedFDerivWithin_comp_three

#print axioms PLaplaceGenus.Wolff.norm_iteratedFDeriv_comp_le_tame_three

end
