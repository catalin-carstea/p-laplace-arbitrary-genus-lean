import Proof.ParametricIntegration
import Proof.WolffUniformTaylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Set
open scoped ContDiff Interval BigOperators

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem exists_wavelength_factor
    (f : ℝ × P → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hzero : ∀ q, f (0,q) = 0) :
    ∃ g : ℝ × P → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ h q, f (h,q) = h * g (h,q) := by
  let L (z : (ℝ × P) × ℝ) : ℝ × P := (z.1.1 * z.2, z.1.2)
  let H (z : (ℝ × P) × ℝ) := fderiv ℝ f (L z) (1, 0)
  let g (z : ℝ × P) := ∫ t in (0 : ℝ)..1, H (z,t)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_fst)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp hL).clm_apply contDiff_const
  refine ⟨g, contDiff_unit_interval_integral H hH, fun h q => ?_⟩
  have hpath (t : ℝ) : HasDerivAt (fun u => L ((h,q),u)) (h,0) t := by
    simpa only [id_eq, L, mul_one] using
      ((hasDerivAt_id t).const_mul h).prodMk (hasDerivAt_const t q)
  have hc (t : ℝ) : HasDerivAt (fun u => f (L ((h,q),u))) (h * H ((h,q),t)) t := by
    have hd := ((hf.differentiable (by simp) (L ((h,q),t))).hasFDerivAt.comp_hasDerivAt t (hpath t))
    rw [show (h,(0 : P)) = h • ((1 : ℝ), (0 : P)) by simp, map_smul] at hd
    exact hd
  have hcont : Continuous (fun t : ℝ => h * H ((h,q),t)) :=
    continuous_const.mul (hH.continuous.comp (continuous_const.prodMk continuous_id))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hFTC
  simpa only [L, mul_one, mul_zero, hzero, sub_zero, g] using hFTC.symm

private theorem iteratedDeriv_wavelength_mul (g : ℝ → ℝ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    iteratedDeriv (n+1) (fun h : ℝ => h * g h) 0 =
      (n+1 : ℝ) * iteratedDeriv n g 0 := by
  have hi : ContDiffAt ℝ (n+1 : ℕ) (fun h : ℝ => h) 0 := contDiff_id.contDiffAt
  have hgn : ContDiffAt ℝ (n+1 : ℕ) g 0 :=
    (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [iteratedDeriv_fun_mul hi hgn]
  simp only [iteratedDeriv_fun_id_zero]
  rw [Finset.sum_eq_single 1]
  · simp [Nat.choose_one_right]
  · intro b _ hb
    simp [hb]
  · simp

/-- If the first n+1 wavelength coefficients vanish jointly, the remainder
has a jointly smooth factor of order n+1. The same order then survives
derivatives in the slow variables. -/
theorem exists_smooth_wavelength_pow_factor (f : ℝ × P → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ)
    (hzero : ∀ q, ∀ i ≤ n, iteratedDeriv i (fun h => f (h,q)) 0 = 0) :
    ∃ G : ℝ × P → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ h q, f (h,q) = h ^ (n+1) * G (h,q) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g, hg, he⟩ := exists_wavelength_factor f hf (fun q => by simpa using hzero q 0 le_rfl)
    exact ⟨g, hg, fun h q => by simpa only [Nat.zero_add, pow_one] using he h q⟩
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := exists_wavelength_factor f hf
      (fun q => by simpa using hzero q 0 (Nat.zero_le _))
    have hgzero (q : P) (i : ℕ) (hi : i ≤ n) :
        iteratedDeriv i (fun h => g (h,q)) 0 = 0 := by
      have hF := hzero q (i+1) (Nat.succ_le_succ hi)
      rw [show (fun h => f (h,q)) = fun h => h * g (h,q) from funext fun h => he h q,
        iteratedDeriv_wavelength_mul (fun h => g (h,q))
          (hg.comp (contDiff_id.prodMk contDiff_const)) i] at hF
      exact (mul_eq_zero.mp hF).resolve_left (by positivity)
    obtain ⟨G, hG, hGval⟩ := ih g hg hgzero
    refine ⟨G, hG, fun h q => ?_⟩
    rw [he, hGval, pow_succ' h (n+1)]
    ring

/-- A smooth factor of a periodic remainder retains its period, including
at zero wavelength by continuity. -/
theorem exists_smooth_periodic_wavelength_pow_factor (f : ℝ × (P × ℝ) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {T : ℝ}
    (hper : ∀ h q, Function.Periodic (fun s => f (h,q,s)) T) (n : ℕ)
    (hzero : ∀ x, ∀ i ≤ n, iteratedDeriv i (fun h => f (h,x)) 0 = 0) :
    ∃ G : ℝ × (P × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∀ h q, Function.Periodic (fun s => G (h,q,s)) T) ∧
      ∀ h x, f (h,x) = h ^ (n+1) * G (h,x) := by
  obtain ⟨G, hG, he⟩ := exists_smooth_wavelength_pow_factor f hf n hzero
  refine ⟨G, hG, fun h q s => ?_, he⟩
  have hc (t : ℝ) : Continuous (fun h : ℝ => G (h,q,t)) :=
    hG.continuous.comp (continuous_id.prodMk continuous_const)
  have hne : EqOn (fun h : ℝ => G (h,q,s+T)) (fun h : ℝ => G (h,q,s)) ({0}ᶜ : Set ℝ) := by
    intro u hu
    have hn : u ≠ 0 := by simpa using hu
    apply mul_left_cancel₀ (pow_ne_zero (n+1) hn)
    change u ^ (n+1) * G (u,q,s+T) = u ^ (n+1) * G (u,q,s)
    rw [← he u (q,s+T), ← he u (q,s)]
    exact hper u q s
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hc _) (hc _) hne) h

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smooth_wavelength_pow_factor
#print axioms PLaplaceGenus.Wolff.exists_smooth_periodic_wavelength_pow_factor
