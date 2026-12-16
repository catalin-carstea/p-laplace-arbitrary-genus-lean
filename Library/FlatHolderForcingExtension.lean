import ReflectedHalfBallSchauder
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

noncomputable section

set_option maxHeartbeats 2100000

open Function Set Metric TauCeti
open scoped ContDiff NNReal

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A source on a closed half of an open ball, zero on the face, extends to odd compact
Hölder forcing while retaining its exact values on a smaller half-ball. -/
theorem exists_compact_holder_odd_forcing_extension (k : Fin 2) {α K M : ℝ≥0}
    (hα : α ≤ 1) {r : ℝ} (hr : 0 < r) {f : E → ℝ}
    (hf : HolderOnWith K α f (ball (0 : E) (2 * r) ∩ {x : E | 0 ≤ x k}))
    (hM : ∀ x ∈ ball (0 : E) (2 * r) ∩ {x : E | 0 ≤ x k}, ‖f x‖ ≤ M)
    (hz : ∀ x ∈ ball (0 : E) (2 * r), x k = 0 → f x = 0) :
    ∃ (g : E → ℝ) (K' M' : ℝ≥0), HolderWith K' α g ∧ (∀ x, ‖g x‖ ≤ M') ∧
      support g ⊆ closedBall (0 : E) (2 * r) ∧
      (∀ x, g (flatReflection k x) = -g x) ∧
      EqOn g f (closedBall (0 : E) r ∩ {x : E | 0 ≤ x k}) := by
  let U := ball (0 : E) (2 * r)
  let R := flatReflection k
  let ell : E →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let F := flatOddExtension k f
  have hR (x : E) : R x ∈ U ↔ x ∈ U := by
    simp only [U, mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hodd {x : E} (hx : x ∈ U) : F (R x) = -F x := by
    rcases lt_trichotomy (x k) 0 with hxneg | hxzero | hxpos
    · simp [F, R, flatOddExtension, hxneg.le, hxneg.not_ge]
    · simp [F, R, flatOddExtension, hxzero, hz x hx hxzero]
    · have hn : ¬0 ≤ -(x k) := by simpa using hxpos
      simp [F, R, flatOddExtension, hxpos.le, hn]
  have hF : HolderOnWith (2 * K) α F U := by
    rw [two_mul]
    apply holderOnWith_of_flatSplit ell (convex_ball 0 (2 * r))
    · apply HolderOnWith.of_dist_le
      intro x hx y hy
      have hx' : x ∈ U ∧ 0 ≤ x k := hx
      have hy' : y ∈ U ∧ 0 ≤ y k := hy
      simpa only [F, flatOddExtension, ite_eq_left hx'.2, ite_eq_left hy'.2] using hf.dist_le hx' hy'
    · apply HolderOnWith.of_dist_le
      intro x hx y hy
      have hx' : x ∈ U ∧ x k ≤ 0 := hx
      have hy' : y ∈ U ∧ y k ≤ 0 := hy
      have hxR : R x ∈ U ∧ 0 ≤ R x k := ⟨(hR x).2 hx'.1, by simpa [R] using hx'.2⟩
      have hyR : R y ∈ U ∧ 0 ≤ R y k := ⟨(hR y).2 hy'.1, by simpa [R] using hy'.2⟩
      have hxF : F x = -f (R x) := by
        have hh := hodd hx'.1
        change (if 0 ≤ R x k then f (R x) else -f (flatReflection k (R x))) = -F x at hh
        rw [ite_eq_left hxR.2] at hh
        linarith
      have hyF : F y = -f (R y) := by
        have hh := hodd hy'.1
        change (if 0 ≤ R y k then f (R y) else -f (flatReflection k (R y))) = -F y at hh
        rw [ite_eq_left hyR.2] at hh
        linarith
      rw [hxF, hyF, dist_neg_neg]
      simpa only [LinearIsometryEquiv.dist_map] using hf.dist_le hxR hyR
  have hFM (x : E) (hx : x ∈ U) : ‖F x‖ ≤ M := by
    by_cases hk : 0 ≤ x k
    · simpa [F, flatOddExtension, hk] using hM x ⟨hx, hk⟩
    · simpa [F, R, flatOddExtension, hk] using hM (R x)
        ⟨(hR x).2 hx, by simp [R, (le_of_not_ge hk)]⟩
  let b : ContDiffBump (0 : E) := ⟨r, 3 * r / 2, hr, by linarith⟩
  let chi (x : E) := (2⁻¹ : ℝ) • (b x + b (R x))
  have hcb : ContDiff ℝ 1 chi :=
    (b.contDiff.add (b.contDiff.comp R.toContinuousLinearMap.contDiff)).const_smul (2⁻¹ : ℝ)
  have hb0 (x : E) (hx : x ∉ U) : b x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hx' : x ∈ closedBall (0 : E) (3 * r / 2) := b.tsupport_eq ▸ h
    exact hx (closedBall_subset_ball (by linarith) hx')
  have hχ0 (x : E) (hx : x ∉ U) : chi x = 0 := by
    simp [chi, hb0 x hx, hb0 (R x) (fun h => hx ((hR x).1 h))]
  have hcbS : HasCompactSupport chi := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (2 * r))
    intro x hx
    apply ball_subset_closedBall
    by_contra hn
    exact hx (hχ0 x hn)
  obtain ⟨L, hL, hLM⟩ := hcb.exists_holderWith_and_norm_le_of_hasCompactSupport hcbS hα
  have hχR (x : E) : chi (R x) = chi x := by
    change (2⁻¹ : ℝ) • (b (R x) + b (flatReflection k (flatReflection k x))) =
      (2⁻¹ : ℝ) • (b x + b (R x))
    rw [flatReflection_self_self, add_comm]
  let g (x : E) := chi x • F x
  refine ⟨g, L * (2 * K) + M * L, L * M,
    hL.smul_of_eq_zero hF hLM hFM hχ0, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · rw [show g x = chi x • F x from rfl, norm_smul]
      exact_mod_cast mul_le_mul (hLM x) (hFM x hx) (norm_nonneg _) L.coe_nonneg
    · simpa [g, hχ0 x hx] using (mul_nonneg L.coe_nonneg M.coe_nonneg)
  · intro x hx
    apply ball_subset_closedBall
    by_contra hn
    exact hx (by simp [g, hχ0 x hn])
  · intro x
    change chi (R x) • F (R x) = -(chi x • F x)
    by_cases hx : x ∈ U
    · rw [hodd hx, hχR, smul_neg]
    · rw [hχ0 x hx, hχ0 (R x) (fun hh => hx ((hR x).1 hh)), zero_smul, zero_smul, neg_zero]
  · intro x hx
    have hxR : R x ∈ closedBall (0 : E) r := by
      simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hx.1
    have hχ : chi x = 1 := by
      change (2⁻¹ : ℝ) • (b x + b (R x)) = 1
      rw [b.one_of_mem_closedBall hx.1, b.one_of_mem_closedBall hxR]
      norm_num
    have hp : 0 ≤ x k := hx.2
    simp [g, hχ, F, flatOddExtension, hp]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_compact_holder_odd_forcing_extension
