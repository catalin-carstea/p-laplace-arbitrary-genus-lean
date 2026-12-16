import Proof.WolffAdaptedRelativeProfile
import Proof.WolffUnitProfileFlux

noncomputable section

open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "X" => (P × ℝ)

/-- On compact slow windows the normalized approximate gradient stays
uniformly away from zero for every fast phase. -/
theorem exists_relativeProfile_annulus {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) (V : ℝ × X → ℝ) (Y : Fin 2 → P → P)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hV₀ : V.curry 0 = modulatedLeadingProfile hp b θ)
    (hper : ∀ h q, Periodic (fun s => V (h,q,s)) (period p))
    {K : Set P} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Icc (0 : ℝ) ε, ∀ q ∈ K, ∀ s,
      1/2 ≤ ‖adaptedRelativeProfileCovector hp b θ V Y (h,q,s)‖ ∧
      ‖adaptedRelativeProfileCovector hp b θ V Y (h,q,s)‖ ≤ 3/2 := by
  let A := adaptedRelativeProfileCovector hp b θ V Y
  have hA : ContDiff ℝ (⊤ : ℕ∞) A :=
    contDiff_adaptedRelativeProfileCovector hp b θ V Y hb hθ hV hY
  have hAp := periodic_adaptedRelativeProfileCovector hp b θ V Y hper
  let R (z : ℝ × X) := A z - A (0,z.2)
  have hR : ContDiff ℝ (⊤ : ℕ∞) R := hA.sub (hA.comp (contDiff_const.prodMk contDiff_snd))
  have hRp (q : P) (_ : q ∈ K) (h : ℝ) (_ : h ∈ Icc (0 : ℝ) 1) :
      Periodic (fun s => R (h,q,s)) (period p) := (hAp h q).sub (hAp 0 q)
  have h₀ (q : P) (s : ℝ) : ‖A (0,q,s)‖ = 1 := by
    rw [show A (0,q,s) = unitFastProfileVector hp (s+θ q) from
      adaptedRelativeProfileCovector_zero hp b θ V Y hb hθ hV₀ q s,
      norm_unitFastProfileVector]
  obtain ⟨C,hC,hBound⟩ := exists_uniform_periodic_taylor_bound_of_vanishing R hR hK
    (b := 1) zero_lt_one (period_pos hp) 0 hRp (by
      intro q _ s _ i hi
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst i
      simp [R])
  let M := max 1 C
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let ε := min 1 (1/(2*M))
  have hε : 0 < ε := lt_min zero_lt_one (by positivity)
  refine ⟨ε,hε,fun h hh q hq s => ?_⟩
  have hMsmall : M * h ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left (hh.2.trans (min_le_right _ _)) hM.le
    have he : M * (1/(2*M)) = 1/2 := by field_simp
    exact h.trans_eq he
  have hB : ‖A (h,q,s) - A (0,q,s)‖ ≤ 1/2 := by
    have hTaylor := hBound q hq h ⟨hh.1,hh.2.trans (min_le_left _ _)⟩ s
    exact (by simpa only [R,Nat.zero_add,pow_one] using hTaylor :
      ‖A (h,q,s) - A (0,q,s)‖ ≤ C*h).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) hh.1).trans hMsmall)
  have hs := (abs_norm_sub_norm_le (A (h,q,s)) (A (0,q,s))).trans hB
  rw [h₀] at hs
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  change _ ≤ ‖A (h,q,s)‖ ∧ ‖A (h,q,s)‖ ≤ _
  exact ⟨by linarith, by linarith⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_relativeProfile_annulus
