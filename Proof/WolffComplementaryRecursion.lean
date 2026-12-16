import Proof.WolffProfileCorrectionStep
import Proof.WolffComplementMoments
import Proof.WolffDeterministicCellCorrector

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem sub_shiftedComplement_eq_modes {p : ℝ} (hp : 1 < p) (θ : P → ℝ)
    (F : P × ℝ → ℝ) (q : P) (s : ℝ) :
    let g (t : ℝ) := jointCellTranslate (-θ) F (q,t)
    F (q,s) - jointShiftedComplement hp θ F (q,s) =
      projectionA hp g * profile hp (s + θ q) +
        projectionB hp g * velocity hp (s + θ q) := by
  let g (t : ℝ) := jointCellTranslate (-θ) F (q,t)
  have hg : g (s + θ q) = F (q,s) := by
    simp [g, jointCellTranslate, add_assoc]
  change F (q,s) - normalized hp g (s + θ q) = _
  unfold normalized
  simp only [Pi.sub_apply, hg]
  ring

/-- Iterating specified normalized cell inverses gives a profile as a
function of the free slow amplitude and phase. -/
noncomputable def complementaryProfileRecursion {p : ℝ} (hp : 1 < p)
    (J : E → E) (ℓ : P → Fin 2 → ℝ) (Y : Fin 3 → (P × ℝ) → P × ℝ)
    (b θ : P → ℝ) : ℕ → ℝ × (P × ℝ) → ℝ
  | 0 => fun z => modulatedLeadingProfile hp b θ z.2
  | n + 1 =>
    let V := complementaryProfileRecursion hp J ℓ Y b θ n
    let F := wavelengthCoefficient (jointProfileResidual p J ℓ Y V) (n + 1)
    addProfileCorrection V (scaledJointCellCorrector hp b θ F) (n + 1)

set_option linter.deprecated false in
/-- For every finite order, successive actual cell corrections place
each positive residual coefficient through that order in the shifted
two-mode kernel, with the slow amplitude and phase held free. -/
theorem complementaryProfileRecursion_specification {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 3 → (P × ℝ) → P × ℝ) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hphase : ∀ x, Y 2 x = (0,1))
    (hperiodic : ∀ i q, Periodic (fun s => Y i (q,s)) (period p))
    (b θ : P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hJnear : ∀ q s, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (s + θ q))] radialPFlux p)
    (N : ℕ) :
    let V := complementaryProfileRecursion hp J ℓ Y b θ N
    ContDiff ℝ (⊤ : ℕ∞) V ∧
      (∀ h q, Periodic (fun s => V (h,q,s)) (period p)) ∧
      (fun x => V (0,x)) = modulatedLeadingProfile hp b θ ∧
      (∀ n, 0 < n → n ≤ N → ∃ a d : P → ℝ, ∀ q s,
        wavelengthCoefficient (jointProfileResidual p J ℓ Y V) n (q,s) =
          a q * profile hp (s + θ q) + d q * velocity hp (s + θ q)) ∧
      ∀ q, shiftedProfileMoments hp (θ q)
          (fun s => wavelengthCoefficient (jointProfileResidual p J ℓ Y V) 1 (q,s)) =
        shiftedProfileMoments hp (θ q) (fun s => wavelengthCoefficient
          (jointProfileResidual p J ℓ Y (fun z => modulatedLeadingProfile hp b θ z.2)) 1 (q,s)) := by
  induction N with
  | zero =>
    simp only [complementaryProfileRecursion]
    refine ⟨(modulatedLeadingProfile_smooth hp hb hθ).comp contDiff_snd,
      fun _ => modulatedLeadingProfile_periodic hp b θ, trivial, ?_, fun _ => trivial⟩
    intro n hn hle
    exact (hn.not_ge hle).elim
  | succ N ih =>
    let V := complementaryProfileRecursion hp J ℓ Y b θ N
    obtain ⟨hV, hVper, hV₀, hspan, hmoment⟩ := ih
    let j := N + 1
    let F := wavelengthCoefficient (jointProfileResidual p J ℓ Y V) j
    have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
      contDiff_wavelengthCoefficient _ (contDiff_jointProfileResidual p J hJ ℓ hℓ Y hY V hV) j
    have hFper : ∀ q, Periodic (fun s => F (q,s)) (period p) :=
      wavelengthCoefficient_periodic _ (jointProfileResidual_periodic p (period p) J ℓ Y hperiodic V hVper) j
    let R := scaledJointCellCorrector hp b θ F
    obtain ⟨hR, hRe⟩ := scaledJointCellCorrector_specification hp b θ F hb hθ hF hFper
    have hj : 0 < j := Nat.zero_lt_succ N
    have hNext : complementaryProfileRecursion hp J ℓ Y b θ (N+1) =
        addProfileCorrection V R j := rfl
    dsimp only
    rw [hNext]
    refine ⟨addProfileCorrection_smooth V R j hV hR,
      addProfileCorrection_periodic V R j hVper (fun q => (hRe q).1), ?_, ?_, ?_⟩
    · simpa only [addProfileCorrection, zero_pow hj.ne', zero_mul, add_zero] using hV₀
    · intro n hn hnj
      have hstep (q : P) (s : ℝ) := wavelengthCoefficient_addProfileCorrection hp J hJ ℓ Y hY
        hphase hb hθ V hV hV₀ R hR q s (hJnear q) hj hnj
      by_cases he : n = j
      · subst n
        refine ⟨fun q => projectionA hp (fun t => jointCellTranslate (-θ) F (q,t)),
          fun q => projectionB hp (fun t => jointCellTranslate (-θ) F (q,t)), fun q s => ?_⟩
        rw [hstep q s, if_pos rfl, (hRe q).2.1 s, ← sub_eq_add_neg]
        exact sub_shiftedComplement_eq_modes hp θ F q s
      · have hnN : n ≤ N := Nat.le_of_lt_succ (lt_of_le_of_ne hnj he)
        obtain ⟨a, d, e⟩ := hspan n hn hnN
        refine ⟨a, d, fun q s => ?_⟩
        rw [hstep q s, if_neg he, add_zero, e q s]
    · intro q
      have hstep (s : ℝ) := wavelengthCoefficient_addProfileCorrection hp J hJ ℓ Y hY
        hphase hb hθ V hV hV₀ R hR q s (hJnear q) hj hj
      by_cases he : 1 = j
      · have e : (fun s => wavelengthCoefficient
              (jointProfileResidual p J ℓ Y (addProfileCorrection V R j)) 1 (q,s)) =
            (fun s => F (q,s) - jointShiftedComplement hp θ F (q,s)) := by
          funext s
          have heF : wavelengthCoefficient (jointProfileResidual p J ℓ Y V) 1 (q,s) = F (q,s) := by
            rw [he]
          rw [hstep s, if_pos he, (hRe q).2.1 s, heF, ← sub_eq_add_neg]
        rw [e, shiftedProfileMoments_sub_jointShiftedComplement hp θ F hF hFper]
        simpa only [F, ← he] using hmoment q
      · have e : (fun s => wavelengthCoefficient
              (jointProfileResidual p J ℓ Y (addProfileCorrection V R j)) 1 (q,s)) =
            (fun s => wavelengthCoefficient (jointProfileResidual p J ℓ Y V) 1 (q,s)) := by
          funext s
          rw [hstep s, if_neg he, add_zero]
        rw [e, hmoment q]

/-- For every finite order, successive actual cell corrections place
each positive residual coefficient through that order in the shifted
two-mode kernel, with the slow amplitude and phase held free. -/
theorem exists_complementary_profile_recursion {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 3 → (P × ℝ) → P × ℝ) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hphase : ∀ x, Y 2 x = (0,1))
    (hperiodic : ∀ i q, Periodic (fun s => Y i (q,s)) (period p))
    (b θ : P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hJnear : ∀ q s, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (s + θ q))] radialPFlux p)
    (N : ℕ) :
    ∃ V : ℝ × (P × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V ∧
      (∀ h q, Periodic (fun s => V (h,q,s)) (period p)) ∧
      (fun x => V (0,x)) = modulatedLeadingProfile hp b θ ∧
      (∀ n, 0 < n → n ≤ N → ∃ a d : P → ℝ, ∀ q s,
        wavelengthCoefficient (jointProfileResidual p J ℓ Y V) n (q,s) =
          a q * profile hp (s + θ q) + d q * velocity hp (s + θ q)) ∧
      ∀ q, shiftedProfileMoments hp (θ q)
          (fun s => wavelengthCoefficient (jointProfileResidual p J ℓ Y V) 1 (q,s)) =
        shiftedProfileMoments hp (θ q) (fun s => wavelengthCoefficient
          (jointProfileResidual p J ℓ Y (fun z => modulatedLeadingProfile hp b θ z.2)) 1 (q,s)) := by
  exact ⟨complementaryProfileRecursion hp J ℓ Y b θ N,
    complementaryProfileRecursion_specification hp J hJ ℓ hℓ Y hY hphase hperiodic b θ hb hθ hJnear N⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_complementary_profile_recursion

#print axioms PLaplaceGenus.Wolff.complementaryProfileRecursion_specification
