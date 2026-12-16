import Proof.WolffScaledCellCorrector

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Keep the two shifted Gram moments together for a periodic profile. -/
noncomputable def shiftedProfileMoments {p : ℝ} (hp : 1 < p) (θ : ℝ) (F : ℝ → ℝ) : ℝ × ℝ :=
  (shiftedCellPair hp θ F (fun s => profile hp (s+θ)),
    shiftedCellPair hp θ F (fun s => velocity hp (s+θ)))

/-- Removing the complementary component leaves both actual shifted
moments unchanged. -/
theorem shiftedProfileMoments_sub_jointShiftedComplement {p : ℝ} (hp : 1 < p)
    (θ : P → ℝ) (F : P × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFper : ∀ q, Periodic (fun s => F (q,s)) (period p)) (q : P) :
    shiftedProfileMoments hp (θ q)
        (fun s => F (q,s) - jointShiftedComplement hp θ F (q,s)) =
      shiftedProfileMoments hp (θ q) (fun s => F (q,s)) := by
  let g (s : ℝ) := jointCellTranslate (-θ) F (q,s)
  let N := normalized hp g
  have hg : Continuous g := by
    change Continuous (fun s : ℝ => F (q,s+(-θ q)))
    exact hF.continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const))
  have hgper : Periodic g (period p) := by
    intro s
    change F (q,s+period p+(-θ q)) = F (q,s+(-θ q))
    rw [add_right_comm s (period p) (-θ q)]
    exact hFper q _
  have hNper : Periodic N (period p) := fun s => by
    simp only [N, normalized, Pi.sub_apply, hgper s, profile_periodic hp s, velocity_periodic hp s]
  have hcomp : ∀ s, g (s+θ q) = F (q,s) := fun s => by
    simp [g, jointCellTranslate, add_assoc]
  have heComp : (fun s => F (q,s) - jointShiftedComplement hp θ F (q,s)) =
      fun s => (g-N) (s+θ q) := by
    funext s
    change F (q,s) - N (s+θ q) = g (s+θ q) - N (s+θ q)
    rw [hcomp]
  have hN : Continuous N :=
    (hg.sub (continuous_const.mul (profile_smooth hp).continuous)).sub
      (continuous_const.mul (velocity_smooth hp).continuous)
  have hread (u : ℝ → ℝ) (hu : Continuous u) (hper : Periodic u (period p))
      (hm : cellPair hp N u = 0) :
      shiftedCellPair hp (θ q) (fun s => F (q,s) - jointShiftedComplement hp θ F (q,s))
          (fun s => u (s+θ q)) =
        shiftedCellPair hp (θ q) (fun s => F (q,s)) (fun s => u (s+θ q)) := by
    rw [heComp, shiftedCellPair_translate hp _ _ _ (hgper.sub hNper) hper,
      cellPair_sub_left hp hg hN hu, hm, sub_zero, ← shiftedCellPair_translate hp _ g u hgper hper,
      funext hcomp]
  have hnorm := normalized_orthogonal hp g hg
  exact Prod.ext
    (hread (profile hp) (profile_smooth hp).continuous (profile_periodic hp) hnorm.1)
    (hread (velocity hp) (velocity_smooth hp).continuous (velocity_periodic hp) hnorm.2)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.shiftedProfileMoments_sub_jointShiftedComplement
