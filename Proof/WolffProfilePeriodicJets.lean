import Proof.WolffProfileResidualJet

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem profileDirection_phase_periodic {T : ℝ} {Y : P × ℝ → P × ℝ} {u : P × ℝ → ℝ}
    (hY : ∀ q, Periodic (fun s => Y (q,s)) T)
    (hu : ∀ q, Periodic (fun s => u (q,s)) T) (q : P) :
    Periodic (fun s => profileDirection Y u (q,s)) T := by
  intro s
  let a : P × ℝ := (0,T)
  have he : (fun x : P × ℝ => u (x + a)) = u := by
    funext x
    obtain ⟨q',s'⟩ := x
    change u ((q',s') + (0,T)) = u (q',s')
    rw [Prod.mk_add_mk, add_zero]
    exact hu q' s'
  have hd := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := (q,s)) a
  rw [he] at hd
  have hadd : (q,s) + a = (q,s+T) := by simp [a, Prod.mk_add_mk]
  rw [hadd] at hd
  simp only [profileDirection, ← hd, hY q s]

theorem profileJetOf_phase_periodic {T : ℝ} (Y : Fin 3 → (P × ℝ) → P × ℝ)
    (hY : ∀ i q, Periodic (fun s => Y i (q,s)) T) {u : P × ℝ → ℝ}
    (hu : ∀ q, Periodic (fun s => u (q,s)) T) (q : P) :
    Periodic (fun s => profileJetOf Y u (q,s)) T := by
  intro s
  refine Prod.ext (hu q s) (Prod.ext ?_ ?_)
  · funext i
    exact profileDirection_phase_periodic (hY i) hu q s
  · funext i j
    exact profileDirection_phase_periodic (hY i) (profileDirection_phase_periodic (hY j) hu) q s

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.profileJetOf_phase_periodic
