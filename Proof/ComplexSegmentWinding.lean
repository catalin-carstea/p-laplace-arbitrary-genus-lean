import Proof.CriticalIndexModel

open unitInterval

namespace PLaplaceGenus

/-- Closed complex curves have equal winding when their pointwise
straight-line homotopy avoids zero. -/
theorem complex_segment_winding_eq (a b : C(I, ℂ))
    (ha : a 0 = a 1) (hb : b 0 = b 1)
    (hsegment : ∀ (s t : I), a t + (s : ℝ) • (b t - a t) ≠ 0) :
    ∃ (z z' : Circle) (γ : Path z z) (η : Path z' z'),
      (∀ t, (γ t : ℂ) = a t / ‖a t‖) ∧
      (∀ t, (η t : ℂ) = b t / ‖b t‖) ∧ circleWinding γ = circleWinding η := by
  let G (st : I × I) := a st.2 + (st.1 : ℝ) • (b st.2 - a st.2)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hGne (st : I × I) : G st ≠ 0 := hsegment st.1 st.2
  let H : C(I × I, Circle) :=
    ⟨fun st => normalizeComplex (G st) (hGne st), continuous_normalizeComplex G hG hGne⟩
  have hH (st : I × I) : (H st : ℂ) = G st / ‖G st‖ := coe_normalizeComplex (G st) (hGne st)
  have hperiod (s : I) : H (s,0) = H (s,1) := by
    apply Subtype.ext
    rw [hH, hH]
    simp only [G, ha, hb]
  let γ : Path (H (0,0)) (H (0,0)) :=
    ⟨⟨fun t => H (0,t), H.continuous.comp (by fun_prop)⟩, rfl, (hperiod 0).symm⟩
  let η : Path (H (1,0)) (H (1,0)) :=
    ⟨⟨fun t => H (1,t), H.continuous.comp (by fun_prop)⟩, rfl, (hperiod 1).symm⟩
  refine ⟨H (0,0), H (1,0), γ, η, ?_, ?_,
    circleWinding_free_homotopy γ η H (fun _ => rfl) (fun _ => rfl) hperiod⟩
  · intro t
    change (H (0,t) : ℂ) = _
    rw [hH]
    simp [G]
  · intro t
    change (H (1,t) : ℂ) = _
    rw [hH]
    simp [G]

end PLaplaceGenus

#print axioms PLaplaceGenus.complex_segment_winding_eq

