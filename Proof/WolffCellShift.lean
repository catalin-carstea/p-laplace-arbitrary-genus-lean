import Proof.WolffJointCorrector
import Mathlib.Analysis.Calculus.Deriv.Shift

open MeasureTheory
open scoped Interval

namespace PLaplaceGenus.Wolff

/-- The actual cell operator with its coefficients evaluated at the shifted phase. -/
noncomputable def shiftedCellOperator {p : ℝ} (hp : 1 < p) (θ : ℝ)
    (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  (p - 1) * (B11 hp (s + θ) * v s + B12 hp (s + θ) * deriv v s) +
    deriv (fun t => B12 hp (t + θ) * v t + B22 hp (t + θ) * deriv v t) s

theorem shiftedCellOperator_translate {p : ℝ} (hp : 1 < p) (θ : ℝ)
    (v : ℝ → ℝ) (s : ℝ) :
    shiftedCellOperator hp θ (fun t => v (t + θ)) s = cellOperator hp v (s + θ) := by
  simp only [shiftedCellOperator, cellOperator, deriv_comp_add_const]
  rw [← deriv_comp_add_const (fun t => B12 hp t * v t + B22 hp t * deriv v t) θ s]

/-- The weighted pairing on one period with the shifted weight. -/
noncomputable def shiftedCellPair {p : ℝ} (hp : 1 < p) (θ : ℝ)
    (u v : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..period p, cellWeight hp (s + θ) * u s * v s

theorem shiftedCellPair_translate {p : ℝ} (hp : 1 < p) (θ : ℝ) (u v : ℝ → ℝ)
    (hu : Function.Periodic u (period p)) (hv : Function.Periodic v (period p)) :
    shiftedCellPair hp θ (fun s => u (s + θ)) (fun s => v (s + θ)) = cellPair hp u v := by
  let f (s : ℝ) := cellWeight hp s * u s * v s
  have hper : Function.Periodic f (period p) := fun s => by simp only [f, cellWeight_periodic hp s, hu s, hv s]
  change (∫ s in (0 : ℝ)..period p, f (s + θ)) = ∫ s in (0 : ℝ)..period p, f s
  simpa only [intervalIntegral.integral_comp_add_right, zero_add, add_comm (period p) θ]
    using hper.intervalIntegral_add_eq θ 0

noncomputable def jointCellTranslate {P : Type*} (θ : P → ℝ)
    (U : P × ℝ → ℝ) (z : P × ℝ) : ℝ := U (z.1, z.2 + θ z.1)

private theorem jointCellTranslate_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {θ : P → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    {U : P × ℝ → ℝ} (hU : ContDiff ℝ (⊤ : ℕ∞) U) :
    ContDiff ℝ (⊤ : ℕ∞) (jointCellTranslate θ U) :=
  hU.comp (contDiff_fst.prodMk (contDiff_snd.add (hθ.comp contDiff_fst)))

private theorem jointCellTranslate_periodic {P : Type*} (θ : P → ℝ) {U : P × ℝ → ℝ} {T : ℝ}
    (hU : ∀ q : P, Function.Periodic (fun s => U (q,s)) T) (q : P) :
    Function.Periodic (fun s => jointCellTranslate θ U (q,s)) T := by
  intro s
  change U (q,s + T + θ q) = U (q,s + θ q)
  rw [add_right_comm]
  exact hU q (s + θ q)

/-- The shifted inverse used at each periodic correction step. The equation
and both normalization conditions use the shifted coefficients and weight. -/
theorem joint_shifted_projected_cell_corrector
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : ℝ} (hp : 1 < p)
    (θ : P → ℝ) (F : P × ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hper : ∀ q : P, Function.Periodic (fun s => F (q,s)) (period p)) :
    let S := jointNormalize hp (jointCellTranslate (-θ) F)
    let R := jointCellTranslate θ (jointNormalizedVariation hp S)
    ContDiff ℝ (⊤ : ℕ∞) R ∧
    ∀ q : P, Function.Periodic (fun s => R (q,s)) (period p) ∧
      (∀ s, shiftedCellOperator hp (θ q) (fun t => R (q,t)) s = jointCellTranslate θ S (q,s)) ∧
      shiftedCellPair hp (θ q) (fun s => R (q,s)) (fun s => profile hp (s + θ q)) = 0 ∧
      shiftedCellPair hp (θ q) (fun s => R (q,s)) (fun s => velocity hp (s + θ q)) = 0 := by
  obtain ⟨hR, hq⟩ := joint_projected_cell_corrector hp (jointCellTranslate (-θ) F)
    (jointCellTranslate_smooth hθ.neg hF) (jointCellTranslate_periodic (-θ) hper)
  refine ⟨jointCellTranslate_smooth hθ hR, fun q => ?_⟩
  let U := jointNormalizedVariation hp (jointNormalize hp (jointCellTranslate (-θ) F))
  refine ⟨jointCellTranslate_periodic θ (fun q => (hq q).1) q, ?_, ?_, ?_⟩
  · intro s
    change shiftedCellOperator hp (θ q) (fun t => U (q,t + θ q)) s = _
    rw [shiftedCellOperator_translate hp (θ q) (fun t => U (q,t)) s]
    exact (hq q).2.1 (s + θ q)
  · change shiftedCellPair hp (θ q) (fun s => U (q,s + θ q)) (fun s => profile hp (s + θ q)) = 0
    rw [shiftedCellPair_translate hp _ _ _ (hq q).1 (profile_periodic hp)]
    exact (hq q).2.2.1
  · change shiftedCellPair hp (θ q) (fun s => U (q,s + θ q)) (fun s => velocity hp (s + θ q)) = 0
    rw [shiftedCellPair_translate hp _ _ _ (hq q).1 (velocity_periodic hp)]
    exact (hq q).2.2.2

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.joint_shifted_projected_cell_corrector
