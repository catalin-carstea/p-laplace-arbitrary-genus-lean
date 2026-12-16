import Proof.WolffScaledCellCorrector
import Proof.WolffCellInverseLinearity

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*}

/-- The shifted cell inverse given by the checked variation and Gram
formulas, with the complementary projection applied to its source. -/
noncomputable def jointShiftedCellInverse {p : ℝ} (hp : 1 < p)
    (θ : P → ℝ) (F : P × ℝ → ℝ) : P × ℝ → ℝ :=
  jointCellTranslate θ (jointNormalizedVariation hp (jointNormalize hp (jointCellTranslate (-θ) F)))

theorem jointShiftedCellInverse_const_mul {p : ℝ} (hp : 1 < p)
    (θ c : P → ℝ) (F : P × ℝ → ℝ) (q : P) (s : ℝ) :
    jointShiftedCellInverse hp θ (fun z => c z.1 * F z) (q,s) =
      c q * jointShiftedCellInverse hp θ F (q,s) := by
  let f (u : ℝ) := jointCellTranslate (-θ) F (q,u)
  change normalized hp (variationSolution hp (normalized hp (fun u => c q*f u))) (s+θ q) =
    c q * normalized hp (variationSolution hp (normalized hp f)) (s+θ q)
  rw [normalized_const_mul, variationSolution_const_mul, normalized_const_mul]

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem normalized_continuous {p : ℝ} (hp : 1 < p) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (normalized hp f) :=
  (hf.sub (continuous_const.mul (profile_smooth hp).continuous)).sub
    (continuous_const.mul (velocity_smooth hp).continuous)

theorem jointShiftedCellInverse_sub {p : ℝ} (hp : 1 < p) (θ : P → ℝ)
    (F G : P × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (q : P) (s : ℝ) :
    jointShiftedCellInverse hp θ (F-G) (q,s) =
      jointShiftedCellInverse hp θ F (q,s) - jointShiftedCellInverse hp θ G (q,s) := by
  let f (u : ℝ) := jointCellTranslate (-θ) F (q,u)
  let g (u : ℝ) := jointCellTranslate (-θ) G (q,u)
  have hArg : Continuous (fun t : ℝ => (q,t+(-θ q))) :=
    continuous_const.prodMk (continuous_id.add continuous_const)
  have hf : Continuous f := hF.continuous.comp hArg
  have hg : Continuous g := hG.continuous.comp hArg
  have hNf := normalized_continuous hp f hf
  have hNg := normalized_continuous hp g hg
  have h₁ : Continuous (variationSolution hp (normalized hp f)) :=
    continuous_iff_continuousAt.mpr (fun t => (variationSolution_hasDerivAt hp _ hNf t).continuousAt)
  have h₂ : Continuous (variationSolution hp (normalized hp g)) :=
    continuous_iff_continuousAt.mpr (fun t => (variationSolution_hasDerivAt hp _ hNg t).continuousAt)
  change normalized hp (variationSolution hp (normalized hp (f-g))) (s+θ q) =
    normalized hp (variationSolution hp (normalized hp f)) (s+θ q) -
      normalized hp (variationSolution hp (normalized hp g)) (s+θ q)
  rw [normalized_sub hp f g hf hg, variationSolution_sub hp _ _ hNf hNg,
    normalized_sub hp _ _ h₁ h₂]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.jointShiftedCellInverse_const_mul
#print axioms PLaplaceGenus.Wolff.jointShiftedCellInverse_sub
