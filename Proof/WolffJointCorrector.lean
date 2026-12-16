import Proof.ParametricIntegration
import Proof.WolffCellVariationProperties

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

noncomputable def jointVariation {P : Type*} {p : ℝ} (hp : 1 < p) (F : P × ℝ → ℝ) : P × ℝ → ℝ :=
  fun z => variationSolution hp (fun s => F (z.1,s)) z.2

/-- The explicit variation-of-parameters formula is smooth jointly in slow
parameters and the phase. -/
theorem jointVariation_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : ℝ} (hp : 1 < p) (F : P × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (jointVariation hp F) := by
  let H₁ : P × ℝ → ℝ := fun z => (cellWeight hp z.2 * velocity hp z.2 / (p - 1)) * F z
  let H₂ : P × ℝ → ℝ := fun z => (-(cellWeight hp z.2 * profile hp z.2) / (p - 1)) * F z
  have hm : ContDiff ℝ (⊤ : ℕ∞) (cellWeight hp) := (cellWeight_smooth hp).of_le le_top
  have hw : ContDiff ℝ (⊤ : ℕ∞) (profile hp) := (profile_smooth hp).of_le le_top
  have hv : ContDiff ℝ (⊤ : ℕ∞) (velocity hp) := (velocity_smooth hp).of_le le_top
  have hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁ := (((hm.comp contDiff_snd).mul (hv.comp contDiff_snd)).div_const _).mul hF
  have hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂ := (((hm.comp contDiff_snd).mul (hw.comp contDiff_snd)).neg.div_const _).mul hF
  have ha := contDiff_joint_primitive H₁ hH₁
  have hb := contDiff_joint_primitive H₂ hH₂
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : P × ℝ =>
      (∫ s in (0 : ℝ)..z.2, H₁ (z.1,s)) * profile hp z.2 +
      (∫ s in (0 : ℝ)..z.2, H₂ (z.1,s)) * velocity hp z.2)
  exact (ha.mul (hw.comp contDiff_snd)).add (hb.mul (hv.comp contDiff_snd))

/-- A weighted Gram moment is smooth as a function of the slow parameter. -/
theorem param_cellPair_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : ℝ} (hp : 1 < p) (U : P × ℝ → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : P => cellPair hp (fun s => U (q,s)) v) := by
  let H : P × ℝ → ℝ := fun z => cellWeight hp z.2 * U z * v z.2
  have hm : ContDiff ℝ (⊤ : ℕ∞) (cellWeight hp) := (cellWeight_smooth hp).of_le le_top
  have hH : ContDiff ℝ (⊤ : ℕ∞) H := ((hm.comp contDiff_snd).mul hU).mul (hv.comp contDiff_snd)
  have hh := contDiff_joint_primitive H hH
  have hc := hh.comp (contDiff_id.prodMk (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : P => period p)))
  exact hc

noncomputable def jointNormalizedVariation {P : Type*} {p : ℝ} (hp : 1 < p) (F : P × ℝ → ℝ) : P × ℝ → ℝ :=
  fun z => normalized hp (variationSolution hp (fun s => F (z.1,s))) z.2

/-- Subtract the actual Gram projection independently on each circle. -/
noncomputable def jointNormalize {P : Type*} {p : ℝ} (hp : 1 < p) (U : P × ℝ → ℝ) :
    P × ℝ → ℝ :=
  fun z => normalized hp (fun s => U (z.1, s)) z.2

/-- Gram normalization preserves joint smoothness. -/
theorem jointNormalize_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : ℝ} (hp : 1 < p) (U : P × ℝ → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U) :
    ContDiff ℝ (⊤ : ℕ∞) (jointNormalize hp U) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (profile hp) := (profile_smooth hp).of_le le_top
  have hv : ContDiff ℝ (⊤ : ℕ∞) (velocity hp) := (velocity_smooth hp).of_le le_top
  have h₁ := param_cellPair_smooth hp U hU (profile hp) hw
  have h₂ := param_cellPair_smooth hp U hU (velocity hp) hv
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : P => projectionA hp (fun s => U (q,s))) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun q : P =>
      (cellPair hp (fun s => U (q,s)) (profile hp) * cellPair hp (velocity hp) (velocity hp) -
       cellPair hp (fun s => U (q,s)) (velocity hp) * cellPair hp (profile hp) (velocity hp)) / gramDet hp)
    exact ((h₁.mul contDiff_const).sub (h₂.mul contDiff_const)).div_const _
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun q : P => projectionB hp (fun s => U (q,s))) := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun q : P =>
      (cellPair hp (fun s => U (q,s)) (velocity hp) * cellPair hp (profile hp) (profile hp) -
       cellPair hp (fun s => U (q,s)) (profile hp) * cellPair hp (profile hp) (velocity hp)) / gramDet hp)
    exact ((h₂.mul contDiff_const).sub (h₁.mul contDiff_const)).div_const _
  change ContDiff ℝ (⊤ : ℕ∞) (fun z : P × ℝ => U z -
    projectionA hp (fun s => U (z.1,s)) * profile hp z.2 -
    projectionB hp (fun s => U (z.1,s)) * velocity hp z.2)
  exact (hU.sub ((hA.comp contDiff_fst).mul (hw.comp contDiff_snd))).sub ((hB.comp contDiff_fst).mul (hv.comp contDiff_snd))

/-- Joint smoothness of the explicit Gram-normalized variation formula. -/
theorem jointNormalizedVariation_smooth {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : ℝ} (hp : 1 < p) (F : P × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (jointNormalizedVariation hp F) := by
  change ContDiff ℝ (⊤ : ℕ∞) (jointNormalize hp (jointVariation hp F))
  exact jointNormalize_smooth hp (jointVariation hp F) (jointVariation_smooth hp F hF)

/-- The explicit normalized variation formula is jointly smooth and gives the
unique periodic normalized cell solution in every compatible fiber. -/
theorem joint_normalized_cell_corrector {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : ℝ} (hp : 1 < p) (F : P × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hper : ∀ q : P, Function.Periodic (fun s => F (q,s)) (period p))
    (horth₁ : ∀ q : P, cellPair hp (fun s => F (q,s)) (profile hp) = 0)
    (horth₂ : ∀ q : P, cellPair hp (fun s => F (q,s)) (velocity hp) = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (jointNormalizedVariation hp F) ∧
    ∀ q : P, Function.Periodic (fun s => jointNormalizedVariation hp F (q,s)) (period p) ∧
      (∀ s, cellOperator hp (fun t => jointNormalizedVariation hp F (q,t)) s = F (q,s)) ∧
      cellPair hp (fun s => jointNormalizedVariation hp F (q,s)) (profile hp) = 0 ∧
      cellPair hp (fun s => jointNormalizedVariation hp F (q,s)) (velocity hp) = 0 ∧
      ∀ u : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
        (∀ s, cellOperator hp u s = F (q,s)) →
        cellPair hp u (profile hp) = 0 → cellPair hp u (velocity hp) = 0 →
        u = fun s => jointNormalizedVariation hp F (q,s) := by
  refine ⟨jointNormalizedVariation_smooth hp F hF, fun q => ?_⟩
  have hFq : ContDiff ℝ (⊤ : ℕ∞) (fun s => F (q,s)) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have ho₁ : (∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F (q,s)) = 0 := by
    change cellPair hp (profile hp) (fun s => F (q,s)) = 0
    rw [cellPair_symm, horth₁ q]
  have ho₂ : (∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F (q,s)) = 0 := by
    change cellPair hp (velocity hp) (fun s => F (q,s)) = 0
    rw [cellPair_symm, horth₂ q]
  obtain ⟨hv, hvp, hve⟩ := variationSolution_regular_periodic_solution hp (fun s => F (q,s)) hFq (hper q) ho₁ ho₂
  obtain ⟨hn, hnp, hne, hn₁, hn₂⟩ := normalized_solution hp (variationSolution hp (fun s => F (q,s))) (fun s => F (q,s)) hv hvp hve
  refine ⟨hnp, hne, hn₁, hn₂, fun u hu hue hu₁ hu₂ => ?_⟩
  exact normalized_cell_solution_unique hp u _ (fun s => F (q,s)) hu hn hue hne hu₁ hu₂ hn₁ hn₂

/-- Every smooth periodic family has a smooth normalized inverse on the
orthogonal part of its exact cell source. -/
theorem joint_projected_cell_corrector {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : ℝ} (hp : 1 < p) (F : P × ℝ → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hper : ∀ q : P, Function.Periodic (fun s => F (q,s)) (period p)) :
    let R := jointNormalizedVariation hp (jointNormalize hp F)
    ContDiff ℝ (⊤ : ℕ∞) R ∧
    ∀ q : P, Function.Periodic (fun s => R (q,s)) (period p) ∧
      (∀ s, cellOperator hp (fun t => R (q,t)) s = jointNormalize hp F (q,s)) ∧
      cellPair hp (fun s => R (q,s)) (profile hp) = 0 ∧
      cellPair hp (fun s => R (q,s)) (velocity hp) = 0 := by
  have hslice (q : P) : Continuous (fun s => F (q,s)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have horth (q : P) := normalized_orthogonal hp _ (hslice q)
  have hnp (q : P) : Function.Periodic (fun s => jointNormalize hp F (q,s)) (period p) := by
    intro s
    simp only [jointNormalize, normalized, Pi.sub_apply, hper q s, profile_periodic hp, velocity_periodic hp]
  obtain ⟨hR, hq⟩ := joint_normalized_cell_corrector hp (jointNormalize hp F)
    (jointNormalize_smooth hp F hF) hnp (fun q => (horth q).1) (fun q => (horth q).2)
  exact ⟨hR, fun q => ⟨(hq q).1, (hq q).2.1, (hq q).2.2.1, (hq q).2.2.2.1⟩⟩

#print axioms joint_projected_cell_corrector
#print axioms joint_normalized_cell_corrector
#print axioms jointNormalizedVariation_smooth
#print axioms jointVariation_smooth
#print axioms param_cellPair_smooth
end PLaplaceGenus.Wolff
