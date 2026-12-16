import WolffDiscRemainderRead
import WolffClassicalAffineJets

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

/-- On radius-two full discs, pointwise scaled profile bounds give the
uniform first derivative and higher L² bounds required by the remainder. -/
theorem fullDisc_radialBackground_of_scaled
    {Ω : Opens E} {h B : ℝ} {ι : Type*} [Fintype ι] (hh : 0 < h) (hB : 0 ≤ B)
    (Q : WolffAffineRemainderCover Ω h ι)
    (hShape : ∀ i, Q.rescaled i = discHalfDiscModel 0 2 false)
    (a : E → E) (ha : ContDiff ℝ ∞ a)
    (hAnn : ∀ x ∈ Ω, 1/2 ≤ ‖a x‖ ∧ ‖a x‖ ≤ 3/2)
    (hJets : ∀ n ≤ 3, ∀ x ∈ Ω, h^n * ‖iteratedFDeriv ℝ n a x‖ ≤ B) (i : ι) :
    ChartRadialBackground (Q.rescaled i) (a ∘ affineDilation (Q.center i) h)
      (B + lpNorm (fun _ : E => B) 2 ((Vol).restrict (discHalfDiscModel 0 2 false))) := by
  let l := affineDilation (Q.center i) h
  let ν := (Vol).restrict (Q.rescaled i)
  let C := lpNorm (fun _ : E => B) 2 ν
  have hC : 0 ≤ C := lpNorm_nonneg
  have hCeq : C = lpNorm (fun _ : E => B) 2 ((Vol).restrict (discHalfDiscModel 0 2 false)) := by
    simp only [C, ν, hShape i]
  have hFinite : IsFiniteMeasure ν := by
    change IsFiniteMeasure ((Vol).restrict (Q.rescaled i))
    rw [hShape i]
    change IsFiniteMeasure ((Vol).restrict (Metric.ball 0 2))
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hIn (x : E) (hx : x ∈ Q.rescaled i) : l x ∈ Ω := by
    apply Q.phys_le i
    change l x ∈ (Q.phys i : Set E)
    rw [← Q.image i]
    exact mem_image_of_mem _ hx
  have hb (n : ℕ) (hn : n ≤ 3) (x : E) (hx : x ∈ Q.rescaled i) :
      ‖iteratedFDeriv ℝ n (a ∘ l) x‖ ≤ B := by
    rw [norm_iteratedFDeriv_comp_affineDilation_on isOpen_univ ha.contDiffOn
      (Q.center i) h hh.le n (Set.mem_univ _)]
    exact hJets n hn _ (hIn x hx)
  have hSmooth : ContDiff ℝ ∞ (a ∘ l) := ha.comp (contDiff_affineDilation (Q.center i) h)
  rw [← hCeq]
  refine ⟨hSmooth, ?_, ?_⟩
  · intro x hx
    exact ⟨(hAnn _ (hIn x hx)).1, (hAnn _ (hIn x hx)).2.trans (by norm_num),
      (hb 1 (by decide) x hx).trans (le_add_of_nonneg_right hC)⟩
  · intro n hn
    have hn' : n ≤ 3 := by
      rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hn : n = 2 ∨ n = 3)
        with h | h <;> omega
    have hStrong : AEStronglyMeasurable (iteratedFDeriv ℝ n (a ∘ l)) ν :=
      (hSmooth.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
    have hConst : MemLp (fun _ : E => B) 2 ν := memLp_const B
    have hAe : ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ n (a ∘ l) x‖ ≤ ‖(fun _ : E => B) x‖ :=
      (ae_restrict_mem (Q.rescaled i).isOpen.measurableSet).mono fun x hx => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hB] using hb n hn' x hx
    refine ⟨hConst.of_le hStrong hAe, ?_⟩
    have hnrm : lpNorm (iteratedFDeriv ℝ n (a ∘ l)) 2 ν ≤ C :=
      ENNReal.toReal_mono hConst.eLpNorm_ne_top (eLpNorm_mono_ae hStrong hAe)
    exact hnrm.trans (le_add_of_nonneg_left hB)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.fullDisc_radialBackground_of_scaled
