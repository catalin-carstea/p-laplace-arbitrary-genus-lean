import Mathlib.Topology.MetricSpace.Snowflaking
import TauCeti.Topology.MetricSpace.Holder

noncomputable section

open Function Set Metric
open scoped NNReal

namespace PLaplaceGenus

/-- A bounded real Hölder function on a subset extends to the same Hölder
class and the same uniform bound on the ambient metric space. -/
theorem exists_bounded_holder_extension
    {X : Type*} [MetricSpace X] {s : Set X} {C α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    {f : X → ℝ} (hf : HolderOnWith C α f s) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ s, |f x| ≤ B) :
    ∃ g : X → ℝ, HolderWith C α g ∧ EqOn g f s ∧ ∀ x, |g x| ≤ B := by
  let S := Snowflaking X (α : ℝ) hα hα₁
  let e : X ≃ S := Snowflaking.toSnowflaking
  let u : S → ℝ := f ∘ e.symm
  have hu : LipschitzOnWith C u (e '' s) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change dist (f (e.symm (e x))) (f (e.symm (e y))) ≤ (C : ℝ) * dist (e x) (e y)
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hf.dist_le hx hy
  obtain ⟨v, hv, heq⟩ := hu.extend_real
  let clip (r : ℝ) := max (-B) (min B r)
  have hclip : LipschitzWith 1 clip := by
    have h := (LipschitzWith.const (-B)).max ((LipschitzWith.const B).min LipschitzWith.id)
    simpa [clip] using (h : LipschitzWith (max 0 (max 0 1))
      (fun r : ℝ => max (-B) (min B (id r))))
  let g := clip ∘ v ∘ e
  have hvg := hclip.comp hv
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
    intro x _ y _
    have h := hvg.dist_le_mul (e x) (e y)
    have hd : dist (e x) (e y) = dist x y ^ (α : ℝ) := rfl
    rw [hd] at h
    simpa only [one_mul, Function.comp_apply, g] using h
  · intro x hx
    have hvx : v (e x) = f x := by
      simpa only [u, Function.comp_apply, e.symm_apply_apply] using (heq (mem_image_of_mem e hx)).symm
    obtain ⟨hl, hr⟩ := abs_le.mp (hb x hx)
    simp only [g, Function.comp_apply, hvx, clip, min_eq_right hr, max_eq_right hl]
  · intro x
    exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_left _ _)⟩

#print axioms exists_bounded_holder_extension

end PLaplaceGenus
