import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import TauCeti.Topology.MetricSpace.Holder

noncomputable section

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoMetricSpace Y]

/-- Restrict a domain to the closed positive side of a linear functional. -/
def flatPositive (ℓ : E →L[ℝ] ℝ) (U : Set E) : Set E := U ∩ {x | 0 ≤ ℓ x}

/-- Restrict a domain to the closed negative side of a linear functional. -/
def flatNegative (ℓ : E →L[ℝ] ℝ) (U : Set E) : Set E := U ∩ {x | ℓ x ≤ 0}

/-- Glue derivative fields from both sides of a flat interface, when their
values and derivatives agree on the interface. -/
theorem hasFDerivAt_flatGlue
    (ℓ : E →L[ℝ] ℝ) {U : Set E} (hU : IsOpen U)
    {fp fm : E → F} {Dp Dm : E → E →L[ℝ] F}
    (hp : ∀ x ∈ flatPositive ℓ U, HasFDerivWithinAt fp (Dp x) (flatPositive ℓ U) x)
    (hm : ∀ x ∈ flatNegative ℓ U, HasFDerivWithinAt fm (Dm x) (flatNegative ℓ U) x)
    (hf : ∀ x ∈ U, ℓ x = 0 → fp x = fm x)
    (hD : ∀ x ∈ U, ℓ x = 0 → Dp x = Dm x)
    {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => if 0 ≤ ℓ y then fp y else fm y)
      (if 0 ≤ ℓ x then Dp x else Dm x) x := by
  let f (y : E) := if 0 ≤ ℓ y then fp y else fm y
  have heqp : EqOn f fp (flatPositive ℓ U) := fun y hy => ite_eq_left hy.2
  have heqm : EqOn f fm (flatNegative ℓ U) := fun y hy => by
    have hy0 : ℓ y ≤ 0 := hy.2
    rcases hy0.lt_or_eq with hlt | he
    · exact ite_eq_right hlt.not_ge
    · rw [show f y = fp y from ite_eq_left he.symm.le]
      exact hf y hy.1 he
  rcases lt_trichotomy (ℓ x) 0 with hneg | hzero | hpos
  · have hx' : x ∈ flatNegative ℓ U := ⟨hx, hneg.le⟩
    have hs : flatNegative ℓ U ∈ 𝓝 x := inter_mem (hU.mem_nhds hx)
      ((ℓ.continuous.continuousAt.eventually (gt_mem_nhds hneg)).mono fun _ hy => hy.le)
    simp only [ite_eq_right hneg.not_ge]
    exact ((hm x hx').congr heqm (heqm hx')).hasFDerivAt hs
  · have hxp : x ∈ flatPositive ℓ U := ⟨hx, hzero.symm.le⟩
    have hxm : x ∈ flatNegative ℓ U := ⟨hx, hzero.le⟩
    have hpm := (hp x hxp).congr heqp (heqp hxp)
    have hmm := (hm x hxm).congr heqm (heqm hxm)
    rw [← hD x hx hzero] at hmm
    have hs : flatPositive ℓ U ∪ flatNegative ℓ U ∈ 𝓝 x := by
      refine mem_of_superset (hU.mem_nhds hx) fun y hy => ?_
      rcases le_total 0 (ℓ y) with hy' | hy'
      · exact Or.inl ⟨hy, hy'⟩
      · exact Or.inr ⟨hy, hy'⟩
    simp only [hzero, le_refl, ite_true]
    exact (hpm.union hmm).hasFDerivAt hs
  · have hx' : x ∈ flatPositive ℓ U := ⟨hx, hpos.le⟩
    have hs : flatPositive ℓ U ∈ 𝓝 x := inter_mem (hU.mem_nhds hx)
      ((ℓ.continuous.continuousAt.eventually (lt_mem_nhds hpos)).mono fun _ hy => hy.le)
    simp only [ite_eq_left hpos.le]
    exact ((hp x hx').congr heqp (heqp hx')).hasFDerivAt hs

private theorem exists_flat_segment_crossing
    (ℓ : E →L[ℝ] ℝ) {x y : E} (hx : 0 ≤ ℓ x) (hy : ℓ y < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ℓ ((1 - t) • x + t • y) = 0 := by
  have hden : 0 < ℓ x - ℓ y := sub_pos.2 (hy.trans_le hx)
  set t := ℓ x / (ℓ x - ℓ y)
  refine ⟨t, div_nonneg hx hden.le, (div_le_one hden).2 (by linarith), ?_⟩
  simp only [map_add, map_smul, smul_eq_mul, t]
  field_simp [hden.ne']
  ring

/-- Hölder constants on the two closed sides of a flat cut control the
global Hölder constant on any convex domain. -/
theorem holderOnWith_of_flatSplit
    (ℓ : E →L[ℝ] ℝ) {U : Set E} (hU : Convex ℝ U)
    {f : E → Y} {C D α : ℝ≥0}
    (hp : HolderOnWith C α f (flatPositive ℓ U))
    (hm : HolderOnWith D α f (flatNegative ℓ U)) :
    HolderOnWith (C + D) α f U := by
  have hcross {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hx' : 0 ≤ ℓ x) (hy' : ℓ y < 0) :
      dist (f x) (f y) ≤ ((C + D : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
    obtain ⟨t, ht, ht', hzflat⟩ := exists_flat_segment_crossing ℓ hx' hy'
    let z := (1 - t) • x + t • y
    have hzU : z ∈ U := hU hx hy (sub_nonneg.mpr ht') ht (by ring)
    have hzx : dist x z ≤ dist x y := by
      have he : x - z = t • (x - y) := by
        dsimp [z]
        module
      rw [dist_eq_norm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      exact mul_le_of_le_one_left (norm_nonneg _) ht'
    have hzy : dist z y ≤ dist x y := by
      have he : z - y = (1 - t) • (x - y) := by
        dsimp [z]
        module
      rw [dist_eq_norm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht')]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    calc
      dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
      _ ≤ (C : ℝ) * dist x z ^ (α : ℝ) + (D : ℝ) * dist z y ^ (α : ℝ) :=
        add_le_add (hp.dist_le ⟨hx, hx'⟩ ⟨hzU, hzflat.symm.le⟩)
          (hm.dist_le ⟨hzU, hzflat.le⟩ ⟨hy, hy'.le⟩)
      _ ≤ (C : ℝ) * dist x y ^ (α : ℝ) + (D : ℝ) * dist x y ^ (α : ℝ) := by
        gcongr
      _ = _ := by push_cast; ring
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  by_cases hx' : 0 ≤ ℓ x <;> by_cases hy' : 0 ≤ ℓ y
  · exact (hp.mono_const (by simp : C ≤ C + D)).dist_le ⟨hx, hx'⟩ ⟨hy, hy'⟩
  · exact hcross hx hy hx' (lt_of_not_ge hy')
  · rw [dist_comm (f x), dist_comm x]
    exact hcross hy hx hy' (lt_of_not_ge hx')
  · exact (hm.mono_const (by simp : D ≤ C + D)).dist_le
      ⟨hx, (lt_of_not_ge hx').le⟩ ⟨hy, (lt_of_not_ge hy').le⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivAt_flatGlue
#print axioms PLaplaceGenus.holderOnWith_of_flatSplit
