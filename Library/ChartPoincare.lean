import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped NNReal BigOperators

namespace PLaplaceGenus

section Local

variable {X Y O : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup O] [NormedSpace ℝ O]

/-- Agreement on an overlap bounds the difference of two local mean values
by the local remainders. The representations of the constant one must have
the same nonzero image. -/
theorem overlap_mean_bound (left : X →L[ℝ] O) (right : Y →L[ℝ] O)
    {cX : X} {cY : Y} (hconst : left cX = right cY) (hnonzero : left cX ≠ 0)
    (u : X) (v : Y) (huv : left u = right v) (m n : ℝ) :
    |n - m| ≤ (‖left‖ * ‖u - m • cX‖ + ‖right‖ * ‖v - n • cY‖) / ‖left cX‖ := by
  have heq : (n - m) • left cX = left (u - m • cX) - right (v - n • cY) := by
    simp only [map_sub, map_smul, sub_smul, ← hconst, ← huv]
    abel
  apply (le_div_iff₀ (norm_pos_iff.mpr hnonzero)).2
  calc
    |n - m| * ‖left cX‖ = ‖(n - m) • left cX‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖left (u - m • cX)‖ + ‖right (v - n • cY)‖ := by rw [heq]; exact norm_sub_le _ _
    _ ≤ _ := add_le_add (left.le_opNorm _) (right.le_opNorm _)

/-- A trace that distinguishes the constant one admits a continuous
scalar normalization which vanishes whenever the trace vanishes. -/
theorem exists_normalized_trace (trace : X →L[ℝ] Y) (c : X) (hc : trace c ≠ 0) :
    ∃ scalar : X →L[ℝ] ℝ, scalar c = 1 ∧ ∀ u, trace u = 0 → scalar u = 0 := by
  obtain ⟨g, _, hg⟩ := exists_dual_vector ℝ (trace c) (norm_ne_zero_iff.mpr hc)
  refine ⟨‖trace c‖⁻¹ • g.comp trace, ?_, ?_⟩
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, hg, smul_eq_mul]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)
  · intro u hu
    rw [smul_apply, ContinuousLinearMap.comp_apply, hu, map_zero, smul_zero]

end Local

private theorem anchored_graph_bound {ι : Type*} [Fintype ι] (adj : ι → ι → Prop)
    (r : ι) (connected : ∀ i, Relation.ReflTransGen adj r i)
    (b : ι → ι → ℝ≥0) (a : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (m : ι → ℝ) (d : ℝ), 0 ≤ d →
      |m r| ≤ (a : ℝ) * d →
      (∀ i j, adj i j → |m j - m i| ≤ (b i j : ℝ) * d) →
      ∀ i, |m i| ≤ (C : ℝ) * d := by
  classical
  have per : ∀ i, ∃ c : ℝ≥0, ∀ (m : ι → ℝ) (d : ℝ), 0 ≤ d →
      |m r| ≤ (a : ℝ) * d →
      (∀ i j, adj i j → |m j - m i| ≤ (b i j : ℝ) * d) →
      |m i| ≤ (c : ℝ) * d := by
    intro i
    induction connected i with
    | refl =>
      exact ⟨a, by intros; assumption⟩
    | @tail j k path edge ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c + b j k, ?_⟩
      intro m d hd hr he
      have htri : |m k| ≤ |m k - m j| + |m j| := by
        calc
          |m k| = |(m k - m j) + m j| := by rw [sub_add_cancel]
          _ ≤ |m k - m j| + |m j| := abs_add_le _ _
      have h1 := he j k edge
      have h2 := hc m d hd hr he
      push_cast
      nlinarith
  choose c hc using per
  refine ⟨∑ i, c i, ?_⟩
  intro m d hd hr he i
  have hi : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j hj => zero_le) (Finset.mem_univ i)
  have hi' : (c i : ℝ) ≤ ((∑ j, c j : ℝ≥0) : ℝ) := by exact_mod_cast hi
  exact (hc i m d hd hr he).trans (mul_le_mul_of_nonneg_right hi' hd)

section FiniteFamily

variable {ι : Type*} [Fintype ι]
variable {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
variable {O : ι → ι → Type*}
  [∀ i j, NormedAddCommGroup (O i j)] [∀ i j, NormedSpace ℝ (O i j)]

/-- Local estimates modulo constants glue to a Poincaré bound when the
overlap graph is connected to a chart with a boundary normalization.
The constant is uniform in all the local sections and mean values. -/
theorem exists_poincare_bound_of_overlaps
    (adj : ι → ι → Prop) (root : ι) (connected : ∀ i, Relation.ReflTransGen adj root i)
    (left : ∀ i j, V i →L[ℝ] O i j) (right : ∀ i j, V j →L[ℝ] O i j)
    (one : ∀ i, V i) (trace : V root →L[ℝ] ℝ)
    (htrace : trace (one root) = 1)
    (hconst : ∀ i j, adj i j → left i j (one i) = right i j (one j))
    (hnz : ∀ i j, adj i j → left i j (one i) ≠ 0) (K : ι → ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (u : ∀ i, V i) (m : ι → ℝ) (d : ℝ), 0 ≤ d →
      trace (u root) = 0 →
      (∀ i j, adj i j → left i j (u i) = right i j (u j)) →
      (∀ i, ‖u i - m i • one i‖ ≤ (K i : ℝ) * d) →
      ‖u‖ ≤ (C : ℝ) * d := by
  classical
  let edge (i j : ι) : ℝ≥0 :=
    (‖left i j‖₊ * K i + ‖right i j‖₊ * K j) / ‖left i j (one i)‖₊
  let anchor := ‖trace‖₊ * K root
  obtain ⟨A, hA⟩ := anchored_graph_bound adj root connected edge anchor
  let C := ∑ i, (K i + A * ‖one i‖₊)
  refine ⟨C, fun u m d hd hzero hmatch hlocal => ?_⟩
  have hroot : |m root| ≤ (anchor : ℝ) * d := by
    have heq : trace (u root - m root • one root) = -m root := by
      rw [map_sub, map_smul, hzero, htrace, smul_eq_mul, mul_one, zero_sub]
    calc
      |m root| = ‖trace (u root - m root • one root)‖ := by rw [heq, Real.norm_eq_abs, abs_neg]
      _ ≤ ‖trace‖ * ‖u root - m root • one root‖ := trace.le_opNorm _
      _ ≤ (anchor : ℝ) * d := by
        exact (mul_le_mul_of_nonneg_left (hlocal root) (norm_nonneg _)).trans_eq (by
          push_cast [anchor]
          ring)
  have hedges : ∀ i j, adj i j → |m j - m i| ≤ (edge i j : ℝ) * d := by
    intro i j he
    refine (overlap_mean_bound (left i j) (right i j) (hconst i j he) (hnz i j he)
      (u i) (u j) (hmatch i j he) (m i) (m j)).trans ?_
    have hsum :=
      add_le_add (mul_le_mul_of_nonneg_left (hlocal i) (norm_nonneg (left i j)))
        (mul_le_mul_of_nonneg_left (hlocal j) (norm_nonneg (right i j)))
    refine (div_le_div_of_nonneg_right hsum (norm_nonneg _)).trans_eq ?_
    push_cast [edge]
    ring
  have hm := hA m d hd hroot hedges
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (C : ℝ) * d)).2
  intro i
  have hCi : K i + A * ‖one i‖₊ ≤ C :=
    Finset.single_le_sum (f := fun j => K j + A * ‖one j‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)
  calc
    ‖u i‖ ≤ ‖u i - m i • one i‖ + ‖m i • one i‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u i - m i • one i) (m i • one i)
    _ ≤ (K i : ℝ) * d + ((A : ℝ) * d) * ‖one i‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (hlocal i) (mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _))
    _ = ((K i + A * ‖one i‖₊ : ℝ≥0) : ℝ) * d := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCi) hd

end FiniteFamily

end PLaplaceGenus
