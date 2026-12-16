import Proof.CircleWindingAlgebra
import Mathlib.Analysis.Convex.Basic

open unitInterval Set Metric
namespace PLaplaceGenus

/-- A constant based loop has zero winding. -/
theorem circleWinding_refl (z : Circle) : circleWinding (Path.refl z) = 0 := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective z
  let f : C(I, ℝ) := .const I a
  have hf : Circle.exp ∘ f = Path.refl z := by
    funext t
    exact ha
  have h := circleWinding_eq_increment (Path.refl z) f hf
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  simpa [f] using h

/-- Any loop obtained by mapping a loop in the closed unit disk to the circle
has zero winding. -/
theorem circleWinding_of_disk_extension
    {x : Metric.closedBall (0 : ℂ) 1} (β : Path x x)
    (F : C(Metric.closedBall (0 : ℂ) 1, Circle)) :
    circleWinding (β.map F.continuous) = 0 := by
  let c : Metric.closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
  let R (st : I × I) : Metric.closedBall (0 : ℂ) 1 :=
    ⟨(1 - (st.1 : ℝ)) • (β st.2 : ℂ), by
      change dist ((1 - (st.1 : ℝ)) • (β st.2 : ℂ)) 0 ≤ 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr st.1.2.2)]
      have hb : ‖(β st.2 : ℂ)‖ ≤ 1 := by
        have hb := (β st.2).2
        simpa only [mem_closedBall, dist_zero_right] using hb
      nlinarith [st.1.2.1, st.1.2.2, norm_nonneg (β st.2 : ℂ)]⟩
  have hR : Continuous R := by
    apply Continuous.subtype_mk
    change Continuous (fun st : I × I => (1 - (st.1 : ℝ)) • (β st.2 : ℂ))
    fun_prop
  let H : C(I × I, Circle) := ⟨fun st => F (R st), F.continuous.comp hR⟩
  have h0 (t : I) : H (0, t) = (β.map F.continuous) t := by
    change F (R (0, t)) = F (β t)
    congr 1
    apply Subtype.ext
    simp [R]
  have h1 (t : I) : H (1, t) = (Path.refl (F c)) t := by
    change F (R (1, t)) = F c
    congr 1
    apply Subtype.ext
    simp [R, c]
  have hloop (s : I) : H (s, 0) = H (s, 1) := by
    change F (R (s, 0)) = F (R (s, 1))
    congr 1
    apply Subtype.ext
    simp [R, β.source, β.target]
  exact (circleWinding_free_homotopy (β.map F.continuous) (Path.refl (F c)) H h0 h1 hloop).trans (circleWinding_refl _)

/-- A word of oriented based edge loops; `true` uses the given orientation. -/
noncomputable def orientedWordLoop {E : Type*} {z : Circle} (edge : E → Path z z) : List (E × Bool) → Path z z
  | [] => Path.refl z
  | (e, b) :: rest => (if b then edge e else (edge e).symm).trans (orientedWordLoop edge rest)

def edgeMultiplicity {E : Type*} [DecidableEq E] (word : List (E × Bool)) (e : E) : ℤ :=
  (word.map fun eb => if eb.1 = e then if eb.2 then 1 else -1 else 0).sum

theorem winding_orientedWordLoop {E : Type*} [Fintype E] [DecidableEq E] {z : Circle}
    (edge : E → Path z z) (word : List (E × Bool)) :
    circleWinding (orientedWordLoop edge word) =
      ∑ e, edgeMultiplicity word e * circleWinding (edge e) := by
  induction word with
  | nil => simp [orientedWordLoop, edgeMultiplicity, circleWinding_refl]
  | cons eb rest ih =>
    obtain ⟨e, b⟩ := eb
    simp only [orientedWordLoop, circleWinding_trans, ih, edgeMultiplicity, List.map_cons, List.sum_cons]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    cases b <;> simp [circleWinding_reverse]

theorem circleWinding_cast {z z' : Circle} (γ : Path z z) (h : z' = z) :
    circleWinding (γ.cast h h) = circleWinding γ := by
  subst z'
  rfl

/-- A finite based cell decomposition with disk-extendable cell maps and
signed edge cancellation: the outer winding is the sum of the inner windings.
The combinatorial cancellation hypothesis is independent of the maps. -/
theorem surfaceIndex_of_cell_cancellation
    {E C K : Type*} [Fintype E] [DecidableEq E] [Fintype C] [Fintype K]
    {z : Circle} (edge : E → Path z z)
    (cellWord : C → List (E × Bool)) (outerWord : List (E × Bool))
    (innerWord : K → List (E × Bool))
    (x : C → Metric.closedBall (0 : ℂ) 1)
    (β : ∀ c, Path (x c) (x c))
    (F : C → C(Metric.closedBall (0 : ℂ) 1, Circle))
    (hbase : ∀ c, F c (x c) = z)
    (hcell : ∀ c, (orientedWordLoop edge (cellWord c)).Homotopic
      ((β c).map (F c).continuous |>.cast (hbase c).symm (hbase c).symm))
    (hcancel : ∀ e, ∑ c, edgeMultiplicity (cellWord c) e =
      edgeMultiplicity outerWord e - ∑ k, edgeMultiplicity (innerWord k) e) :
    circleWinding (orientedWordLoop edge outerWord) =
      ∑ k, circleWinding (orientedWordLoop edge (innerWord k)) := by
  classical
  have hcellzero (c : C) : circleWinding (orientedWordLoop edge (cellWord c)) = 0 := by
    rw [circleWinding_homotopic (hcell c), circleWinding_cast]
    exact circleWinding_of_disk_extension (β c) (F c)
  have hzero : ∑ c, ∑ e, edgeMultiplicity (cellWord c) e * circleWinding (edge e) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    rw [← winding_orientedWordLoop]
    exact hcellzero c
  have hbalance : circleWinding (orientedWordLoop edge outerWord) -
      ∑ k, circleWinding (orientedWordLoop edge (innerWord k)) =
      ∑ e, (∑ c, edgeMultiplicity (cellWord c) e) * circleWinding (edge e) := by
    simp_rw [winding_orientedWordLoop]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [hcancel, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm] at hzero
  simp_rw [Finset.sum_mul] at hbalance
  rw [hzero] at hbalance
  exact sub_eq_zero.mp hbalance

#print axioms surfaceIndex_of_cell_cancellation
#print axioms winding_orientedWordLoop
#print axioms circleWinding_refl
#print axioms circleWinding_of_disk_extension
end PLaplaceGenus
