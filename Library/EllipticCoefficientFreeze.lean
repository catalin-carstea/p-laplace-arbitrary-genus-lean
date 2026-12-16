import DirichletEllipticPoissonHalfBallSchauder

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000

open Function Set Metric Matrix
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

/-- The planar principal part acting on a bilinear jet. -/
def contractEllipticJet (a : Matrix (Fin 2) (Fin 2) ℝ) (b : H) : ℝ :=
  ∑ i, ∑ j, a i j * b (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

private theorem ellipticJet_component_bound (b : H) (i j : Fin 2) :
    |b (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖b‖ := by
  let e (k : Fin 2) := EuclideanSpace.single k (1 : ℝ)
  have he (k : Fin 2) : ‖e k‖ = 1 := by simp [e, PiLp.norm_single]
  have h := (b (e i)).le_opNorm (e j)
  have hi := b.le_opNorm (e i)
  rw [he, mul_one] at h hi
  exact h.trans hi

private theorem ellipticJet_component_dist_le (a b : H) (i j : Fin 2) :
    dist (a (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (b (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ dist a b := by
  rw [Real.dist_eq, @dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup]
  exact ellipticJet_component_bound (a - b) i j

private theorem holderOnWith_mul_real_of_bounds {α Ka Kb Ma Mb : ℝ≥0}
    {a b : E → ℝ} {s : Set E} (ha : HolderOnWith Ka α a s) (hb : HolderOnWith Kb α b s)
    (hba : ∀ x ∈ s, |a x| ≤ Ma) (hbb : ∀ x ∈ s, |b x| ≤ Mb) :
    HolderOnWith (Ma * Kb + Ka * Mb) α (fun x => a x * b x) s := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have he : a x * b x - a y * b y = a x * (b x - b y) + (a x - a y) * b y := by ring
  have hA : |a x - a y| ≤ Ka * dist x y ^ (α : ℝ) := by
    simpa only [Real.dist_eq] using ha.dist_le hx hy
  have hB : |b x - b y| ≤ Kb * dist x y ^ (α : ℝ) := by
    simpa only [Real.dist_eq] using hb.dist_le hx hy
  rw [Real.dist_eq, he]
  calc
    _ ≤ |a x * (b x - b y)| + |(a x - a y) * b y| := abs_add_le _ _
    _ = |a x| * |b x - b y| + |a x - a y| * |b y| := by rw [abs_mul, abs_mul]
    _ ≤ Ma * (Kb * dist x y ^ (α : ℝ)) + (Ka * dist x y ^ (α : ℝ)) * Mb := by
      exact add_le_add (mul_le_mul (hba x hx) hB (abs_nonneg _) Ma.coe_nonneg)
        (mul_le_mul hA (hbb y hy) (abs_nonneg _) (by positivity))
    _ = ↑(Ma * Kb + Ka * Mb) * dist x y ^ (α : ℝ) := by push_cast; ring

private theorem abs_sum_sum_le_of_forall {f : Fin 2 → Fin 2 → ℝ} {M : ℝ}
    (hM : ∀ i j, |f i j| ≤ M) : |∑ i, ∑ j, f i j| ≤ 4 * M := by
  calc
    _ ≤ ∑ i, |∑ j, f i j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, M :=
      Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun j _ => hM i j)
    _ = _ := by simp; ring_nf

/-- Freezing a Hölder coefficient at a nearby point costs one small
multiple of the Hessian seminorm and one compact Hessian sup norm. -/
theorem ellipticJet_frozen_error_bounds {s : Set E} {x₀ : E} (hx₀ : x₀ ∈ s)
    {α Ka KH MH R : ℝ≥0}
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {h : E → H}
    (hR : ∀ x ∈ s, dist x x₀ ≤ R)
    (hA : ∀ i j, HolderOnWith Ka α (fun x => a x i j) s)
    (hH : HolderOnWith KH α h s) (hM : ∀ x ∈ s, ‖h x‖ ≤ MH) :
    let δ := Ka * R ^ (α : ℝ)
    let err x := contractEllipticJet (a x₀ - a x) (h x)
    (∀ x ∈ s, |err x| ≤ 4 * δ * MH) ∧
      HolderOnWith (4 * (δ * KH + Ka * MH)) α err s := by
  let δ := Ka * R ^ (α : ℝ)
  let c (i j : Fin 2) (x : E) := a x₀ i j - a x i j
  let b (i j : Fin 2) (x : E) := h x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hcb (i j : Fin 2) (x : E) (hx : x ∈ s) : |c i j x| ≤ δ := by
    have hs := (hA i j).dist_le hx₀ hx
    rw [Real.dist_eq, dist_comm x₀ x] at hs
    have ht : (dist x x₀) ^ (α : ℝ) ≤ (R : ℝ) ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (hR x hx) α.coe_nonneg
    refine hs.trans ?_
    dsimp only [δ]
    push_cast
    exact mul_le_mul_of_nonneg_left ht Ka.coe_nonneg
  have hbb (i j : Fin 2) (x : E) (hx : x ∈ s) : |b i j x| ≤ MH :=
    (ellipticJet_component_bound (h x) i j).trans (hM _ hx)
  refine ⟨?_, ?_⟩
  · intro x hx
    change |∑ i, ∑ j, c i j x * b i j x| ≤ _
    push_cast
    refine (abs_sum_sum_le_of_forall (M := (δ : ℝ) * MH) ?_).trans_eq ?_
    swap
    · dsimp only [δ]
      push_cast
      ring
    intro i j
    rw [abs_mul]
    exact mul_le_mul (hcb i j x hx) (hbb i j x hx) (abs_nonneg _) δ.coe_nonneg
  · have hc (i j : Fin 2) : HolderOnWith Ka α (c i j) s := by
      apply HolderOnWith.of_dist_le
      intro x hx y hy
      rw [Real.dist_eq, show c i j x - c i j y = a y i j - a x i j by unfold c; ring]
      exact (hA i j).dist_le hy hx |>.trans_eq (by rw [dist_comm x y])
    have hb (i j : Fin 2) : HolderOnWith KH α (b i j) s := by
      apply HolderOnWith.of_dist_le
      intro x hx y hy
      exact (ellipticJet_component_dist_le (h x) (h y) i j).trans (hH.dist_le hx hy)
    have hp (i j : Fin 2) := holderOnWith_mul_real_of_bounds (hc i j) (hb i j) (hcb i j) (hbb i j)
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [Real.dist_eq]
    change |(∑ i, ∑ j, c i j x * b i j x) - (∑ i, ∑ j, c i j y * b i j y)| ≤ _
    simp_rw [← Finset.sum_sub_distrib]
    refine (abs_sum_sum_le_of_forall (M := ↑(δ * KH + Ka * MH) * dist x y ^ (α : ℝ)) ?_).trans_eq
      (by dsimp only [δ]; push_cast; ring)
    intro i j
    exact (Real.dist_eq _ _ ▸ (hp i j).dist_le hx hy)

end PLaplaceGenus

#print axioms PLaplaceGenus.ellipticJet_frozen_error_bounds
