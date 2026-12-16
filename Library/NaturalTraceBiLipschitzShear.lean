import BoundaryNaturalTraceGraphParameter

open scoped NNReal

noncomputable section

namespace PLaplaceGenus

/-- The target shear that makes the tangent component of the natural trace zero. -/
def naturalTraceShear {s : ℝ} (hs : 0 ≤ s) (b : ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun z := (z.1, z.2 - naturalTraceGraph hs b z.1)
  invFun z := (z.1, z.2 + naturalTraceGraph hs b z.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)

theorem lipschitz_naturalTraceShear {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    LipschitzWith ⟨1 + s / 2, by positivity⟩ (naturalTraceShear hs b) ∧
    LipschitzWith ⟨1 + s / 2, by positivity⟩ (naturalTraceShear hs b).symm := by
  let C : ℝ := s / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht (x y : ℝ × ℝ) : |naturalTraceGraph hs b x.1 - naturalTraceGraph hs b y.1| ≤
      C * max |x.1 - y.1| |x.2 - y.2| := by
    have h : |naturalTraceGraph hs b x.1 - naturalTraceGraph hs b y.1| ≤ C * |x.1 - y.1| := by
      have h' := (lipschitz_naturalTraceGraph hs b).dist_le_mul x.1 y.1
      change dist (naturalTraceGraph hs b x.1) (naturalTraceGraph hs b y.1) ≤ C * dist x.1 y.1 at h'
      simpa only [Real.dist_eq] using h' 
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hC)
  have hS (sgn : ℝ) (hsgn : |sgn| = 1) :
      LipschitzWith ⟨1 + s / 2, by positivity⟩ (fun z : ℝ × ℝ =>
        (z.1, z.2 + sgn * naturalTraceGraph hs b z.1)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Prod.dist_eq, Real.dist_eq]
    change max |x.1 - y.1|
      |x.2 + sgn * naturalTraceGraph hs b x.1 - (y.2 + sgn * naturalTraceGraph hs b y.1)| ≤
      (1 + C) * max |x.1 - y.1| |x.2 - y.2|
    apply max_le
    · have hnon : 0 ≤ max |x.1 - y.1| |x.2 - y.2| :=
        (abs_nonneg (x.1 - y.1)).trans (le_max_left _ _)
      have hP := mul_le_mul_of_nonneg_right (show 1 ≤ 1 + C by linarith) hnon
      rw [one_mul] at hP
      exact (le_max_left _ _).trans hP
    · rw [show x.2 + sgn * naturalTraceGraph hs b x.1 -
          (y.2 + sgn * naturalTraceGraph hs b y.1) =
        (x.2 - y.2) + sgn * (naturalTraceGraph hs b x.1 - naturalTraceGraph hs b y.1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, hsgn, one_mul, add_mul, one_mul]
      exact add_le_add (le_max_right _ _) (ht x y)
  have hf : (naturalTraceShear hs b : (ℝ × ℝ) → (ℝ × ℝ)) =
      fun z => (z.1, z.2 + -1 * naturalTraceGraph hs b z.1) := by
    funext z
    change (z.1, z.2 - naturalTraceGraph hs b z.1) =
      (z.1, z.2 + -1 * naturalTraceGraph hs b z.1)
    rw [neg_one_mul, sub_eq_add_neg]
  have hi : ((naturalTraceShear hs b).symm : (ℝ × ℝ) → (ℝ × ℝ)) =
      fun z => (z.1, z.2 + 1 * naturalTraceGraph hs b z.1) := by
    funext z
    change (z.1, z.2 + naturalTraceGraph hs b z.1) =
      (z.1, z.2 + 1 * naturalTraceGraph hs b z.1)
    rw [one_mul]
  rw [hf, hi]
  exact ⟨hS (-1) (by norm_num), hS 1 (by norm_num)⟩

theorem naturalTraceShear_snd_eq_zero_of_inverse_snd {s : ℝ} (hs : 0 ≤ s)
    (N : WithLp 2 (ℝ × ℝ)) {b : ℝ}
    (h : (radialGradientPower ((s + 1)⁻¹ - 1) N).snd = b) :
    (naturalTraceShear hs b (N.fst, N.snd)).2 = 0 := by
  change N.snd - naturalTraceGraph hs b N.fst = 0
  rw [naturalTraceGraph_eq_snd_of_inverse_snd hs N h, sub_self]

end PLaplaceGenus

#print axioms PLaplaceGenus.lipschitz_naturalTraceShear
#print axioms PLaplaceGenus.naturalTraceShear_snd_eq_zero_of_inverse_snd
