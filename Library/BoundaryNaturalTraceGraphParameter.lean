import BoundaryNaturalTraceGraph

open Function

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)

private theorem radial_pair_read (s a b : ℝ) :
    let v : F := WithLp.toLp 2 (a, b)
    (radialGradientPower s v).fst = naturalTraceNormal s b a ∧
    (radialGradientPower s v).snd = naturalTraceTangent s b a := by
  intro v
  have hv : ‖v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a‖ ^ 2 + ‖b‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]
  have hs : ‖v‖ ^ s = (a ^ 2 + b ^ 2) ^ (s / 2) := by
    rw [← hv, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  constructor
  · change ‖v‖ ^ s * a = _
    rw [hs, naturalTraceNormal, mul_comm]
  · change ‖v‖ ^ s * b = _
    rw [hs, naturalTraceTangent, mul_comm]

private theorem radial_pair_norm_le (a b : ℝ) : ‖(WithLp.toLp 2 (a, b) : F)‖ ≤ |a| + |b| := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ _
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]

/-- The graph changes locally Lipschitzly with the prescribed ordinary
tangential component. The weight in this comparison comes from the same
radial differential bound as the interior equation. -/
theorem naturalTraceGraph_parameter_bound {s : ℝ} (hs : 0 ≤ s) (b c a : ℝ) :
    |naturalTraceGraph hs b (naturalTraceNormal s c a) -
      naturalTraceGraph hs c (naturalTraceNormal s c a)| ≤
      (1 + s / 2) * ((1 + s) * (2 * |a| + |b| + |c|) ^ s * |b - c|) := by
  let x : F := WithLp.toLp 2 (a, c)
  let y : F := WithLp.toLp 2 (a, b)
  let d := radialGradientPower s y - radialGradientPower s x
  let z := naturalTraceNormal s c a
  let z' := naturalTraceNormal s b a
  let T := (1 + s) * (2 * |a| + |b| + |c|) ^ s * |b - c|
  have hxy : ‖y - x‖ = |b - c| := by
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖a - a‖ ^ 2 + ‖b - c‖ ^ 2 = _
    simp [Real.norm_eq_abs]
  have hnorm : ‖x‖ + ‖y‖ ≤ 2 * |a| + |b| + |c| := by
    linarith [radial_pair_norm_le a c, radial_pair_norm_le a b]
  have hd : ‖d‖ ≤ T := by
    calc
      _ ≤ (1 + s) * (‖x‖ + ‖y‖) ^ s * ‖y - x‖ := norm_radialGradientPower_sub_le hs x y
      _ ≤ _ := by
        rw [hxy]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hnorm hs) (by positivity)) (abs_nonneg _)
  have hf : |z' - z| ≤ ‖d‖ := by
    have hn := (radial_pair_read s a b).1
    have hm := (radial_pair_read s a c).1
    change (radialGradientPower s y).fst = z' at hn
    change (radialGradientPower s x).fst = z at hm
    rw [← hn, ← hm]
    exact WithLp.norm_fst_le (p := 2) (α := ℝ) (β := ℝ) d
  have hg : |naturalTraceTangent s b a - naturalTraceTangent s c a| ≤ ‖d‖ := by
    have hn := (radial_pair_read s a b).2
    have hm := (radial_pair_read s a c).2
    change (radialGradientPower s y).snd = _ at hn
    change (radialGradientPower s x).snd = _ at hm
    rw [← hn, ← hm]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := ℝ) d
  have hLip : |naturalTraceGraph hs b z - naturalTraceGraph hs b z'| ≤ (s / 2) * |z - z'| := by
    have h := (lipschitz_naturalTraceGraph hs b).dist_le_mul z z'
    change dist (naturalTraceGraph hs b z) (naturalTraceGraph hs b z') ≤ (s / 2) * dist z z' at h
    simpa only [Real.dist_eq] using h
  change |naturalTraceGraph hs b z - naturalTraceGraph hs c z| ≤ (1 + s / 2) * T
  calc
    _ ≤ |naturalTraceGraph hs b z - naturalTraceGraph hs b z'| +
        |naturalTraceGraph hs b z' - naturalTraceGraph hs c z| := abs_sub_le _ _ _
    _ ≤ (s / 2) * T + T := by
      apply add_le_add
      · refine hLip.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [abs_sub_comm]
        exact hf.trans hd
      · dsimp only [z, z']
        rw [naturalTraceGraph_read, naturalTraceGraph_read]
        exact hg.trans hd
    _ = _ := by ring

/-- For a bounded interval of prescribed trace slopes the parameter derivative
grows with sublinear natural power of the normal coordinate. -/
theorem naturalTraceGraph_parameter_bound_on {s : ℝ} (hs : 0 ≤ s) {B b c : ℝ}
    (hb : |b| ≤ B) (hc : |c| ≤ B) (z : ℝ) :
    |naturalTraceGraph hs b z - naturalTraceGraph hs c z| ≤
      (1 + s / 2) * ((1 + s) * (2 * |z| ^ (1 / (s + 1)) + 2 * B) ^ s * |b - c|) := by
  obtain ⟨a, ha⟩ := naturalTraceNormal_surjective hs c z
  have ha₁ : |a| ^ (s + 1) ≤ |z| := by
    rcases eq_or_ne a 0 with rfl | ha₀
    · simp [Real.zero_rpow (by linarith : s + 1 ≠ 0)]
    have haPos : 0 < |a| := abs_pos.mpr ha₀
    calc
      _ = |a| * (a ^ 2) ^ (s / 2) := by
        rw [← sq_abs a, ← Real.rpow_natCast, ← Real.rpow_mul haPos.le, Real.rpow_add haPos,
          Real.rpow_one]
        change |a| ^ s * |a| = |a| * |a| ^ ((2 : ℝ) * (s / 2))
        rw [show (2 : ℝ) * (s / 2) = s by ring, mul_comm]
      _ ≤ |a| * (a ^ 2 + c ^ 2) ^ (s / 2) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) (by positivity))
        (abs_nonneg _)
      _ = _ := by rw [← ha, naturalTraceNormal, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have hs₁ : 0 < s + 1 := by linarith
  have ha₂ : |a| ≤ |z| ^ (1 / (s + 1)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) ha₁
      (show 0 ≤ 1 / (s + 1) by positivity)
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hs₁.ne', Real.rpow_one] at h
    exact h
  have h := naturalTraceGraph_parameter_bound hs b c a
  rw [ha] at h
  have hsize : 2 * |a| + |b| + |c| ≤ 2 * |z| ^ (1 / (s + 1)) + 2 * B := by
    linarith only [ha₂, hb, hc]
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize hs) (by positivity))
      (abs_nonneg _)) (by positivity))

/-- The shear removes the prescribed tangential component of an actual
natural gradient value whose radial inverse has ordinary tangent component b. -/
theorem naturalTraceGraph_eq_snd_of_inverse_snd {s : ℝ} (hs : 0 ≤ s)
    (N : F) {b : ℝ} (h : (radialGradientPower ((s + 1)⁻¹ - 1) N).snd = b) :
    naturalTraceGraph hs b N.fst = N.snd := by
  let Z := radialGradientPower ((s + 1)⁻¹ - 1) N
  let a := Z.fst
  have hz : WithLp.toLp 2 (a, b) = Z := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl h.symm
  have hb : -1 < (s + 1)⁻¹ - 1 := by
    linarith [inv_pos.mpr (show 0 < s + 1 by linarith)]
  have hInv := radialGradientPower_inverse hb N
  have he : (((s + 1)⁻¹ - 1 + 1)⁻¹ - 1) = s := by simp
  rw [he] at hInv
  change radialGradientPower s Z = N at hInv
  have hh := radial_pair_read s a b
  dsimp only at hh
  rw [hz, hInv] at hh
  rw [hh.1, naturalTraceGraph_read, hh.2]

end PLaplaceGenus

#print axioms PLaplaceGenus.naturalTraceGraph_parameter_bound

#print axioms PLaplaceGenus.naturalTraceGraph_eq_snd_of_inverse_snd

#print axioms PLaplaceGenus.naturalTraceGraph_parameter_bound_on
