import BoundaryShearDistortion
import NaturalTraceGraphDerivativeBound

open Function

noncomputable section

namespace PLaplaceGenus

private theorem naturalTraceGraph_zero_parameter {s : ℝ} (hs : 0 ≤ s) (n : ℝ) :
    naturalTraceGraph hs 0 n = 0 := by
  obtain ⟨a, ha⟩ := naturalTraceNormal_surjective hs 0 n
  rw [← ha, naturalTraceGraph_read]
  simp [naturalTraceTangent]

set_option maxHeartbeats 1500000 in
/-- The pointwise signed-distortion bound after subtracting the actual
shear graph. The parameter is tangential, and its derivative need only
be bounded. Both additive errors have linear growth in the sheared value. -/
theorem exists_naturalTraceGraph_shear_distortion {s M L K C : ℝ}
    (hs : 0 ≤ s) (hM : 0 < M) (hL : 0 ≤ L) (hK : 0 < K) (hC : 0 ≤ C) :
    ∃ K' C' : ℝ, 0 < K' ∧ 0 ≤ C' ∧
      ∀ (z n t a b c d hₙ hₜ l : ℝ),
        |z| < M →
        |hₙ| ≤ s / 2 →
        |hₜ| ≤ ((1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s) * (1 + |n|) →
        |l| ≤ L →
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ K * (a * d - b * c) + C * (1 + |n| + |t|) ^ 2 →
        let c' := c + hₙ * a
        let d' := d + hₙ * b + hₜ * l
        a ^ 2 + b ^ 2 + c' ^ 2 + d' ^ 2 ≤ K' * (a * d' - b * c') +
          C' * (1 + |n| + |t - naturalTraceGraph hs z n|) ^ 2 := by
  let g := (1 + s / 2) * (1 + s) * (2 + 2 * M) ^ s
  have hg : 0 ≤ g := by dsimp [g]; positivity
  obtain ⟨K', C₀, C₁, hK', hC₀, hC₁, hstep⟩ :=
    exists_distortion_constants_after_boundary_shear hK hC (show 0 ≤ s / 2 by positivity)
  refine ⟨K', C₀ * (1 + g * M) ^ 2 + C₁ * (g * L) ^ 2, hK', by positivity, ?_⟩
  intro z n t a b c d hₙ hₜ l hz hn ht hl hI c' d'
  let X := 1 + |n| + |t - naturalTraceGraph hs z n|
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hGraph := naturalTraceGraph_parameter_linear_growth hs hM.le hz.le
    (show |(0 : ℝ)| ≤ M by simpa only [abs_zero] using hM.le) n
  rw [naturalTraceGraph_zero_parameter hs, sub_zero, sub_zero] at hGraph
  have hNg : 1 + |n| ≤ X := le_add_of_nonneg_right (abs_nonneg _)
  have hGraph' : |naturalTraceGraph hs z n| ≤ (g * M) * X := by
    calc
      _ ≤ g * (1 + |n|) * |z| := hGraph
      _ ≤ g * X * M := by gcongr
      _ = _ := by ring
  have hR : 1 + |n| + |t| ≤ (1 + g * M) * X := by
    have hh := abs_sub_le t (naturalTraceGraph hs z n) 0
    rw [sub_zero, sub_zero] at hh
    dsimp only [X] at *
    nlinarith only [hGraph', hh]
  have hDel : |hₜ * l| ≤ (g * L) * X := by
    rw [abs_mul]
    calc
      _ ≤ (g * (1 + |n|)) * L :=
        mul_le_mul ht hl (abs_nonneg _) (mul_nonneg hg (by positivity))
      _ ≤ (g * X) * L := by gcongr
      _ = _ := by ring
  have hh : |(-hₙ : ℝ)| ≤ s / 2 := by simpa only [abs_neg] using hn
  have hDist := hstep a b c d (-hₙ) (hₜ * l) (1 + |n| + |t|) hh hI
  dsimp only at hDist
  rw [show c - -hₙ * a = c' by dsimp [c']; ring,
    show d - -hₙ * b + hₜ * l = d' by dsimp [d']; ring] at hDist
  have hR₂ : (1 + |n| + |t|) ^ 2 ≤ ((1 + g * M) * X) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hR
  have hDel₂ : (hₜ * l) ^ 2 ≤ ((g * L) * X) ^ 2 := by
    rw [← sq_abs (hₜ * l)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hDel
  have hR₃ := mul_le_mul_of_nonneg_left hR₂ hC₀
  have hDel₃ := mul_le_mul_of_nonneg_left hDel₂ hC₁
  change _ ≤ _ + _ * X ^ 2
  nlinarith only [hDist, hR₃, hDel₃]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_naturalTraceGraph_shear_distortion
