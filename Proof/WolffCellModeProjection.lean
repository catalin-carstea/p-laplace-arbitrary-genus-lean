import Proof.WolffCellUniqueness

open Function

namespace PLaplaceGenus.Wolff

/-- The span of the two periodic homogeneous solutions, in the fixed
phase coordinate. -/
def IsCellMode {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ s, u s = a * profile hp s + b * velocity hp s

theorem IsCellMode.zero {p : ℝ} (hp : 1 < p) : IsCellMode hp 0 :=
  ⟨0, 0, by simp⟩

theorem IsCellMode.add {p : ℝ} {hp : 1 < p} {u v : ℝ → ℝ}
    (hu : IsCellMode hp u) (hv : IsCellMode hp v) : IsCellMode hp (u + v) := by
  obtain ⟨a,b,he⟩ := hu
  obtain ⟨c,d,hf⟩ := hv
  refine ⟨a+c,b+d,fun s => ?_⟩
  rw [Pi.add_apply, he, hf]
  ring

theorem IsCellMode.const_mul {p : ℝ} {hp : 1 < p} {u : ℝ → ℝ}
    (hu : IsCellMode hp u) (c : ℝ) : IsCellMode hp (fun s => c * u s) := by
  obtain ⟨a,b,ha⟩ := hu
  refine ⟨c*a,c*b,fun s => ?_⟩
  change c * u s = _
  rw [ha]
  ring

theorem IsCellMode.continuous {p : ℝ} {hp : 1 < p} {u : ℝ → ℝ}
    (hu : IsCellMode hp u) : Continuous u := by
  obtain ⟨a,b,ha⟩ := hu
  rw [funext ha]
  exact (continuous_const.mul (profile_smooth hp).continuous).add
    (continuous_const.mul (velocity_smooth hp).continuous)

theorem IsCellMode.normalized_eq_zero {p : ℝ} {hp : 1 < p} {u : ℝ → ℝ}
    (hu : IsCellMode hp u) : normalized hp u = 0 := by
  obtain ⟨a,b,he⟩ := hu
  let w := profile hp
  let v := velocity hp
  have hpair (g : ℝ → ℝ) (hg : Continuous g) :
      cellPair hp u g = a * cellPair hp w g + b * cellPair hp v g := by
    let f₁ (s : ℝ) := a * w s
    let f₂ (s : ℝ) := b * v s
    rw [show u = f₁ + f₂ from funext he,
      cellPair_add_left hp (u := f₁) (v := f₂)
        (continuous_const.mul (profile_smooth hp).continuous)
        (continuous_const.mul (velocity_smooth hp).continuous) hg]
    change cellPair hp (fun s => a * w s) g + cellPair hp (fun s => b * v s) g = _
    rw [cellPair_const_mul_left, cellPair_const_mul_left]
  have h₀ := hpair w (profile_smooth hp).continuous
  have h₁ := hpair v (velocity_smooth hp).continuous
  rw [cellPair_symm hp v w] at h₀
  have hd : gramDet hp ≠ 0 := (gram_det_pos hp).ne'
  have hA : projectionA hp u = a := by
    unfold projectionA
    rw [h₀, h₁, div_eq_iff hd]
    unfold gramDet
    ring
  have hB : projectionB hp u = b := by
    unfold projectionB
    rw [h₀, h₁, div_eq_iff hd]
    unfold gramDet
    ring
  funext s
  simp only [normalized, Pi.sub_apply, Pi.zero_apply, hA, hB, he s]
  ring

/-- The Gram complement kills a leading two-mode polynomial and carries
an exact scalar remainder factor through the projection. -/
theorem normalized_add_mode_mul {p : ℝ} (hp : 1 < p) (u v : ℝ → ℝ) (c : ℝ)
    (hu : IsCellMode hp u) (hv : Continuous v) :
    normalized hp (fun s => u s + c * v s) = fun s => c * normalized hp v s := by
  let w (s : ℝ) := c * v s
  have hpair (g : ℝ → ℝ) (hg : Continuous g) :
      cellPair hp (u + w) g = cellPair hp u g + c * cellPair hp v g := by
    rw [cellPair_add_left hp (v := w) hu.continuous (continuous_const.mul hv) hg]
    change cellPair hp u g + cellPair hp (fun s => c * v s) g = _
    rw [cellPair_const_mul_left]
  have h₀ := hpair (profile hp) (profile_smooth hp).continuous
  have h₁ := hpair (velocity hp) (velocity_smooth hp).continuous
  have hA : projectionA hp (u+w) = projectionA hp u + c * projectionA hp v := by
    unfold projectionA
    rw [h₀,h₁]
    ring
  have hB : projectionB hp (u+w) = projectionB hp u + c * projectionB hp v := by
    unfold projectionB
    rw [h₀,h₁]
    ring
  have he (s : ℝ) : normalized hp (u+w) s = normalized hp u s + c * normalized hp v s := by
    simp only [normalized, hA,hB,Pi.sub_apply,Pi.add_apply,w]
    ring
  change normalized hp (u+w) = _
  exact funext fun s => by simpa only [hu.normalized_eq_zero, Pi.zero_apply, zero_add] using he s

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.IsCellMode.normalized_eq_zero
#print axioms PLaplaceGenus.Wolff.normalized_add_mode_mul
