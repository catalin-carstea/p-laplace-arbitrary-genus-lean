import Proof.WolffTransportJMatrix

open Real MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Pointwise differentiation of one slow-flux component, using only the
Euler and linearized-current identities for that component. -/
theorem first_source_component (p b t l : ℝ) (A D J w v : ℝ → ℝ) (s : ℝ)
    (hD : DifferentiableAt ℝ D s) (hw : HasDerivAt w (v s) s)
    (hv : DifferentiableAt ℝ v s)
    (hEuler : (p - 1) * J s = A s * w s + D s * v s)
    (hlinear : deriv J s = A s * v s + D s * deriv v s) :
    (p - 1) * A s * (b * w s + t * v s) +
      deriv (fun x => D x * (b * w x + t * v x)) s +
      (p - 1) * b * J s + t * deriv J s + l * J s =
      l * J s + b * (p * A s * w s + 2 * D s * deriv w s + deriv D s * w s) +
      t * (p * A s * v s + 2 * D s * deriv v s + deriv D s * v s) := by
  have hd := (hD.hasDerivAt.mul ((hw.const_mul b).add (hv.hasDerivAt.const_mul t))).deriv
  change deriv (fun x => D x * (b * w x + t * v x)) s = _ at hd
  rw [hd, hw.deriv]
  simp only [Pi.add_apply] 
  linear_combination b * hEuler + t * hlinear

/-- First-order forcing after collecting amplitude, phase, and log-weight terms. -/
noncomputable def firstSource {p : ℝ} (hp : 1 < p) (bx bY tx ty lx ly : ℝ) : ℝ → ℝ :=
  fun s => lx * profileCurrent1 hp s + ly * profileCurrent2 hp s +
    bx * transportC1 hp (profile hp) s + bY * transportC2 hp (profile hp) s +
    tx * transportC1 hp (velocity hp) s + ty * transportC2 hp (velocity hp) s

lemma cellPair_add_right {p : ℝ} (hp : 1 < p) {a u v : ℝ → ℝ}
    (ha : Continuous a) (hu : Continuous u) (hv : Continuous v) :
    cellPair hp a (u + v) = cellPair hp a u + cellPair hp a v := by
  rw [cellPair_symm, cellPair_add_left hp hu hv ha, cellPair_symm hp u a, cellPair_symm hp v a]

lemma cellPair_const_mul_right {p : ℝ} (hp : 1 < p) (a u : ℝ → ℝ) (c : ℝ) :
    cellPair hp a (fun s => c * u s) = c * cellPair hp a u := by
  rw [cellPair_symm, cellPair_const_mul_left, cellPair_symm hp u a]

/-- Euler and differentiated-current identities for the actual profile flux. -/
theorem profile_current_identities {p : ℝ} (hp : 1 < p) (s : ℝ) :
    (p - 1) * profileCurrent1 hp s = B11 hp s * profile hp s + B12 hp s * velocity hp s ∧
    (p - 1) * profileCurrent2 hp s = B12 hp s * profile hp s + B22 hp s * velocity hp s ∧
    deriv (profileCurrent1 hp) s = B11 hp s * velocity hp s + B12 hp s * acceleration hp s ∧
    deriv (profileCurrent2 hp) s = B12 hp s * velocity hp s + B22 hp s * acceleration hp s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := B_profile_value hp s
    dsimp [profileCurrent1]
    linarith
  · have h := B_profile_flux hp s
    dsimp [profileCurrent2, flux] at *
    linarith
  · have h := (firstFlux_hasDerivAt hp s).deriv
    have he : firstFlux hp = profileCurrent1 hp := by funext x; rfl
    rw [← he]
    exact h
  · have h := (flux_hasDerivAt hp s).deriv
    have hB := B_velocity_flux hp s
    change deriv (profileCurrent2 hp) s = _ at h
    dsimp [firstFlux, radial, profileCurrent1] at hB
    linarith

/-- The manuscript's collected first source for each of the two directions. -/
theorem first_source_profile_decomposition {p : ℝ} (hp : 1 < p) (b t l s : ℝ) :
    ((p - 1) * B11 hp s * (b * profile hp s + t * velocity hp s) +
      deriv (fun x => B12 hp x * (b * profile hp x + t * velocity hp x)) s +
      (p - 1) * b * profileCurrent1 hp s + t * deriv (profileCurrent1 hp) s + l * profileCurrent1 hp s =
      l * profileCurrent1 hp s + b * transportC1 hp (profile hp) s + t * transportC1 hp (velocity hp) s) ∧
    ((p - 1) * B12 hp s * (b * profile hp s + t * velocity hp s) +
      deriv (fun x => B22 hp x * (b * profile hp x + t * velocity hp x)) s +
      (p - 1) * b * profileCurrent2 hp s + t * deriv (profileCurrent2 hp) s + l * profileCurrent2 hp s =
      l * profileCurrent2 hp s + b * transportC2 hp (profile hp) s + t * transportC2 hp (velocity hp) s) := by
  obtain ⟨hE1, hE2, hL1, hL2⟩ := profile_current_identities hp s
  have hw := profile_hasDerivAt hp s
  have hv := ((velocity_smooth hp).differentiable (by simp)) s
  have h12 := ((B12_smooth hp).differentiable (by simp)) s
  have h22 := ((B22_smooth hp).differentiable (by simp)) s
  have hder : deriv (velocity hp) s = acceleration hp s := (velocity_hasDerivAt hp s).deriv
  constructor
  · have h := first_source_component p b t l (B11 hp) (B12 hp) (profileCurrent1 hp) (profile hp) (velocity hp) s h12 hw hv hE1 (by rw [hder]; exact hL1)
    exact h
  · have h := first_source_component p b t l (B12 hp) (B22 hp) (profileCurrent2 hp) (profile hp) (velocity hp) s h22 hw hv hE2 (by rw [hder]; exact hL2)
    exact h

lemma transportC1_continuous {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    Continuous (transportC1 hp v) := by
  change Continuous (fun s => p * B11 hp s * v s + 2 * B12 hp s * deriv v s + deriv (B12 hp) s * v s)
  exact (((continuous_const.mul (B11_smooth hp).continuous).mul hv.continuous).add
    ((continuous_const.mul (B12_smooth hp).continuous).mul (contDiff_infty_iff_deriv.mp hv).2.continuous)).add
    ((contDiff_infty_iff_deriv.mp ((B12_smooth hp).of_le le_top)).2.continuous.mul hv.continuous)

lemma transportC2_continuous {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    Continuous (transportC2 hp v) := by
  change Continuous (fun s => p * B12 hp s * v s + 2 * B22 hp s * deriv v s + deriv (B22 hp) s * v s)
  exact (((continuous_const.mul (B12_smooth hp).continuous).mul hv.continuous).add
    ((continuous_const.mul (B22_smooth hp).continuous).mul (contDiff_infty_iff_deriv.mp hv).2.continuous)).add
    ((contDiff_infty_iff_deriv.mp ((B22_smooth hp).of_le le_top)).2.continuous.mul hv.continuous)

lemma current1_continuous {p : ℝ} (hp : 1 < p) : Continuous (profileCurrent1 hp) := by
  change Continuous (fun s => amplitude hp s ^ (p - 2) * profile hp s)
  exact (((amplitude_smooth hp).rpow_const_of_ne (fun s => (amplitude_pos hp s).ne')).continuous.mul (profile_smooth hp).continuous)

lemma current2_continuous {p : ℝ} (hp : 1 < p) : Continuous (profileCurrent2 hp) := by
  change Continuous (fun s => amplitude hp s ^ (p - 2) * velocity hp s)
  exact (((amplitude_smooth hp).rpow_const_of_ne (fun s => (amplitude_pos hp s).ne')).continuous.mul (velocity_smooth hp).continuous)

/-- Linear expansion of the moments of the actual first-order source. -/
theorem firstSource_pairing_linear {p : ℝ} (hp : 1 < p) (a : ℝ → ℝ) (ha : Continuous a)
    (bx bY tx ty lx ly : ℝ) :
    cellPair hp a (firstSource hp bx bY tx ty lx ly) =
      lx * cellPair hp a (profileCurrent1 hp) + ly * cellPair hp a (profileCurrent2 hp) +
      bx * cellPair hp a (transportC1 hp (profile hp)) + bY * cellPair hp a (transportC2 hp (profile hp)) +
      tx * cellPair hp a (transportC1 hp (velocity hp)) + ty * cellPair hp a (transportC2 hp (velocity hp)) := by
  have hj₁ := current1_continuous hp
  have hj₂ := current2_continuous hp
  have hw : ContDiff ℝ (⊤ : ℕ∞) (profile hp) := (profile_smooth hp).of_le le_top
  have hv : ContDiff ℝ (⊤ : ℕ∞) (velocity hp) := (velocity_smooth hp).of_le le_top
  have hc₁ := transportC1_continuous hp (profile hp) hw
  have hc₂ := transportC2_continuous hp (profile hp) hw
  have hc₃ := transportC1_continuous hp (velocity hp) hv
  have hc₄ := transportC2_continuous hp (velocity hp) hv
  let f1 : ℝ → ℝ := fun s => lx * profileCurrent1 hp s
  let f2 : ℝ → ℝ := fun s => ly * profileCurrent2 hp s
  let f3 : ℝ → ℝ := fun s => bx * transportC1 hp (profile hp) s
  let f4 : ℝ → ℝ := fun s => bY * transportC2 hp (profile hp) s
  let f5 : ℝ → ℝ := fun s => tx * transportC1 hp (velocity hp) s
  let f6 : ℝ → ℝ := fun s => ty * transportC2 hp (velocity hp) s
  change cellPair hp a (f1 + f2 + f3 + f4 + f5 + f6) = _
  rw [cellPair_add_right hp ha (by fun_prop) (by fun_prop),
      cellPair_add_right hp ha (by fun_prop) (by fun_prop),
      cellPair_add_right hp ha (by fun_prop) (by fun_prop),
      cellPair_add_right hp ha (by fun_prop) (by fun_prop),
      cellPair_add_right hp ha (by fun_prop) (by fun_prop)]
  rw [cellPair_const_mul_right, cellPair_const_mul_right, cellPair_const_mul_right,
      cellPair_const_mul_right, cellPair_const_mul_right, cellPair_const_mul_right]

/-- The two first-source moments, evaluated with the exact transport and current matrices. -/
theorem firstSource_moments {p : ℝ} (hp : 1 < p) (bx bY tx ty lx ly : ℝ) :
    cellPair hp (profile hp) (firstSource hp bx bY tx ty lx ly) =
      Real.pi * p * (bx - ty) + (Real.pi * (p + 2) / (4 * (p - 1))) * lx ∧
    cellPair hp (velocity hp) (firstSource hp bx bY tx ty lx ly) =
      Real.pi * p * (bY + tx) + (Real.pi * (3 * p - 2) / (4 * (p - 1))) * ly := by
  obtain ⟨h11, h22, h12, h21⟩ := transportC1_fundamental_pair hp
  obtain ⟨k11, k22, k12, k21⟩ := transportC2_fundamental_pair hp
  obtain ⟨j11, j22, j12, j21⟩ := profileCurrent_fundamental_pair hp
  constructor
  · rw [firstSource_pairing_linear hp _ (profile_smooth hp).continuous, j11, j12, h11, k11, h12, k12]
    ring
  · rw [firstSource_pairing_linear hp _ (velocity_smooth hp).continuous, j21, j22, h21, k21, h22, k22]
    ring

noncomputable def modulationC (p : ℝ) : ℝ := (p + 2) / (4 * p * (p - 1))
noncomputable def modulationS (p : ℝ) : ℝ := (3 * p - 2) / (4 * p * (p - 1))

/-- Vanishing of the two actual moments is exactly the signed real modulation system. -/
theorem firstSource_compatible_iff {p : ℝ} (hp : 1 < p) (bx bY tx ty lx ly : ℝ) :
    (cellPair hp (profile hp) (firstSource hp bx bY tx ty lx ly) = 0 ∧
     cellPair hp (velocity hp) (firstSource hp bx bY tx ty lx ly) = 0) ↔
    (bx - ty = -modulationC p * lx ∧ bY + tx = -modulationS p * ly) := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hp1 : p - 1 ≠ 0 := by linarith
  have hK : Real.pi * p ≠ 0 := mul_ne_zero Real.pi_ne_zero hp0
  have hc : Real.pi * (p + 2) / (4 * (p - 1)) = Real.pi * p * modulationC p := by
    dsimp [modulationC]
    field_simp
  have hs : Real.pi * (3 * p - 2) / (4 * (p - 1)) = Real.pi * p * modulationS p := by
    dsimp [modulationS]
    field_simp
  obtain ⟨hm₁, hm₂⟩ := firstSource_moments hp bx bY tx ty lx ly
  rw [hm₁, hm₂, hc, hs]
  have he₁ : Real.pi * p * (bx - ty) + Real.pi * p * modulationC p * lx =
      (Real.pi * p) * (bx - ty + modulationC p * lx) := by ring
  have he₂ : Real.pi * p * (bY + tx) + Real.pi * p * modulationS p * ly =
      (Real.pi * p) * (bY + tx + modulationS p * ly) := by ring
  rw [he₁, he₂]
  simp only [mul_eq_zero, Real.pi_ne_zero, hp0, false_or]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma transportC1_smooth {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (transportC1 hp v) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun s => p * B11 hp s * v s + 2 * B12 hp s * deriv v s + deriv (B12 hp) s * v s)
  exact (((contDiff_const.mul ((B11_smooth hp).of_le le_top)).mul hv).add
    ((contDiff_const.mul ((B12_smooth hp).of_le le_top)).mul (contDiff_infty_iff_deriv.mp hv).2)).add
    ((contDiff_infty_iff_deriv.mp ((B12_smooth hp).of_le le_top)).2.mul hv)

lemma transportC2_smooth {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (transportC2 hp v) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun s => p * B12 hp s * v s + 2 * B22 hp s * deriv v s + deriv (B22 hp) s * v s)
  exact (((contDiff_const.mul ((B12_smooth hp).of_le le_top)).mul hv).add
    ((contDiff_const.mul ((B22_smooth hp).of_le le_top)).mul (contDiff_infty_iff_deriv.mp hv).2)).add
    ((contDiff_infty_iff_deriv.mp ((B22_smooth hp).of_le le_top)).2.mul hv)

lemma modulation_periodic_deriv {T : ℝ} {f : ℝ → ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro x
  rw [← deriv_comp_add_const f T x, hf.funext]

lemma transportC1_periodic {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (hv : Function.Periodic v (period p)) :
    Function.Periodic (transportC1 hp v) (period p) := by
  intro s
  simp only [transportC1, B11_periodic hp, B12_periodic hp, hv s, modulation_periodic_deriv hv s,
    modulation_periodic_deriv (B12_periodic hp) s]

lemma transportC2_periodic {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (hv : Function.Periodic v (period p)) :
    Function.Periodic (transportC2 hp v) (period p) := by
  intro s
  simp only [transportC2, B12_periodic hp, B22_periodic hp, hv s, modulation_periodic_deriv hv s,
    modulation_periodic_deriv (B22_periodic hp) s]

lemma firstSource_smooth {p : ℝ} (hp : 1 < p) (bx bY tx ty lx ly : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (firstSource hp bx bY tx ty lx ly) := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (profile hp) := (profile_smooth hp).of_le le_top
  have hv : ContDiff ℝ (⊤ : ℕ∞) (velocity hp) := (velocity_smooth hp).of_le le_top
  have hr : ContDiff ℝ (⊤ : ℕ∞) (fun s => amplitude hp s ^ (p - 2)) :=
    ((amplitude_smooth hp).rpow_const_of_ne (fun s => (amplitude_pos hp s).ne')).of_le le_top
  change ContDiff ℝ (⊤ : ℕ∞) (fun s => lx * profileCurrent1 hp s + ly * profileCurrent2 hp s +
    bx * transportC1 hp (profile hp) s + bY * transportC2 hp (profile hp) s +
    tx * transportC1 hp (velocity hp) s + ty * transportC2 hp (velocity hp) s)
  exact (((((contDiff_const.mul (hr.mul hw)).add (contDiff_const.mul (hr.mul hv))).add
    (contDiff_const.mul (transportC1_smooth hp _ hw))).add (contDiff_const.mul (transportC2_smooth hp _ hw))).add
    (contDiff_const.mul (transportC1_smooth hp _ hv))).add (contDiff_const.mul (transportC2_smooth hp _ hv))

lemma firstSource_periodic {p : ℝ} (hp : 1 < p) (bx bY tx ty lx ly : ℝ) :
    Function.Periodic (firstSource hp bx bY tx ty lx ly) (period p) := by
  intro s
  simp only [firstSource, profileCurrent1, profileCurrent2, amplitude_periodic hp,
    profile_periodic hp, velocity_periodic hp,
    transportC1_periodic hp _ (profile_periodic hp) s, transportC1_periodic hp _ (velocity_periodic hp) s,
    transportC2_periodic hp _ (profile_periodic hp) s, transportC2_periodic hp _ (velocity_periodic hp) s]

/-- Any local modulation data satisfying the real system produces a uniquely
normalized periodic first cell corrector, with no global inverse postulated here. -/
theorem first_cell_corrector {p : ℝ} (hp : 1 < p) (bx bY tx ty lx ly : ℝ)
    (h₁ : bx - ty = -modulationC p * lx) (h₂ : bY + tx = -modulationS p * ly) :
    ∃! R : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) R ∧ Function.Periodic R (period p) ∧
      (∀ s, cellOperator hp R s = -firstSource hp bx bY tx ty lx ly s) ∧
      cellPair hp R (profile hp) = 0 ∧ cellPair hp R (velocity hp) = 0 := by
  let F : ℝ → ℝ := fun s => -firstSource hp bx bY tx ty lx ly s
  have hs := firstSource_smooth hp bx bY tx ty lx ly
  have hpF : Function.Periodic F (period p) := by
    intro s
    dsimp [F]
    rw [firstSource_periodic hp bx bY tx ty lx ly s]
  have ⟨hm₁, hm₂⟩ := (firstSource_compatible_iff hp bx bY tx ty lx ly).2 ⟨h₁, h₂⟩
  have ho₁ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F s = 0 := by
    have he : (fun s => cellWeight hp s * profile hp s * F s) =
        fun s => -(cellWeight hp s * (firstSource hp bx bY tx ty lx ly) s * profile hp s) := by funext s; dsimp [F]; ring
    rw [he, intervalIntegral.integral_neg]
    change -cellPair hp (firstSource hp bx bY tx ty lx ly) (profile hp) = 0
    rw [cellPair_symm, hm₁, neg_zero]
  have ho₂ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F s = 0 := by
    have he : (fun s => cellWeight hp s * velocity hp s * F s) =
        fun s => -(cellWeight hp s * (firstSource hp bx bY tx ty lx ly) s * velocity hp s) := by funext s; dsimp [F]; ring
    rw [he, intervalIntegral.integral_neg]
    change -cellPair hp (firstSource hp bx bY tx ty lx ly) (velocity hp) = 0
    rw [cellPair_symm, hm₂, neg_zero]
  exact existsUnique_normalized_periodic_cell_solution hp F hs.neg hpF ho₁ ho₂

/-- Simultaneously translating the periodic weight and both factors leaves the moment unchanged. -/
theorem cellPair_shift_invariant {p : ℝ} (hp : 1 < p) (a u : ℝ → ℝ) (θ : ℝ)
    (ha : Function.Periodic a (period p)) (hu : Function.Periodic u (period p)) :
    (∫ s in (0 : ℝ)..period p, cellWeight hp (s + θ) * a (s + θ) * u (s + θ)) = cellPair hp a u := by
  let f : ℝ → ℝ := fun s => cellWeight hp s * a s * u s
  have hf : Function.Periodic f (period p) := by
    intro s
    simp [f, cellWeight_periodic hp, ha s, hu s]
  change (∫ s in (0 : ℝ)..period p, f (s + θ)) = _
  rw [intervalIntegral.integral_comp_add_right]
  have he := hf.intervalIntegral_add_eq θ 0
  simp only [zero_add] at he
  simpa only [zero_add, add_zero, add_comm, f, cellPair] using he

/-- The same signed modulation system cancels both moments at any phase shift. -/
theorem shifted_firstSource_compatible {p : ℝ} (hp : 1 < p) (θ bx bY tx ty lx ly : ℝ)
    (h₁ : bx - ty = -modulationC p * lx) (h₂ : bY + tx = -modulationS p * ly) :
    (∫ s in (0 : ℝ)..period p, cellWeight hp (s + θ) * profile hp (s + θ) * firstSource hp bx bY tx ty lx ly (s + θ)) = 0 ∧
    (∫ s in (0 : ℝ)..period p, cellWeight hp (s + θ) * velocity hp (s + θ) * firstSource hp bx bY tx ty lx ly (s + θ)) = 0 := by
  rw [cellPair_shift_invariant hp _ _ θ (profile_periodic hp) (firstSource_periodic hp bx bY tx ty lx ly),
      cellPair_shift_invariant hp _ _ θ (velocity_periodic hp) (firstSource_periodic hp bx bY tx ty lx ly)]
  exact (firstSource_compatible_iff hp bx bY tx ty lx ly).2 ⟨h₁, h₂⟩

#print axioms shifted_firstSource_compatible
#print axioms cellPair_shift_invariant
#print axioms first_cell_corrector
#print axioms firstSource_smooth
#print axioms firstSource_periodic
#print axioms firstSource_moments
#print axioms firstSource_compatible_iff
#print axioms firstSource_pairing_linear
#print axioms profile_current_identities
#print axioms first_source_profile_decomposition
#print axioms first_source_component
#print axioms cellPair_add_right
end PLaplaceGenus.Wolff
