import Proof.WolffDivergence

open Filter Set
open scoped Topology
namespace PLaplaceGenus.Wolff

noncomputable def B11 {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  amplitude hp s ^ (p - 2) * (1 + (p - 2) * Real.cos (phase hp s) ^ 2)
noncomputable def B12 {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  amplitude hp s ^ (p - 2) * ((p - 2) * Real.cos (phase hp s) * Real.sin (phase hp s))
noncomputable def B22 {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  amplitude hp s ^ (p - 2) * denom p (phase hp s)
noncomputable def cellWeight {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ := amplitude hp s ^ (-p)

lemma B22_pos {p : ℝ} (hp : 1 < p) (s : ℝ) : 0 < B22 hp s :=
  mul_pos (Real.rpow_pos_of_pos (amplitude_pos hp s) _) (denom_pos hp _)
lemma cellWeight_pos {p : ℝ} (hp : 1 < p) (s : ℝ) : 0 < cellWeight hp s :=
  Real.rpow_pos_of_pos (amplitude_pos hp s) _

lemma B11_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) : B11 hp (s + period p) = B11 hp s := by
  simp [B11, amplitude_periodic hp, phase_periodic hp, Real.cos_sub_two_pi]
lemma B12_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) : B12 hp (s + period p) = B12 hp s := by
  simp [B12, amplitude_periodic hp, phase_periodic hp, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
lemma B22_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) : B22 hp (s + period p) = B22 hp s := by
  simp [B22, denom, amplitude_periodic hp, phase_periodic hp, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
lemma cellWeight_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) : cellWeight hp (s + period p) = cellWeight hp s := by
  simp [cellWeight, amplitude_periodic hp]

lemma Bdet {p : ℝ} (hp : 1 < p) (s : ℝ) :
    B11 hp s * B22 hp s - B12 hp s ^ 2 = (p - 1) * amplitude hp s ^ (2 * p - 4) := by
  have ht := Real.sin_sq_add_cos_sq (phase hp s)
  have hr : amplitude hp s ^ (2 * p - 4) = (amplitude hp s ^ (p - 2)) ^ 2 := by
    rw [← Real.rpow_natCast (amplitude hp s ^ (p - 2)) 2, ← Real.rpow_mul (amplitude_pos hp s).le]
    congr 1
    ring
  rw [hr]
  dsimp [B11, B12, B22, denom]
  linear_combination ((p - 2) * Real.cos (phase hp s) ^ 2 + (p - 1)) * (amplitude hp s ^ (p - 2)) ^ 2 * ht

lemma B22_wronskian {p : ℝ} (hp : 1 < p) (s : ℝ) :
    B22 hp s * (profile hp s * acceleration hp s - velocity hp s ^ 2) =
      -(p - 1) * amplitude hp s ^ p := by
  rw [profile_wronskian]
  have hd : denom p (phase hp s) ≠ 0 := (denom_pos hp _).ne'
  have hpow : amplitude hp s ^ (p - 2) * amplitude hp s ^ 2 = amplitude hp s ^ p := by
    rw [← Real.rpow_natCast (amplitude hp s) 2, ← Real.rpow_add (amplitude_pos hp s)]
    congr 1
    ring
  dsimp [B22]
  rw [← hpow]
  field_simp

/-- The integrating factor identity `m' B22 = p m B12`. -/
lemma cellWeight_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (cellWeight hp) (p * (B12 hp s / B22 hp s) * cellWeight hp s) s := by
  let ρ := amplitude hp s
  let φ := phase hp s
  let d := denom p φ
  have hρ : 0 < ρ := amplitude_pos hp s
  have hd : d ≠ 0 := (denom_pos hp φ).ne'
  have hR : ρ ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  have hpow : ρ ^ (-p - 1) * ρ = ρ ^ (-p) := by
    calc
      _ = ρ ^ (-p - 1) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ρ ^ ((-p - 1) + 1) := (Real.rpow_add hρ _ _).symm
      _ = _ := by congr 1; ring
  have hr := (amplitude_hasDerivAt hp s).rpow_const (p := -p) (Or.inl hρ.ne')
  change HasDerivAt (cellWeight hp)
    (-(p - 2) * Real.cos φ * Real.sin φ * ρ / d * (-p) * ρ ^ (-p - 1)) s at hr
  have he : -(p - 2) * Real.cos φ * Real.sin φ * ρ / d * (-p) * ρ ^ (-p - 1) =
      p * (B12 hp s / B22 hp s) * cellWeight hp s := by
    change -(p - 2) * Real.cos φ * Real.sin φ * ρ / d * (-p) * ρ ^ (-p - 1) =
      p * ((ρ ^ (p - 2) * ((p - 2) * Real.cos φ * Real.sin φ)) / (ρ ^ (p - 2) * d)) * ρ ^ (-p)
    calc
      _ = p * ((p - 2) * Real.cos φ * Real.sin φ) / d * (ρ ^ (-p - 1) * ρ) := by ring
      _ = p * ((p - 2) * Real.cos φ * Real.sin φ) / d * ρ ^ (-p) := by rw [hpow]
      _ = _ := by field_simp
  rw [he] at hr
  exact hr

lemma cellWeight_derivative_balance {p : ℝ} (hp : 1 < p) (s : ℝ) :
    deriv (cellWeight hp) s * B22 hp s = p * cellWeight hp s * B12 hp s := by
  rw [(cellWeight_hasDerivAt hp s).deriv]
  have hb : B22 hp s ≠ 0 := (B22_pos hp s).ne'
  field_simp

lemma B11_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (B11 hp) := by
  have hr : ContDiff ℝ ⊤ (fun s => amplitude hp s ^ (p - 2)) :=
    (amplitude_smooth hp).rpow_const_of_ne (fun s => (amplitude_pos hp s).ne')
  have hc := Real.contDiff_cos.comp (phase_smooth hp)
  exact hr.mul (contDiff_const.add (contDiff_const.mul (hc.pow 2)))
lemma B12_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (B12 hp) := by
  have hr : ContDiff ℝ ⊤ (fun s => amplitude hp s ^ (p - 2)) :=
    (amplitude_smooth hp).rpow_const_of_ne (fun s => (amplitude_pos hp s).ne')
  have hc := Real.contDiff_cos.comp (phase_smooth hp)
  have hs := Real.contDiff_sin.comp (phase_smooth hp)
  exact hr.mul ((contDiff_const.mul hc).mul hs)
lemma B22_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (B22 hp) := by
  have hr : ContDiff ℝ ⊤ (fun s => amplitude hp s ^ (p - 2)) :=
    (amplitude_smooth hp).rpow_const_of_ne (fun s => (amplitude_pos hp s).ne')
  have hc := Real.contDiff_cos.comp (phase_smooth hp)
  have hs := Real.contDiff_sin.comp (phase_smooth hp)
  exact hr.mul ((hc.pow 2).add (contDiff_const.mul (hs.pow 2)))
lemma cellWeight_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (cellWeight hp) :=
  (amplitude_smooth hp).rpow_const_of_ne (fun s => (amplitude_pos hp s).ne')

/-- The operator in the manuscript, with B21=B12. -/
noncomputable def cellOperator {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  (p - 1) * (B11 hp s * v s + B12 hp s * deriv v s) +
    deriv (fun t => B12 hp t * v t + B22 hp t * deriv v t) s

/-- Pointwise divergence form underlying weighted self-adjointness. -/
theorem cellOperator_weighted_divergence {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (s : ℝ)
    (hv : DifferentiableAt ℝ v s) (hv' : DifferentiableAt ℝ (deriv v) s) :
    cellWeight hp s * cellOperator hp v s =
      deriv (fun t => cellWeight hp t * B22 hp t * deriv v t) s +
      cellWeight hp s * ((p - 1) * B11 hp s + deriv (B12 hp) s) * v s := by
  have hm := (cellWeight_smooth hp).differentiable (by simp) s
  have h12 := (B12_smooth hp).differentiable (by simp) s
  have h22 := (B22_smooth hp).differentiable (by simp) s
  have hprod := hm.mul h22
  have hbalance := cellWeight_derivative_balance hp s
  change cellWeight hp s * ((p - 1) * (B11 hp s * v s + B12 hp s * deriv v s) +
    deriv ((B12 hp * v) + (B22 hp * deriv v)) s) =
    deriv ((cellWeight hp * B22 hp) * deriv v) s +
      cellWeight hp s * ((p - 1) * B11 hp s + deriv (B12 hp) s) * v s
  rw [deriv_add (h12.mul hv) (h22.mul hv'), deriv_mul h12 hv, deriv_mul h22 hv',
    deriv_mul hprod hv', deriv_mul hm h22]
  simp only [Pi.mul_apply]
  rw [hbalance]
  ring

#print axioms cellOperator_weighted_divergence
#print axioms cellWeight_hasDerivAt
#print axioms cellWeight_derivative_balance
#print axioms Bdet
#print axioms B22_wronskian
end PLaplaceGenus.Wolff
