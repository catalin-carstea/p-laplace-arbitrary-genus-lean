import Proof.WolffCellCoefficients

open Filter Set
open scoped Topology
namespace PLaplaceGenus.Wolff

lemma B_profile_value {p : ℝ} (hp : 1 < p) (s : ℝ) :
    B11 hp s * profile hp s + B12 hp s * velocity hp s =
      (p - 1) * amplitude hp s ^ (p - 2) * profile hp s := by
  have ht := Real.sin_sq_add_cos_sq (phase hp s)
  dsimp [B11, B12, profile, velocity]
  linear_combination (p - 2) * amplitude hp s ^ (p - 2) * amplitude hp s * Real.cos (phase hp s) * ht

lemma B_profile_flux {p : ℝ} (hp : 1 < p) (s : ℝ) :
    B12 hp s * profile hp s + B22 hp s * velocity hp s = (p - 1) * flux hp s := by
  have ht := Real.sin_sq_add_cos_sq (phase hp s)
  dsimp [B12, B22, profile, velocity, flux, denom]
  linear_combination (p - 1) * amplitude hp s ^ (p - 2) * amplitude hp s * Real.sin (phase hp s) * ht

lemma cellOperator_profile {p : ℝ} (hp : 1 < p) (s : ℝ) :
    cellOperator hp (profile hp) s = 0 := by
  have hder : deriv (profile hp) = velocity hp := funext fun t => (profile_hasDerivAt hp t).deriv
  have hflux : (fun t => B12 hp t * profile hp t + B22 hp t * velocity hp t) =
      (fun t => (p - 1) * flux hp t) := funext (B_profile_flux hp)
  dsimp [cellOperator]
  rw [hder, B_profile_value, hflux]
  have h := ((flux_hasDerivAt hp s).const_mul (p - 1)).deriv
  change deriv (fun t => (p - 1) * flux hp t) s = _ at h
  rw [h]
  ring

noncomputable def radial {p : ℝ} (hp : 1 < p) (s : ℝ) := amplitude hp s ^ (p - 2)

lemma radial_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (radial hp)
      (-(p - 2) ^ 2 * Real.cos (phase hp s) * Real.sin (phase hp s) /
        denom p (phase hp s) * radial hp s) s := by
  let ρ := amplitude hp s
  let φ := phase hp s
  let d := denom p φ
  have hρ : 0 < ρ := amplitude_pos hp s
  have hpow : ρ ^ (p - 2 - 1) * ρ = ρ ^ (p - 2) := by
    calc
      _ = ρ ^ (p - 2 - 1) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ρ ^ ((p - 2 - 1) + 1) := (Real.rpow_add hρ _ _).symm
      _ = _ := by congr 1; ring
  have hr := (amplitude_hasDerivAt hp s).rpow_const (p := p - 2) (Or.inl hρ.ne')
  change HasDerivAt (radial hp)
    (-(p - 2) * Real.cos φ * Real.sin φ * ρ / d * (p - 2) * ρ ^ (p - 2 - 1)) s at hr
  have he : -(p - 2) * Real.cos φ * Real.sin φ * ρ / d * (p - 2) * ρ ^ (p - 2 - 1) =
      -(p - 2) ^ 2 * Real.cos φ * Real.sin φ / d * ρ ^ (p - 2) := by
    calc
      _ = (-(p - 2) ^ 2 * Real.cos φ * Real.sin φ / d) * (ρ ^ (p - 2 - 1) * ρ) := by ring
      _ = _ := by rw [hpow]
  rw [he] at hr
  exact hr

noncomputable def firstFlux {p : ℝ} (hp : 1 < p) : ℝ → ℝ := radial hp * profile hp

lemma firstFlux_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (firstFlux hp) (B11 hp s * velocity hp s + B12 hp s * acceleration hp s) s := by
  let ρ := amplitude hp s
  let φ := phase hp s
  let d := denom p φ
  have hd : d ≠ 0 := (denom_pos hp φ).ne'
  have hs := Real.sin_sq_add_cos_sq φ
  have hdv := (radial_hasDerivAt hp s).mul (profile_hasDerivAt hp s)
  have he : (-(p - 2) ^ 2 * Real.cos φ * Real.sin φ / d * ρ ^ (p - 2)) * (ρ * Real.cos φ) +
      ρ ^ (p - 2) * (ρ * Real.sin φ) =
      ρ ^ (p - 2) * (1 + (p - 2) * Real.cos φ ^ 2) * (ρ * Real.sin φ) +
      ρ ^ (p - 2) * ((p - 2) * Real.cos φ * Real.sin φ) *
        (-ρ * Real.cos φ * ((p - 1) * Real.cos φ ^ 2 + (2 * p - 3) * Real.sin φ ^ 2) / d) := by
    field_simp
    dsimp [d, denom]
    linear_combination ρ ^ (p - 2) * ρ * Real.cos φ ^ 2 * Real.sin φ * (p - 2) ^ 2 * hs
  change HasDerivAt (firstFlux hp)
    ((-(p - 2) ^ 2 * Real.cos φ * Real.sin φ / d * ρ ^ (p - 2)) * (ρ * Real.cos φ) +
      ρ ^ (p - 2) * (ρ * Real.sin φ)) s at hdv
  change HasDerivAt (firstFlux hp) _ s
  rw [he] at hdv
  exact hdv

lemma B_velocity_flux {p : ℝ} (hp : 1 < p) (s : ℝ) :
    B12 hp s * velocity hp s + B22 hp s * acceleration hp s =
      -(p - 1) * firstFlux hp s := by
  have hd : denom p (phase hp s) ≠ 0 := (denom_pos hp _).ne'
  have ht := Real.sin_sq_add_cos_sq (phase hp s)
  dsimp [B12, B22, velocity, acceleration, firstFlux, radial, profile]
  field_simp
  linear_combination -(p - 1) * amplitude hp s ^ (p - 2) * amplitude hp s * Real.cos (phase hp s) * ht

lemma cellOperator_velocity {p : ℝ} (hp : 1 < p) (s : ℝ) :
    cellOperator hp (velocity hp) s = 0 := by
  have hv : deriv (velocity hp) = acceleration hp := funext fun t => (velocity_hasDerivAt hp t).deriv
  have hflux : (fun t => B12 hp t * velocity hp t + B22 hp t * acceleration hp t) =
      (fun t => -(p - 1) * firstFlux hp t) := funext (B_velocity_flux hp)
  dsimp [cellOperator]
  rw [hv, hflux]
  have h := ((firstFlux_hasDerivAt hp s).const_mul (-(p - 1))).deriv
  change deriv (fun t => -(p - 1) * firstFlux hp t) s = _ at h
  rw [h]
  ring

#print axioms cellOperator_velocity
#print axioms firstFlux_hasDerivAt
#print axioms radial_hasDerivAt
#print axioms B_profile_value
#print axioms B_profile_flux
#print axioms cellOperator_profile
end PLaplaceGenus.Wolff
