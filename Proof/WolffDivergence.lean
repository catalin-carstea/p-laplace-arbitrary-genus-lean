import Proof.WolffProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter Set
open scoped Topology
namespace PLaplaceGenus.Wolff

noncomputable def flux {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  amplitude hp s ^ (p - 2) * velocity hp s

/-- The original divergence-form profile equation (eq:w). -/
theorem flux_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (flux hp) (-(p - 1) * amplitude hp s ^ (p - 2) * profile hp s) s := by
  let φ := phase hp s
  let d := denom p φ
  let ρ := amplitude hp s
  have hρ : 0 < ρ := amplitude_pos hp s
  have hd : d ≠ 0 := (denom_pos hp φ).ne'
  have hr := (amplitude_hasDerivAt hp s).rpow_const (p := p - 2) (Or.inl hρ.ne')
  have hv := velocity_hasDerivAt hp s
  have hf := hr.mul hv
  have hpow : ρ ^ (p - 3) * ρ = ρ ^ (p - 2) := by
    calc
      _ = ρ ^ (p - 3) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ρ ^ ((p - 3) + 1) := (Real.rpow_add hρ _ _).symm
      _ = _ := by congr 1; ring
  have halg : -(p - 2) ^ 2 * Real.sin φ ^ 2 -
      ((p - 1) * Real.cos φ ^ 2 + (2 * p - 3) * Real.sin φ ^ 2) = -(p - 1) * d := by
    dsimp [d, denom]
    ring
  have he :
    (-(p - 2) * Real.cos φ * Real.sin φ * ρ / d * (p - 2) * ρ ^ (p - 2 - 1)) *
      (ρ * Real.sin φ) + ρ ^ (p - 2) *
      (-ρ * Real.cos φ * ((p - 1) * Real.cos φ ^ 2 + (2 * p - 3) * Real.sin φ ^ 2) / d) =
    -(p - 1) * ρ ^ (p - 2) * (ρ * Real.cos φ) := by
    have heP : p - 2 - 1 = p - 3 := by ring
    rw [heP]
    calc
      _ = (ρ ^ (p - 3) * ρ) * (ρ * Real.cos φ) / d *
          (-(p - 2) ^ 2 * Real.sin φ ^ 2) + ρ ^ (p - 2) * (ρ * Real.cos φ) / d *
          (-((p - 1) * Real.cos φ ^ 2 + (2 * p - 3) * Real.sin φ ^ 2)) := by ring
      _ = ρ ^ (p - 2) * (ρ * Real.cos φ) / d * (-(p - 1) * d) := by rw [hpow, ← mul_add, ← sub_eq_add_neg, halg]
      _ = _ := by field_simp
  change HasDerivAt (flux hp)
    ((-(p - 2) * Real.cos φ * Real.sin φ * ρ / d * (p - 2) * ρ ^ (p - 2 - 1)) *
      (ρ * Real.sin φ) + ρ ^ (p - 2) *
      (-ρ * Real.cos φ * ((p - 1) * Real.cos φ ^ 2 + (2 * p - 3) * Real.sin φ ^ 2) / d)) s at hf
  rw [he] at hf
  exact hf

#print axioms flux_hasDerivAt
end PLaplaceGenus.Wolff
