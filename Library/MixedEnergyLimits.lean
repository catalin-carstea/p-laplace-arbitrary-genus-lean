import Mathlib.Topology.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology

namespace PLaplaceGenus

/-- A vanishing nonnegative penalty preserves the infimum of the leading energy.
Near-minimizers may depend on the desired accuracy. -/
theorem tendsto_inf_add_vanishing_penalty
    {Z I : Type*} {l : Filter I} {D : Set Z} {A B : Z → ℝ}
    {a : ℝ} {ε : I → ℝ}
    (hD : D.Nonempty)
    (hA : ∀ z ∈ D, a ≤ A z)
    (hnear : ∀ δ > 0, ∃ z ∈ D, A z < a + δ)
    (hB : ∀ z ∈ D, 0 ≤ B z)
    (hε : Tendsto ε l (𝓝 0))
    (hεnonneg : ∀ᶠ t in l, 0 ≤ ε t) :
    Tendsto (fun t => sInf ((fun z => A z + ε t * B z) '' D)) l (𝓝 a) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [hεnonneg] with t ht
    have hmin : a ≤ sInf ((fun z => A z + ε t * B z) '' D) := by
      apply le_csInf (hD.image _)
      rintro x ⟨z, hz, rfl⟩
      exact (hA z hz).trans (le_add_of_nonneg_right (mul_nonneg ht (hB z hz)))
    exact hb.trans_le hmin
  · intro b hb
    obtain ⟨z, hz, hAz⟩ := hnear ((b - a) / 2) (by linarith)
    have hlim : Tendsto (fun t => A z + ε t * B z) l (𝓝 (A z)) := by
      simpa using tendsto_const_nhds.add (hε.mul_const (B z))
    have hevent : ∀ᶠ t in l, A z + ε t * B z < b :=
      hlim.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [hεnonneg, hevent] with t ht hz'
    have hbound : BddBelow ((fun z => A z + ε t * B z) '' D) := by
      refine ⟨a, ?_⟩
      rintro x ⟨y, hy, rfl⟩
      exact (hA y hy).trans (le_add_of_nonneg_right (mul_nonneg ht (hB y hy)))
    exact (csInf_le hbound ⟨z, hz, rfl⟩).trans_lt hz'

/-- Scaling the boundary trace and the competing sections yields the exact
infimum rescaling for two positively homogeneous energies. -/
theorem mixed_energy_scale_infimum
    {Z Y : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Y] [Module ℝ Y]
    (T : Z →ₗ[ℝ] Y) (A B : Z → ℝ) (q r : ℝ)
    (hA : ∀ s > 0, ∀ v, A (s • v) = s ^ q * A v)
    (hB : ∀ s > 0, ∀ v, B (s • v) = s ^ r * B v)
    (s : ℝ) (hs : 0 < s) (f : Y)
    (hne : {v | T v = f}.Nonempty)
    (hbelow : BddBelow ((fun v => A v + s ^ (r - q) * B v) '' {v | T v = f})) :
    sInf ((fun v => A v + B v) '' {v | T v = s • f}) =
      s ^ q * sInf ((fun v => A v + s ^ (r - q) * B v) '' {v | T v = f}) := by
  let D := {v | T v = f}
  let J := (fun v => A v + s ^ (r - q) * B v) '' D
  have hpow : 0 < s ^ q := Real.rpow_pos_of_pos hs _
  have hsets : ((fun v => A v + B v) '' {v | T v = s • f}) =
      (fun x : ℝ => s ^ q * x) '' J := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      let v := s⁻¹ • u
      have hv : T v = f := by
        dsimp [v]
        rw [map_smul, hu, inv_smul_smul₀ hs.ne']
      refine ⟨A v + s ^ (r - q) * B v, ⟨v, hv, rfl⟩, ?_⟩
      have huv : s • v = u := by dsimp [v]; exact smul_inv_smul₀ hs.ne' u
      change s ^ q * (A v + s ^ (r - q) * B v) = A u + B u
      rw [← huv, hA s hs, hB s hs]
      rw [mul_add, ← mul_assoc, ← Real.rpow_add hs]
      congr 1
      ring_nf
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨s • v, ?_, ?_⟩
      · change T (s • v) = s • f
        change T v = f at hv
        rw [map_smul, hv]
      · change A (s • v) + B (s • v) = s ^ q * (A v + s ^ (r - q) * B v)
        rw [hA s hs, hB s hs, mul_add, ← mul_assoc, ← Real.rpow_add hs]
        congr 1
        ring_nf
  rw [hsets]
  exact ((OrderIso.mulLeft₀ (s ^ q) hpow).map_csInf' (hne.image _) hbelow).symm

/-- The normalized mixed energy tends to the leading pure energy when
the relative homogeneous coefficient tends to zero. -/
theorem tendsto_mixed_energy_scaled
    {Z Y I : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup Y] [Module ℝ Y]
    {l : Filter I} (T : Z →ₗ[ℝ] Y) (A B : Z → ℝ) (q r : ℝ)
    (hA : ∀ s > 0, ∀ v, A (s • v) = s ^ q * A v)
    (hB : ∀ s > 0, ∀ v, B (s • v) = s ^ r * B v)
    (f : Y) (a : ℝ) (hD : {v | T v = f}.Nonempty)
    (hbelow : ∀ v, T v = f → a ≤ A v)
    (hnear : ∀ δ > 0, ∃ v, T v = f ∧ A v < a + δ)
    (hBnonneg : ∀ v, T v = f → 0 ≤ B v)
    (s : I → ℝ) (hs : ∀ᶠ t in l, 0 < s t)
    (ht : Tendsto (fun t => (s t) ^ (r - q)) l (𝓝 0)) :
    Tendsto (fun t => ((s t) ^ q)⁻¹ *
      sInf ((fun v => A v + B v) '' {v | T v = s t • f})) l (𝓝 a) := by
  have hcoef : ∀ᶠ t in l, 0 ≤ (s t) ^ (r - q) :=
    hs.mono fun t h => Real.rpow_nonneg h.le _
  have hn : ∀ δ > 0, ∃ v ∈ {v | T v = f}, A v < a + δ := by
    intro δ hδ
    obtain ⟨v, hv, hv'⟩ := hnear δ hδ
    exact ⟨v, hv, hv'⟩
  have hlim := tendsto_inf_add_vanishing_penalty hD hbelow hn hBnonneg ht hcoef
  apply hlim.congr'
  filter_upwards [hs] with t ht'
  have hcoeff : 0 ≤ (s t) ^ (r - q) := Real.rpow_nonneg ht'.le _
  have hb : BddBelow ((fun v => A v + (s t) ^ (r - q) * B v) '' {v | T v = f}) := by
    refine ⟨a, ?_⟩
    rintro x ⟨v, hv, rfl⟩
    exact (hbelow v hv).trans (le_add_of_nonneg_right (mul_nonneg hcoeff (hBnonneg v hv)))
  rw [mixed_energy_scale_infimum T A B q r hA hB (s t) ht' f hD hb,
    ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht' q).ne', one_mul]

#print axioms tendsto_inf_add_vanishing_penalty
#print axioms mixed_energy_scale_infimum
#print axioms tendsto_mixed_energy_scaled

end PLaplaceGenus
