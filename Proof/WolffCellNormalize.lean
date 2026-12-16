import Proof.WolffCellGram

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

noncomputable def gramDet {p : ℝ} (hp : 1 < p) : ℝ :=
  cellPair hp (profile hp) (profile hp) * cellPair hp (velocity hp) (velocity hp) -
    cellPair hp (profile hp) (velocity hp) ^ 2
noncomputable def projectionA {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ) : ℝ :=
  (cellPair hp u (profile hp) * cellPair hp (velocity hp) (velocity hp) -
    cellPair hp u (velocity hp) * cellPair hp (profile hp) (velocity hp)) / gramDet hp
noncomputable def projectionB {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ) : ℝ :=
  (cellPair hp u (velocity hp) * cellPair hp (profile hp) (profile hp) -
    cellPair hp u (profile hp) * cellPair hp (profile hp) (velocity hp)) / gramDet hp
noncomputable def normalized {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ) : ℝ → ℝ :=
  u - (fun s => projectionA hp u * profile hp s) - (fun s => projectionB hp u * velocity hp s)

/-- Explicit inverse-Gram projection makes both weighted moments vanish. -/
theorem normalized_orthogonal {p : ℝ} (hp : 1 < p) (u : ℝ → ℝ) (hu : Continuous u) :
    cellPair hp (normalized hp u) (profile hp) = 0 ∧
      cellPair hp (normalized hp u) (velocity hp) = 0 := by
  let w := profile hp
  let v := velocity hp
  have hw : Continuous w := (profile_smooth hp).continuous
  have hv : Continuous v := (velocity_smooth hp).continuous
  have hd : gramDet hp ≠ 0 := (gram_det_pos hp).ne'
  have hh := cellPair_symm hp (velocity hp) (profile hp)
  have hcA : Continuous (fun s => projectionA hp u * w s) := continuous_const.mul hw
  have hcB : Continuous (fun s => projectionB hp u * v s) := continuous_const.mul hv
  have hfirst (z : ℝ → ℝ) (hz : Continuous z) :
      cellPair hp (normalized hp u) z = cellPair hp u z - projectionA hp u * cellPair hp w z -
        projectionB hp u * cellPair hp v z := by
    dsimp [normalized]
    rw [cellPair_sub_left hp (hu.sub hcA) hcB hz, cellPair_sub_left hp hu hcA hz,
      cellPair_const_mul_left, cellPair_const_mul_left]
  constructor
  · rw [hfirst w hw]
    dsimp [w, v, projectionA, projectionB, gramDet] at *
    rw [hh]
    have hd' : cellPair hp (velocity hp) (velocity hp) * cellPair hp (profile hp) (profile hp) -
        cellPair hp (profile hp) (velocity hp) ^ 2 ≠ 0 := by simpa [mul_comm] using hd
    field_simp [hd']
    ring
  · rw [hfirst v hv]
    dsimp [w, v, projectionA, projectionB, gramDet] at *
    have hd' : cellPair hp (velocity hp) (velocity hp) * cellPair hp (profile hp) (profile hp) -
        cellPair hp (profile hp) (velocity hp) ^ 2 ≠ 0 := by simpa [mul_comm] using hd
    field_simp [hd']
    ring

/-- Linearity of the pointwise second-order cell operator on smooth functions. -/
theorem cellOperator_sub {p : ℝ} (hp : 1 < p) (u v : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) (s : ℝ) :
    cellOperator hp (u - v) s = cellOperator hp u s - cellOperator hp v s := by
  have hu₁ : Differentiable ℝ u := hu.differentiable (by simp)
  have hv₁ : Differentiable ℝ v := hv.differentiable (by simp)
  have hu₂ : Differentiable ℝ (deriv u) := ((contDiff_infty_iff_deriv.mp hu).2).differentiable (by simp)
  have hv₂ : Differentiable ℝ (deriv v) := ((contDiff_infty_iff_deriv.mp hv).2).differentiable (by simp)
  have hb₁ := (B12_smooth hp).differentiable (by simp)
  have hb₂ := (B22_smooth hp).differentiable (by simp)
  have hdu : deriv (u - v) = deriv u - deriv v := by
    funext t
    exact deriv_sub (hu₁ t) (hv₁ t)
  let fluxOf (f : ℝ → ℝ) : ℝ → ℝ := fun t => B12 hp t * f t + B22 hp t * deriv f t
  have hflux : fluxOf (u - v) = fluxOf u - fluxOf v := by
    funext t
    dsimp [fluxOf]
    rw [hdu]
    simp only [Pi.sub_apply]
    ring
  have hfu : DifferentiableAt ℝ (fluxOf u) s := ((hb₁ s).mul (hu₁ s)).add ((hb₂ s).mul (hu₂ s))
  have hfv : DifferentiableAt ℝ (fluxOf v) s := ((hb₁ s).mul (hv₁ s)).add ((hb₂ s).mul (hv₂ s))
  change (p - 1) * (B11 hp s * (u - v) s + B12 hp s * deriv (u - v) s) + deriv (fluxOf (u - v)) s = _
  rw [hdu, hflux, deriv_sub hfu hfv]
  simp only [Pi.sub_apply]
  change _ = ((p - 1) * (B11 hp s * u s + B12 hp s * deriv u s) + deriv (fluxOf u) s) -
    ((p - 1) * (B11 hp s * v s + B12 hp s * deriv v s) + deriv (fluxOf v) s)
  ring

theorem cellOperator_const_mul {p : ℝ} (hp : 1 < p) (a : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (s : ℝ) :
    cellOperator hp (fun t => a * u t) s = a * cellOperator hp u s := by
  have hu₁ : Differentiable ℝ u := hu.differentiable (by simp)
  have hdu : deriv (fun t => a * u t) = fun t => a * deriv u t :=
    funext fun t => deriv_const_mul a (hu₁ t)
  let fluxOf (f : ℝ → ℝ) : ℝ → ℝ := fun t => B12 hp t * f t + B22 hp t * deriv f t
  have hflux : fluxOf (fun t => a * u t) = fun t => a * fluxOf u t := by
    funext t
    dsimp [fluxOf]
    rw [hdu]
    ring
  have hu₂ : Differentiable ℝ (deriv u) := ((contDiff_infty_iff_deriv.mp hu).2).differentiable (by simp)
  have hb₁ := (B12_smooth hp).differentiable (by simp)
  have hb₂ := (B22_smooth hp).differentiable (by simp)
  have hfu : DifferentiableAt ℝ (fluxOf u) s := ((hb₁ s).mul (hu₁ s)).add ((hb₂ s).mul (hu₂ s))
  change (p - 1) * (B11 hp s * (a * u s) + B12 hp s * deriv (fun t => a * u t) s) +
    deriv (fluxOf (fun t => a * u t)) s = a * ((p - 1) * (B11 hp s * u s + B12 hp s * deriv u s) + deriv (fluxOf u) s)
  rw [hdu, hflux, deriv_const_mul a hfu]
  ring

/-- The explicit inverse-Gram projection preserves the equation and fixes
both weighted moments. -/
theorem normalized_solution {p : ℝ} (hp : 1 < p) (u F : ℝ → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hup : Function.Periodic u (period p))
    (hsol : ∀ s, cellOperator hp u s = F s) :
    ContDiff ℝ (⊤ : ℕ∞) (normalized hp u) ∧ Function.Periodic (normalized hp u) (period p) ∧
    (∀ s, cellOperator hp (normalized hp u) s = F s) ∧
    cellPair hp (normalized hp u) (profile hp) = 0 ∧ cellPair hp (normalized hp u) (velocity hp) = 0 := by
  let f : ℝ → ℝ := fun s => projectionA hp u * profile hp s
  let g : ℝ → ℝ := fun s => projectionB hp u * velocity hp s
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.mul ((profile_smooth hp).of_le le_top)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.mul ((velocity_smooth hp).of_le le_top)
  have hfp : Function.Periodic f (period p) := fun s => by simp [f, profile_periodic hp]
  have hgp : Function.Periodic g (period p) := fun s => by simp [g, velocity_periodic hp]
  have hfo (s : ℝ) : cellOperator hp f s = 0 := by
    rw [cellOperator_const_mul hp _ _ ((profile_smooth hp).of_le le_top), cellOperator_profile, mul_zero]
  have hgo (s : ℝ) : cellOperator hp g s = 0 := by
    rw [cellOperator_const_mul hp _ _ ((velocity_smooth hp).of_le le_top), cellOperator_velocity, mul_zero]
  have horth := normalized_orthogonal hp u hu.continuous
  refine ⟨(hu.sub hf).sub hg, (hup.sub hfp).sub hgp, ?_, horth.1, horth.2⟩
  intro s
  change cellOperator hp ((u - f) - g) s = F s
  rw [cellOperator_sub hp (u - f) g (hu.sub hf) hg, cellOperator_sub hp u f hu hf,
    hfo, hgo, sub_zero, sub_zero]
  exact hsol s

/-- Smooth periodic solvability with both weighted normalizations. -/
theorem exists_normalized_periodic_cell_solution {p : ℝ} (hp : 1 < p) (F : ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hper : Function.Periodic F (period p))
    (horth₁ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F s = 0)
    (horth₂ : ∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F s = 0) :
    ∃ v : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ Function.Periodic v (period p) ∧
      (∀ s, cellOperator hp v s = F s) ∧
      cellPair hp v (profile hp) = 0 ∧ cellPair hp v (velocity hp) = 0 := by
  obtain ⟨u, hu, hup, hsol⟩ := exists_periodic_cell_solution hp F hF hper horth₁ horth₂
  exact ⟨normalized hp u, normalized_solution hp u F hu hup hsol⟩

#print axioms normalized_solution
#print axioms exists_normalized_periodic_cell_solution
#print axioms cellOperator_sub
#print axioms cellOperator_const_mul
#print axioms normalized_orthogonal
end PLaplaceGenus.Wolff
