import HomogeneousSecondResponse

open Filter Set
open scoped Topology
namespace PLaplaceGenus

noncomputable def traceBregmanQuotient {X : Type*} [AddCommGroup X] [Module ℝ X]
    (E : X → ℝ) (J : X →ₗ[ℝ] ℝ) (f k : X) (t : ℝ) : ℝ :=
  2 / t^2 * (E (f + t • k) - E f - t * J k)

 theorem traceBregmanQuotient_isLeast
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (E : X → ℝ) (B : Y → ℝ) (T : Y →ₗ[ℝ] X) (J : X →ₗ[ℝ] ℝ)
    (f k : X) (u u' : Y) (t : ℝ) (ht : t ≠ 0)
    (hu : T u = f) (hu' : T u' = f + t • k)
    (hE : E f = B u) (hE' : E (f + t • k) = B u')
    (hmin : ∀ w, T w = f + t • k → B u' ≤ B w) :
    IsLeast ((fun v : Y => 2 / t^2 * (B (u + t • v) - B u - t * J (T v))) ''
      {v | T v = k}) (traceBregmanQuotient E J f k t) := by
  have htpos : 0 ≤ 2 / t^2 := div_nonneg (by norm_num) (sq_nonneg t)
  have hv : T (t⁻¹ • (u' - u)) = k := by
    simp only [map_smul, map_sub, hu', hu]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hw : u + t • (t⁻¹ • (u' - u)) = u' := by
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    abel
  constructor
  · refine ⟨t⁻¹ • (u' - u), hv, ?_⟩
    simp [traceBregmanQuotient, hw, hv, hE, hE']
  · rintro z ⟨v, hv', rfl⟩
    change T v = k at hv'
    have htrace : T (u + t • v) = f + t • k := by simp [hu, hv']
    have hb := hmin (u + t • v) htrace
    simp only [traceBregmanQuotient, hE, hE', hv']
    exact mul_le_mul_of_nonneg_left (by linarith) htpos

theorem tendsto_symmetricSecondQuotient_of_traceBregmanQuotient
    {X : Type*} [AddCommGroup X] [Module ℝ X] (E : X → ℝ) (J : X →ₗ[ℝ] ℝ)
    (f k : X) (S : ℝ)
    (h : Tendsto (traceBregmanQuotient E J f k) (𝓝[≠] 0) (𝓝 S)) :
    Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 S) := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  have hh := (h.add (h.comp hneg)).div_const 2
  have heq : symmetricSecondQuotient E f k =
      (fun t => (traceBregmanQuotient E J f k t + traceBregmanQuotient E J f k (-t)) / 2) := by
    funext t
    simp only [symmetricSecondQuotient, traceBregmanQuotient, neg_sq]
    ring
  rw [heq]
  simpa using hh

#print axioms PLaplaceGenus.traceBregmanQuotient_isLeast
#print axioms PLaplaceGenus.tendsto_symmetricSecondQuotient_of_traceBregmanQuotient
end PLaplaceGenus
