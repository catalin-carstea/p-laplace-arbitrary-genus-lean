import BoundaryCapSmoothPolar

noncomputable section

open Set Function Metric TauCeti Topology

namespace PLaplaceGenus

/-- The overlap of an enlarged disk with its inward collar is connected. -/
theorem isConnected_capAnnulus {R : ℝ} (hR : 1 < R) :
    IsConnected {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < R} := by
  let f (p : Circle × ℝ) : ℂ := p.2 • (p.1 : ℂ)
  have hf : Continuous f := by fun_prop
  have hEq : f '' ((univ : Set Circle) ×ˢ Ioo 1 R) = {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < R} := by
    ext z
    constructor
    · rintro ⟨⟨u,r⟩,⟨_,hr⟩,rfl⟩
      change 1 < ‖r • (u : ℂ)‖ ∧ ‖r • (u : ℂ)‖ < R
      rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (zero_le_one.trans hr.1.le)]
      exact hr
    · rintro ⟨hz,hzR⟩
      refine ⟨(capDirection z,‖z‖),⟨mem_univ _,hz,hzR⟩,?_⟩
      exact norm_smul_capDirection (norm_pos_iff.mp (zero_lt_one.trans hz))
  rw [← hEq]
  exact (isConnected_univ.prod (isConnected_Ioo hR)).image f hf.continuousOn

end PLaplaceGenus

#print axioms PLaplaceGenus.isConnected_capAnnulus
