import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section

open Set Metric

namespace PLaplaceGenus.SurfaceExtension

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Strict positivity of a continuous family of bilinear forms is open
in finite dimension. The test uses the compact unit sphere. -/
theorem isOpen_positiveBilinearLocus (Q : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hQ : Continuous Q) :
    IsOpen {x | ∀ v : E, v ≠ 0 → 0 < Q x v v} := by
  let S := sphere (0 : E) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let neg : Set (X × S) := {p | Q p.1 p.2.val p.2.val ≤ 0}
  have hval : Continuous (fun p : X × S ↦ p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hneg : IsClosed neg :=
    isClosed_le ((hQ.comp continuous_fst).clm_apply hval |>.clm_apply hval) continuous_const
  have hclosed : IsClosed (Prod.fst '' neg) :=
    isClosedMap_fst_of_compactSpace _ hneg
  have heq : (Prod.fst '' neg)ᶜ = {x | ∀ v : E, v ≠ 0 → 0 < Q x v v} := by
    ext x
    constructor
    · intro hx v hv
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w := ‖v‖⁻¹ • v
      have hw : w ∈ S := by
        rw [show S = sphere (0 : E) 1 by rfl, mem_sphere_zero_iff_norm]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnv.le),
          inv_mul_cancel₀ hnv.ne']
      have hp : 0 < Q x w w := by
        by_contra! hn
        exact hx ⟨(x, ⟨w, hw⟩), hn, rfl⟩
      dsimp only [w] at hp
      simp only [map_smul, smul_apply, smul_eq_mul] at hp
      exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (inv_nonneg.mpr hnv.le))
        (inv_nonneg.mpr hnv.le)
    · intro hx hbad
      obtain ⟨⟨_, ⟨v, hv⟩⟩, hle, rfl⟩ := hbad
      have hv0 : v ≠ 0 := by
        intro he
        have hn := mem_sphere_zero_iff_norm.mp hv
        simp [he] at hn
      exact (not_lt_of_ge hle) (hx v hv0)
  exact heq ▸ hclosed.isOpen_compl

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.isOpen_positiveBilinearLocus
