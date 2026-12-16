import FlatEllipticHalfBallPerturbation
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.LinearIsometry
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.Basic
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Euclidean.Plane

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

open Filter Function Set Metric MeasureTheory TopologicalSpace TauCeti
open scoped NNReal ENNReal ContDiff Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The coordinate half-ball is the interior of its closed core, and fills it densely. -/
theorem closure_flatHalfBallOpen (k : Fin 2) {r : ℝ} (hr : 0 < r) :
    closure (flatHalfBallOpen k r) = flatHalfBallCore k r := by
  rw [← interior_flatHalfBallCore k hr,
    (convex_flatHalfBallCore k r).closure_interior_eq_closure_of_nonempty_interior
      (interior_flatHalfBallCore_nonempty k hr),
    (isCompact_flatHalfBallCore k r).isClosed.closure_eq]

/-- The closed-half-ball Sobolev-to-Hölder representative, for scalar W²,²
fields and every exponent below one. -/
theorem exists_flatHalfBall_sobolevMorreyL {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (k : Fin 2) {r : ℝ} (hr : 0 < r) :
    ∃ T : Wkp volume ⟨flatHalfBallOpen k r, isOpen_flatHalfBallOpen k r⟩ 2 2 →L[ℝ]
        HolderSpace α (flatHalfBallCore k r) ℝ,
      ∀ u, ∀ᵐ x ∂(volume : Measure E).restrict (flatHalfBallOpen k r),
        ∀ hx : x ∈ flatHalfBallOpen k r,
          T u ⟨x, flatHalfBallOpen_subset_core k r hx⟩ = Wkp.value 2 u x := by
  let Ω : Opens E := ⟨flatHalfBallOpen k r, isOpen_flatHalfBallOpen k r⟩
  let z := Complex.orthonormalBasisOneI.repr.symm
  let e : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ) := z.trans
    (if k = 0 then Complex.equivRealProdL2 else Complex.equivRealProdL2Swap)
  have hfst (x : E) : (e x).fst = x k := by
    fin_cases k <;>
      simp [e, z, Complex.equivRealProdL2_apply, Complex.equivRealProdL2Swap_apply,
        Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re, Complex.mul_im]
  have he (x : E) : e x ∈ halfDisc r ↔ x ∈ Ω := by
    rw [mem_halfDisc, e.norm_map, hfst]
    change (‖x‖ < r ∧ 0 < x k) ↔ x ∈ ball (0 : E) r ∩ {x | 0 < x k}
    rw [mem_inter_iff, mem_ball_zero_iff]
    rfl
  have himg : e '' (Ω : Set E) = (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).2 hx
    · intro hy
      refine ⟨e.symm y, (he (e.symm y)).1 ?_, e.apply_symm_apply y⟩
      rwa [e.apply_symm_apply]
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_halfDisc r
  have hLip : (e '' (Ω : Set E)).IsLipschitzDomainWith L := himg.symm ▸ hL
  have hB : Bornology.IsBounded (Ω : Set E) :=
    (isBounded_ball : Bornology.IsBounded (ball (0 : E) r)).subset inter_subset_left
  have hαR : (α : ℝ) < 1 := hα1
  have hαR₀ : (0 : ℝ) < α := hα
  let Q : ℝ := 2 / (1 - (α : ℝ))
  have hQ : 2 < Q := by
    apply (lt_div_iff₀ (sub_pos.mpr hαR)).2
    linarith
  let q : ℝ≥0 := Q.toNNReal
  have hqQ : (q : ℝ) = Q := Real.coe_toNNReal _ (by linarith)
  have hq : (2 : ℝ≥0) < q := by exact_mod_cast (show (2 : ℝ) < (q : ℝ) by rwa [hqQ])
  have Hfin : Module.finrank ℝ E = 2 := by simp
  have hq₁ : (2 : ℝ≥0∞)⁻¹ ≤ (q : ℝ≥0∞)⁻¹ + 1 * (Module.finrank ℝ E : ℝ≥0∞)⁻¹ := by
    rw [Hfin, Nat.cast_ofNat, one_mul]
    exact self_le_add_left _ _
  have hq₂ : (q : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by exact_mod_cast hq.le)
  have hβ : (1 - (Module.finrank ℝ E : ℝ≥0) / q : ℝ≥0) = α := by
    rw [Hfin, Nat.cast_ofNat]
    have hqpos : (0 : ℝ) < (q : ℝ) := by rw [hqQ]; linarith
    have hx : (2 : ℝ) / q = 1 - (α : ℝ) := by rw [hqQ]; dsimp [Q]; field_simp
    have hle : (2 / q : ℝ≥0) ≤ 1 := by
      exact_mod_cast (show (2 : ℝ) / q ≤ 1 by rw [hx]; linarith)
    apply NNReal.eq
    rw [NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_one, hx]
    ring
  obtain ⟨T, hT⟩ := Wkp.exists_morreyEmbeddingL_of_isLipschitzDomainWith_image
    (p := 2) e hLip hB 1 (by simpa only [Hfin, Nat.cast_ofNat] using hq) hq₁ hq₂
  let S := flatHalfBallCore k r
  let ιS (x : S) : closure (Ω : Set E) := ⟨x, closure_flatHalfBallOpen k hr |>.symm ▸ x.2⟩
  have hLipS : LipschitzWith 1 ιS := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    rfl
  suffices hex : ∃ M : Wkp volume Ω 2 2 →L[ℝ]
      HolderSpace (1 - Module.finrank ℝ E / q) S ℝ,
      ∀ u, ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E),
        ∀ hx : x ∈ Ω, M u ⟨x, flatHalfBallOpen_subset_core k r hx⟩ = Wkp.value 2 u x by
    rw [hβ] at hex
    exact hex
  refine ⟨(HolderSpace.compLipschitzL ιS hLipS).comp T, fun u => ?_⟩
  filter_upwards [ae_restrict_of_ae (hT u)] with x hx hxΩ
  exact hx hxΩ

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatHalfBall_sobolevMorreyL
