import ReconstructionSchauderG2Glue4

/-!
# Reconstruction, premise G2: assembling the tangential premise

* `rb_coord_dist`: `|x₀ - y₀| ≤ dist x y`;
* `rb_RBHolderC_two_of_columns`: `v₁ ∈ C^{2,γ}` on a closed patch once its derivative columns
  `∂ᵢ v₁` are `C^{1,γ}` there.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rb_coord_dist (x y : E) (k : Fin 2) : |x k - y k| ≤ dist x y := by
  rw [dist_eq_norm]
  have := PiLp.norm_apply_le (p := 2) (x - y) k
  simpa [Real.norm_eq_abs] using this

/-- A covector field with `C^{k,γ}` components is `C^{k,γ}`. -/
theorem rb_RBHolderC_covector {γ : ℝ≥0} {S : Set E} (hSu : UniqueDiffOn ℝ S) (hSc : Convex ℝ S)
    {D : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1) {k : ℕ} {c : Fin 2 → E → ℝ}
    (hc : ∀ i, RBHolderC γ S k ℝ (c i)) :
    RBHolderC γ S k Covector (fun x i => c i x) := by
  have h := (rb_RBHolderC_smul hSu hSc hD hγ1 (hc 0) (RBHolderC.const (Pi.single 0 1 : Covector))).add
    hSu (rb_RBHolderC_smul hSu hSc hD hγ1 (hc 1) (RBHolderC.const (Pi.single 1 1 : Covector)))
  refine h.congr fun x _ => ?_
  funext i
  fin_cases i <;> simp

/-- `v₁ ∈ C^{2,γ}` on the closed patch `P` once `v ∈ C^{1,γ}(K)` for a larger closed patch `K`
and the columns `∂ᵢ v₁` are `C^{1,γ}(P)`. -/
theorem rb_RBHolderC_two_of_columns {γ : ℝ≥0} {q₀ : E} {R r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    (hrR : r ≤ R) {v : E → Covector}
    (hv : RBHolderC γ (rrClosedPatch q₀ R) 1 Covector v) (hγ1 : γ ≤ 1)
    (hcol : ∀ i, RBHolderC γ (rrClosedPatch q₀ r) 1 ℝ
      (fun x => fderivWithin ℝ v (rrClosedPatch q₀ R) x (e i) 1)) :
    RBHolderC γ (rrClosedPatch q₀ r) 2 ℝ (fun q => v q 1) := by
  have hPK : rrClosedPatch q₀ r ⊆ rrClosedPatch q₀ R := fun x hx =>
    ⟨closedBall_subset_closedBall hrR hx.1, hx.2⟩
  have hSu := rb_uniqueDiffOn_rrClosedPatch hq₀ hr
  obtain ⟨⟨M, hM⟩, hvd, -⟩ := hv
  have hder : ∀ x ∈ rrClosedPatch q₀ r, HasFDerivWithinAt (fun q => v q 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (fderivWithin ℝ v (rrClosedPatch q₀ R) x)) (rrClosedPatch q₀ r) x := fun x hx =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasFDerivWithinAt
      x ((hvd x (hPK hx)).hasFDerivWithinAt.mono hPK)
  refine ⟨⟨M, fun x hx => (norm_le_pi_norm (v x) 1).trans (hM x (hPK hx))⟩,
    fun x hx => (hder x hx).differentiableWithinAt, ?_⟩
  have hc := (rb_RBHolderC_covector hSu (rb_convex_rrClosedPatch q₀ r) rb_rrClosedPatch_diam hγ1
    hcol).clm hSu rbLin
  refine hc.congr fun x hx => ?_
  rw [(hder x hx).fderivWithin (hSu x hx)]
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_
  simp only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, rbLin_apply_basis,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_coord_dist
#print axioms PLaplaceGenus.rb_RBHolderC_covector
#print axioms PLaplaceGenus.rb_RBHolderC_two_of_columns
