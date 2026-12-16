import WeightRecoveryEffective

/-!
# Theorem 11.5 (`th:mixedrecovery`): one common map

Let `Φ₂` pull the quadratic density `α₂ g₂⁻¹ dV_{g₂}` back to `α₁ g₁⁻¹ dV_{g₁}` (the output of
Theorem A.1), and let `Φ_p` pull the effective metric `σ₂^{2/(2-p)} g₂` back to
`σ₁^{2/(2-p)} g₁` with positive chart Jacobians, both smooth and boundary fixing. Both maps are
conformal from `g₁` to `g₂`, so `Φ₂⁻¹ ∘ Φ_p` is a boundary-fixing conformal automorphism of
`g₁` and is the identity by `lem:conf`. Hence `Φ₂ = Φ_p`, and a single map satisfies both
identities, with `α₂ ∘ Φ = α₁`.

* `wr_conformalPullbackEq_comp_symm` : `Φ₂⁻¹ ∘ Φ_p` is conformal for `g₁` when `Φ₂, Φ_p` are
  conformal from `g₁` to `g₂` (chain rule `wr_surfaceMapJacobian_comp`).
* `mixed_common_map` : the common map.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

/-- Pushing a density forward along a product is pushing twice. -/
theorem wr_push_mul (B P X : Mat₂) :
    (B * P).det⁻¹ • ((B * P) * X * (B * P)ᵀ) =
      B.det⁻¹ • (B * (P.det⁻¹ • (P * X * Pᵀ)) * Bᵀ) := by
  simp only [Matrix.det_mul, mul_inv, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Matrix.mul_assoc]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
theorem wr_map_interior (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) {x : M} (hint : x ∈ (𝓡∂ 2).interior M) :
    Φ x ∈ (𝓡∂ 2).interior M := by
  have hI : Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M = (𝓡∂ 2).interior M :=
    Φ.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
  change x ∈ Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M
  rw [hI]; exact hint

omit [T2Space M] [Fintype ι] in
/-- If `Φ₂` and `Φ` both pull the conformal structure of `C₂` back to that of `C₁`, then
`Φ₂⁻¹ ∘ Φ` pulls the conformal structure of `C₁` back to itself. -/
theorem wr_conformalPullbackEq_comp_symm
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C₁ C₂ : SurfaceConductivityDensity c) (Φ₂ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (h₂ : SurfaceConductivityDensity.ConformalPullbackEq c Φ₂ C₁ C₂)
    (h : SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂) :
    SurfaceConductivityDensity.ConformalPullbackEq c (Φ.trans Φ₂.symm) C₁ C₁ := by
  intro i k x hx hk hint
  have hΦ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hΦ₂1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ₂ := Φ₂.contMDiff.of_le (by simp)
  have hΦ₂s1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ₂.symm := Φ₂.symm.contMDiff.of_le (by simp)
  set y := Φ x with hy
  set x' := Φ₂.symm y with hx'
  have hΨx : (Φ.trans Φ₂.symm) x = x' := rfl
  have hk' : x' ∈ (c k).source := hΨx ▸ hk
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ y)
  have hj : y ∈ (c j).source := (c j).innerSource_subset_source hj
  have hyint : y ∈ (𝓡∂ 2).interior M := wr_map_interior Φ hint
  have hx'int : x' ∈ (𝓡∂ 2).interior M := wr_map_interior Φ₂.symm hyint
  have hΦ₂x' : Φ₂ x' = y := Φ₂.apply_symm_apply y
  -- Jacobians
  set A := surfaceMapJacobian c Φ₂ k j x'
  set B := surfaceMapJacobian c Φ₂.symm j k y
  set P := surfaceMapJacobian c Φ i j x
  have hAB : A * B = 1 := by
    have hcomp := wr_surfaceMapJacobian_comp hc hΦ₂s1 hΦ₂1 ((c j).source_subset hj)
      ((c k).source_subset hk') (by rw [hΦ₂x']; exact (c j).source_subset hj) hyint hx'int
    have hid : (Φ₂ ∘ Φ₂.symm : M → M) = id := funext fun z => Φ₂.apply_symm_apply z
    rw [hid, wr_surfaceMapJacobian_id hc ((c j).source_subset hj) hyint] at hcomp
    exact hcomp.symm
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hJ : surfaceMapJacobian c (Φ.trans Φ₂.symm) i k x = B * P :=
    wr_surfaceMapJacobian_comp hc hΦ1 hΦ₂s1 ((c i).source_subset hx)
      ((c j).source_subset hj) ((c k).source_subset hk') hint hyint
  obtain ⟨hA, eA⟩ := h₂ k j x' hk' (hΦ₂x' ▸ hj) hx'int
  obtain ⟨hP, eP⟩ := h i j x hx hj hint
  rw [hΦ₂x'] at eA
  have hdetB : 0 < B.det := by
    have := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at this
    have hB : B.det = A.det⁻¹ := eq_inv_of_mul_eq_one_right this
    rw [hB]; exact inv_pos.2 hA
  refine ⟨?_, ?_⟩
  · rw [hJ, Matrix.det_mul]; exact mul_pos hdetB hP
  · rw [hJ, hΨx, wr_push_mul, ← eP, eA, ← wr_push_mul, hBA]
    simp only [Matrix.det_one, inv_one, one_smul, Matrix.one_mul, Matrix.transpose_one,
      Matrix.mul_one]

omit [Fintype ι] in
/-- **Theorem 11.5, common map.** Let `Φ₂` be a smooth boundary-fixing diffeomorphism with
`Φ₂^* (α₂ g₂⁻¹ dV_{g₂}) = α₁ g₁⁻¹ dV_{g₁}`, and `Φ_p` a smooth boundary-fixing diffeomorphism
with positive chart Jacobians and `Φ_p^* (σ₂^{2/(2-p)} g₂) = σ₁^{2/(2-p)} g₁`, where `g₁` is a
smooth chart metric. Then `Φ₂ = Φ_p`, and this one map `Φ` satisfies `α₂ ∘ Φ = α₁`,
`Φ^* (α₂ g₂⁻¹ dV_{g₂}) = α₁ g₁⁻¹ dV_{g₁}` and `Φ^* (σ₂^{2/(2-p)} g₂) = σ₁^{2/(2-p)} g₁`. -/
theorem mixed_common_map [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g₁ g₂ : SurfaceMetricInCharts c) (hg₁ : g₁.IsSmooth)
    (α₁ α₂ : M → ℝ) (hα₁ : Continuous α₁) (hα₂ : Continuous α₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (p : ℝ) (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ₂ Φp : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hfix₂ : ∀ x ∈ (𝓡∂ 2).boundary M, Φ₂ x = x) (hfixp : ∀ x ∈ (𝓡∂ 2).boundary M, Φp x = x)
    (h₂ : SurfaceConductivityDensity.PullbackEq c Φ₂
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ α₁ hα₁ hα₁pos)
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₂ α₂ hα₂ hα₂pos))
    (hp : MetricPullbackInCharts c Φp (g₁.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ₂ : M → M) = Φp ∧
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x, α₂ (Φ x) = α₁ x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ
        (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ α₁ hα₁ hα₁pos)
        (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₂ α₂ hα₂ hα₂pos) ∧
      MetricPullbackInCharts c Φ (g₁.effectiveMetric p σ₁ hσ₁ hσ₁pos)
        (g₂.effectiveMetric p σ₂ hσ₂ hσ₂pos) := by
  have hconf₂ := wr_unit_conformal_of_pullbackEq hc horient g₁ g₂ α₁ α₂ hα₁ hα₂ hα₁pos hα₂pos h₂
  have hconfp := wr_unit_conformal_of_effectiveMetric_pullback hc horient g₁ g₂ p σ₁ σ₂ hσ₁ hσ₂
    hσ₁pos hσ₂pos hp
  have hΨfix : ∀ x ∈ (𝓡∂ 2).boundary M, (Φp.trans Φ₂.symm) x = x := by
    intro x hx
    change Φ₂.symm (Φp x) = x
    rw [hfixp x hx]
    calc Φ₂.symm x = Φ₂.symm (Φ₂ x) := by rw [hfix₂ x hx]
      _ = x := Φ₂.symm_apply_apply x
  have hid := conformalRigidity_eq_id hc horient hcover hbd _
    (wr_unitQuadratic_isSmooth hc horient g₁ hg₁) (Φp.trans Φ₂.symm) hΨfix
    (wr_conformalPullbackEq_comp_symm hc hcover _ _ Φ₂ Φp hconf₂ hconfp)
  have heq : (Φ₂ : M → M) = Φp := by
    funext x
    have hx : Φ₂.symm (Φp x) = x := congrFun hid x
    have hx' := congrArg Φ₂ hx
    rw [Φ₂.apply_symm_apply] at hx'
    exact hx'.symm
  refine ⟨heq, Φ₂, hfix₂, ?_, h₂, heq ▸ hp⟩
  have hcont : Continuous (fun x => α₂ (Φ₂ x)) := hα₂.comp Φ₂.continuous
  refine congrFun (wr_eq_of_eqOn_interior hcont hα₁ fun x hint => ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ (Φ₂ x))
  exact wr_weight_comp_of_pullbackEq hc horient g₁ g₂ α₁ α₂ hα₁ hα₂ hα₁pos hα₂pos h₂
    ((c i).innerSource_subset_source hi) ((c j).innerSource_subset_source hj) hint

end PLaplaceGenus

#print axioms PLaplaceGenus.wr_conformalPullbackEq_comp_symm
#print axioms PLaplaceGenus.mixed_common_map
