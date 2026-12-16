import WeightedChartFluxFactor

open Matrix Set Metric Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem exists_uniform_operator_bounds_of_injective
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set X} (hK : IsCompact K) (hKn : K.Nonempty)
    {L : X → E →L[ℝ] E} (hL : ContinuousOn L K)
    (hLi : ∀ x ∈ K, ∀ v : E, v ≠ 0 → L x v ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧ ∀ x ∈ K,
      ‖L x‖ ≤ M ∧ ∀ v : E, m * ‖v‖ ≤ ‖L x v‖ := by
  let W := K ×ˢ sphere (0 : E) 1
  have hW : IsCompact W := hK.prod (isCompact_sphere _ _)
  have hWn : W.Nonempty := hKn.prod (NormedSpace.sphere_nonempty.2 zero_le_one)
  let N := fun q : X × E => ‖L q.1 q.2‖
  have hLF : ContinuousOn (fun q : X × E => L q.1) W := by
    apply hL.comp (f := Prod.fst) continuous_fst.continuousOn
    exact fun q (hq : q ∈ W) => hq.1
  have hNc : ContinuousOn N W := (hLF.clm_apply continuous_snd.continuousOn).norm
  obtain ⟨z, hz, hzmin⟩ := hW.exists_isMinOn hWn hNc
  obtain ⟨y, _, hymax⟩ := hK.exists_isMaxOn hKn hL.norm
  have hnz : z.2 ≠ 0 := by
    have h := mem_sphere_zero_iff_norm.1 hz.2
    exact norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  have hpos : 0 < N z := norm_pos_iff.2 (hLi z.1 hz.1 z.2 hnz)
  refine ⟨N z, ‖L y‖, hpos, norm_nonneg _, fun x hx => ⟨hymax hx, fun v => ?_⟩⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero, norm_zero, mul_zero]
  have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv
  let u := ‖v‖⁻¹ • v
  have hu : u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
      inv_mul_cancel₀ hvp.ne']
  have hnorm : ‖L x u‖ = ‖v‖⁻¹ * ‖L x v‖ := by
    dsimp only [u]
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le)]
  have hzv : N z ≤ ‖L x u‖ := hzmin (show (x, u) ∈ W from ⟨hx, hu⟩)
  rw [hnorm, ← div_eq_inv_mul, le_div_iff₀ hvp] at hzv
  exact hzv

theorem exists_pChartFluxFactor_positive_bounds
    {K : Set Plane} (hK : IsCompact K) (hKn : K.Nonempty)
    {A : Plane → Mat₂} (hA : ContinuousOn A K) (hAp : ∀ x ∈ K, (A x).PosDef) :
    ∃ m M : ℝ, 0 < m ∧ 0 ≤ M ∧ ∀ x ∈ K,
      ‖pChartFluxFactor (A x)‖ ≤ M ∧
        ∀ v : Plane, m * ‖v‖ ≤ ‖pChartFluxFactor (A x) v‖ := by
  have hL : ContinuousOn (fun x => pChartFluxFactor (A x)) K :=
    cholesky₂_clm_continuousOn.comp hA (fun x hx => Or.inl (hAp x hx))
  refine exists_uniform_operator_bounds_of_injective hK hKn hL ?_
  intro x hx v hv
  have hp := (hAp x hx).dotProduct_mulVec_pos
    (x := WithLp.ofLp v) (fun h => hv (WithLp.ofLp_injective 2 h))
  rw [star_trivial, ← norm_cholesky₂_clm_sq (Or.inl (hAp x hx)) v] at hp
  exact norm_ne_zero_iff.mp (sq_pos_iff.mp hp)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_pChartFluxFactor_positive_bounds
