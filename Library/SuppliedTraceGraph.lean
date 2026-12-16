import CoerciveTraceProjection

open Set
open scoped InnerProductSpace NNReal

noncomputable section

namespace PLaplaceGenus

/-- The minimum of the graph energy is quadratic on a finite-dimensional
family of supplied admissible lifts. Only the traces of the lifts are used. -/
theorem exists_supplied_trace_quadraticProjection
    {V X Y H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : Submodule ℝ (V × H)) (hΓ : IsClosed (Γ : Set (V × H)))
    (T : V →L[ℝ] Y) (L : X →L[ℝ] V)
    (hL : ∀ k, ∃ y, (L k, y) ∈ Γ)
    (C : ℝ≥0) (hC : ∀ z : Γ, T z.val.1 = 0 → ‖z.val.1‖ ≤ (C : ℝ) * ‖z.val.2‖) :
    ∃ (q : QuadraticForm ℝ X) (M : X →L[ℝ] Γ),
      (∀ k, T (M k).val.1 = T (L k) ∧ q k = ‖(M k).val.2‖ ^ 2) ∧
      ∀ k (z : Γ), T z.val.1 = T (L k) →
        q k ≤ ‖z.val.2‖ ^ 2 ∧ ⟪(M k).val.2, z.val.2⟫_ℝ = q k ∧
          (‖z.val.2‖ ^ 2 = q k ↔ z = M k) := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let fst := ContinuousLinearMap.fst ℝ X V
  let snd := ContinuousLinearMap.snd ℝ X V
  let F := ContinuousLinearMap.fst ℝ (X × V) H
  let A := (snd.comp F).prod (ContinuousLinearMap.snd ℝ (X × V) H)
  let B := (T.comp snd - (T.comp L).comp fst).comp F
  let Γ' : Submodule ℝ ((X × V) × H) := Γ.comap A.toLinearMap ⊓ B.ker
  have hmem (z : (X × V) × H) :
      z ∈ Γ' ↔ (z.1.2, z.2) ∈ Γ ∧ T z.1.2 = T (L z.1.1) := by
    simp [Γ', A, B, F, fst, snd, sub_eq_zero]
  have hΓ' : IsClosed (Γ' : Set ((X × V) × H)) := by
    have h := (hΓ.preimage A.continuous).inter B.isClosed_ker
    convert h using 1
    ext z
    rfl
  let P : Γ' →L[ℝ] Γ := (A.comp Γ'.subtypeL).codRestrict Γ
    (fun z => (hmem z.val).mp z.property |>.1)
  have hsurj : Function.Surjective (fun z : Γ' => fst z.val.1) := by
    intro k
    obtain ⟨y, hy⟩ := hL k
    exact ⟨⟨((k, L k), y), (hmem _).mpr ⟨hy, rfl⟩⟩, rfl⟩
  have hc (z : Γ') (hz : fst z.val.1 = 0) :
      ‖z.val.1‖ ≤ (C : ℝ) * ‖z.val.2‖ := by
    have hT : T (P z).val.1 = 0 := by
      change T z.val.1.2 = 0
      rw [(hmem z.val).mp z.property |>.2, show z.val.1.1 = 0 from hz, map_zero, map_zero]
    change z.val.1.1 = 0 at hz
    rw [Prod.norm_def, hz, norm_zero, max_eq_right (norm_nonneg _)]
    exact hC (P z) hT
  obtain ⟨q, M, hM, hmin, hpair, huniq⟩ :=
    exists_closedGraph_quadraticTraceProjection Γ' hΓ' fst hsurj C hc
  refine ⟨q, P.comp M, ?_, ?_⟩
  · intro k
    have hk := (hmem _).mp (M k).property |>.2
    change T (M k).val.1.2 = T (L k) ∧ q k = ‖(M k).val.2‖ ^ 2
    rw [show (M k).val.1.1 = k from (hM k).1] at hk
    exact ⟨hk, (hM k).2⟩
  · intro k z hz
    let z' : Γ' := ⟨((k, z.val.1), z.val.2), (hmem _).mpr ⟨z.property, hz⟩⟩
    refine ⟨hmin z', hpair z', ?_⟩
    constructor
    · intro heq
      have h := (huniq z').mp heq
      exact congrArg P h
    · intro heq
      have h := congrArg (fun z : Γ => ‖z.val.2‖ ^ 2) heq
      exact h.trans (hM k).2.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_supplied_trace_quadraticProjection
