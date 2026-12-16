import GNIntegrateRunge

/-!
# Elementary structural facts about the Runge premise `RungeOn`

* `isHolomorphicFun_const`: constant functions are holomorphic.
* `holRestrict_eq_top_of_subsingleton`, `rungeOn_of_subsingleton`: on a compact set with at most
  one point every continuous function is a restricted constant, so `RungeOn` holds.
* `rungeOn_empty`, `rungeOn_singleton`.
* `rungeOn_mono` (with `[T2Space X]`): `RungeOn` passes to compact subsets (Tietze extension).
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  {Jf : X → EM →L[ℝ] EM}

omit [IsManifold I₂ ∞ X] in
theorem isHolomorphicFun_const (c : ℂ) : IsHolomorphicFun Jf (fun _ : X => c) := by
  refine ⟨contMDiff_const, fun q v => ?_⟩
  have e (w : EM) : cDeriv (I := I₂) (fun _ : X => c) q w = 0 := by
    rw [cDeriv, mfderiv_const]
    rfl
  rw [e, e, mul_zero]

omit [IsManifold I₂ ∞ X] in
theorem holRestrict_eq_top_of_subsingleton (K : Set X) [CompactSpace K] [Subsingleton K] :
    holRestrict Jf K = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  by_cases hK : Nonempty K
  · obtain ⟨k₀⟩ := hK
    exact ⟨fun _ => f k₀, isHolomorphicFun_const _, fun k => by rw [Subsingleton.elim k k₀]⟩
  · exact ⟨0, isHolomorphicFun_zero, fun k => (hK ⟨k⟩).elim⟩

omit [IsManifold I₂ ∞ X] in
theorem rungeOn_of_subsingleton (K : Set X) [CompactSpace K] [Subsingleton K] :
    RungeOn Jf K := by
  rw [RungeOn, holRestrict_eq_top_of_subsingleton]
  exact dense_univ

omit [IsManifold I₂ ∞ X] in
theorem rungeOn_empty [CompactSpace (∅ : Set X)] : RungeOn Jf (∅ : Set X) :=
  rungeOn_of_subsingleton _

omit [IsManifold I₂ ∞ X] in
theorem rungeOn_singleton (p : X) [CompactSpace ({p} : Set X)] : RungeOn Jf ({p} : Set X) :=
  rungeOn_of_subsingleton _

omit [IsManifold I₂ ∞ X] in
/-- **Antitonicity.** On a Hausdorff surface, `RungeOn` passes from a compact set to any compact
subset: restriction `C(K, ℂ) → C(K', ℂ)` is continuous and (Tietze) surjective, and carries
restricted holomorphic functions to restricted holomorphic functions. -/
theorem rungeOn_mono [T2Space X] {K K' : Set X} [CompactSpace K] [CompactSpace K']
    (hKK' : K' ⊆ K) (hR : RungeOn Jf K) : RungeOn Jf K' := by
  let i : C(K', K) := ⟨Set.inclusion hKK', continuous_inclusion hKK'⟩
  have hi : Topology.IsClosedEmbedding i :=
    i.continuous.isClosedEmbedding (Set.inclusion_injective hKK')
  let r : C(C(K, ℂ), C(K', ℂ)) := ContinuousMap.compRightContinuousMap ℂ i
  have hsurj : Function.Surjective r := fun f => by
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension hi f
    exact ⟨g, hg⟩
  have hD : Dense (r '' (holRestrict Jf K : Set C(K, ℂ))) :=
    hsurj.denseRange.dense_image r.continuous hR
  refine hD.mono ?_
  rintro _ ⟨f, ⟨h, hh, hf⟩, rfl⟩
  exact ⟨h, hh, fun k => hf (i k)⟩

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.isHolomorphicFun_const
#print axioms PLaplaceGenus.GNIntegrate.rungeOn_of_subsingleton
#print axioms PLaplaceGenus.GNIntegrate.rungeOn_empty
#print axioms PLaplaceGenus.GNIntegrate.rungeOn_singleton
#print axioms PLaplaceGenus.GNIntegrate.rungeOn_mono
