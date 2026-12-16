import StandardBoundaryCircle
noncomputable section
open Set
namespace PLaplaceGenus

/-- A disjoint cover by parametrized circles gives the punctured interval
cover, injectivity and closed endpoints required by boundary integration. -/
theorem boundaryCircleCover_of_components
    {κ N : Type*} [Fintype κ]
    (e : κ → Circle → N) (hinj : ∀ i, Function.Injective (e i))
    (hdis : Pairwise (fun i j => Disjoint (Set.range (e i)) (Set.range (e j))))
    (hcover : (⋃ i, Set.range (e i)) = Set.univ) :
    let Q : κ → ℝ → N := fun i t => e i (standardBoundaryCircle t)
    let Z : Set N := Set.range (fun i => e i 1)
    Z.Finite ∧ (⋃ i, Q i '' Ioo (0 : ℝ) 1) = Zᶜ ∧
      Pairwise (fun i j => Disjoint (Q i '' Ioo (0 : ℝ) 1) (Q j '' Ioo (0 : ℝ) 1)) ∧
      (∀ i, InjOn (Q i) (Ioo (0 : ℝ) 1)) ∧ (∀ i, Q i 0 = Q i 1) := by
  classical
  dsimp only
  refine ⟨Set.finite_range _, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro hx hZ
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := hZ
      by_cases hij : i = j
      · subst j
        have hc : standardBoundaryCircle t = 1 := hinj i hj.symm
        have hm : standardBoundaryCircle t ∈ ({1} : Set Circle)ᶜ := by
          rw [← standardBoundaryCircle_image]
          exact ⟨t, ht, rfl⟩
        exact hm (by simpa using hc)
      · exact (Set.disjoint_left.mp (hdis hij)) ⟨standardBoundaryCircle t, rfl⟩ ⟨1, hj⟩
    · intro hx
      have hu : x ∈ ⋃ i, Set.range (e i) := by rw [hcover]; trivial
      obtain ⟨i, z, rfl⟩ := mem_iUnion.mp hu
      have hz : z ≠ 1 := by
        intro h
        apply hx
        exact ⟨i, by simp [h]⟩
      have hz' : z ∈ standardBoundaryCircle '' Ioo 0 1 := by
        rw [standardBoundaryCircle_image]
        simpa using hz
      obtain ⟨t, ht, htval⟩ := hz'
      exact mem_iUnion.mpr ⟨i, t, ht, congrArg (e i) htval⟩
  · intro i j hij
    apply (hdis hij).mono
    · rintro x ⟨t, ht, rfl⟩
      exact ⟨standardBoundaryCircle t, rfl⟩
    · rintro x ⟨t, ht, rfl⟩
      exact ⟨standardBoundaryCircle t, rfl⟩
  · intro i x hx y hy hxy
    exact standardBoundaryCircle_injOn hx hy (hinj i hxy)
  · intro i
    exact congrArg (e i) standardBoundaryCircle_endpoints

#print axioms boundaryCircleCover_of_components
end PLaplaceGenus
