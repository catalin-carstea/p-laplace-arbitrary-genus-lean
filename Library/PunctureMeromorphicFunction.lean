import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.Basic
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Meromorphic

noncomputable section

open CategoryTheory Opposite Set TopologicalSpace OnePoint
open scoped Manifold

namespace PLaplaceGenus

open TauCeti.RiemannSurface TauCeti.AlgebraicGeometry

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

private abbrev sections (D : WeilDivisor X) :=
  (divisorSheaf D).obj.obj (op ⊤)

/-- Finite degree-one analytic cohomology and the point-twist exact
sequence give a meromorphic function with its only pole at the chosen point. -/
theorem exists_meromorphic_unique_pole_of_finiteCohomology
    [FiniteDimensional ℂ (divisorCechCohomology (0 : WeilDivisor X) 1)] (x : X) :
    ∃ f : MeromorphicFunction X, ∀ y, f y = ∞ ↔ y = x := by
  classical
  let D (n : ℕ) : WeilDivisor X := n • WeilDivisor.ofPoint x
  have hDs (n : ℕ) : D (n+1) = D n + WeilDivisor.ofPoint x := by
    simp only [D, add_nsmul, one_nsmul]
  have hfin (n : ℕ) : FiniteDimensional ℂ (divisorCechCohomology (D n) 1) := by
    induction n with
    | zero =>
      show FiniteDimensional ℂ (divisorCechCohomology ((0 : ℕ) • WeilDivisor.ofPoint x) 1)
      rw [zero_nsmul]
      infer_instance
    | succ n ih =>
      rw [hDs]
      exact (finiteDimensional_divisorCechCohomology_one_add_point_iff (D n) x).mpr ih
  have heuler (n : ℕ) :
      (Module.finrank ℂ (sections (D n)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology (D n) 1) =
      (Module.finrank ℂ (sections (D 0)) : ℤ) -
        Module.finrank ℂ (divisorCechCohomology (D 0) 1) + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      let _ := hfin n
      rw [hDs, finrank_pointTwist_euler_characteristic (D n) x, ih]
      push_cast
      ring
  let n := Module.finrank ℂ (divisorCechCohomology (D 0) 1) + 2
  have hn : 1 < Module.finrank ℂ (sections (D n)) := by
    have h := heuler n
    dsimp only [n] at h ⊢
    omega
  have hn' : 1 < Module.finrank ℂ (divisorSections (D n) ⊤) := by
    rw [← (divisorSheafSectionsEquiv (D n) ⊤).finrank_eq]
    exact hn
  obtain ⟨s,hs⟩ := divisorSections.exists_toMeromorphic_notMem_range_algebraMap (D n) hn'
  let f := divisorSections.toMeromorphic (D n) s
  have hOff (y : X) (hy : y ≠ x) : f y ≠ ∞ := by
    apply MeromorphicFunction.order_nonneg_iff.mp
    have hd : D n y = 0 := by
      change (n • WeilDivisor.ofPoint x : WeilDivisor X) y = 0
      simp only [Finsupp.smul_apply]
      exact mul_eq_zero_of_right _ (WeilDivisor.coeff_ofPoint_of_ne hy)
    have hh := divisorSections.neg_le_order_toMeromorphic s y
    simpa only [hd,neg_zero,Int.cast_zero,WithTop.coe_zero] using hh
  let F := FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable
    (f.exists_apply_ne_of_notMem_range_algebraMap hs)
  obtain ⟨y,hy⟩ := F.surjective ∞
  change f y = ∞ at hy
  have he : y = x := Classical.byContradiction fun h => hOff y h hy
  exact ⟨f,fun z => ⟨fun hz => Classical.byContradiction fun h => hOff z h hz,
    fun hz => hz.symm ▸ (he ▸ hy)⟩⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_meromorphic_unique_pole_of_finiteCohomology
