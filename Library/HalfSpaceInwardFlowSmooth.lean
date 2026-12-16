import HalfSpaceInwardLocalFlow
import HalfSpaceFixedExtension
import TauCeti.Analysis.ODE.InitialCondition

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [HasContDiffBump (ℝ × E)]

/-- The same one-sided flow representative is jointly smooth on a fixed
rectangle, including points at strictly positive times. -/
theorem exists_halfSpaceInwardLocalFlow_smooth_withAmbientC1 (v : ℝ × E → ℝ × E)
    {U : Set (ℝ × E)} (hU : IsOpen U) {p : E} (hp : (0, p) ∈ U)
    (hv : ContDiffOn ℝ ∞ v (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U))
    (hin : 0 < (v (0, p)).1) :
    ∃ Φ : (ℝ × E) → ℝ → ℝ × E,
      ContDiffAt ℝ 1 (fun q : (ℝ × E) × ℝ ↦ Φ q.1 q.2) ((0, p), 0) ∧
      (∀ z, Φ z 0 = z) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ Φ q.1 q.2)
          ((TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ ball (0, p) δ) ×ˢ Ico 0 δ) ∧
        ∀ z ∈ ball (0, p) δ, 0 ≤ z.1 →
          ∀ t ∈ Ico 0 δ, Φ z t ∈ TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U ∧
            HasDerivAt (Φ z) (v (Φ z t)) t := by
  let a : ℝ × E := (0, p)
  obtain ⟨r, hr, hrU, hExt⟩ := exists_halfSpaceFixedExtension v hU hp hv
  obtain ⟨Φ, hΦC, hΦ0, δ, hδ, hΦ⟩ :=
    exists_halfSpaceInwardLocalFlow_finite 0 v isOpen_ball (mem_ball_self hr)
      ((hv.mono (inter_subset_inter_right _ hrU)).of_le (by simp)) hin
  refine ⟨Φ, by simpa using hΦC, hΦ0, δ, hδ, ?_, ?_⟩
  · intro q hq
    refine contDiffWithinAt_infty.mpr fun k ↦ ?_
    obtain ⟨g, K, hK, hg, heq⟩ := hExt k
    have hg' : ContDiff ℝ ((k : ℕ∞) + 1) g := by exact_mod_cast hg
    have hSmooth := ODE.contDiff_globalSolution g hK hg'
    have hAgree : EqOn (fun q : (ℝ × E) × ℝ ↦ Φ q.1 q.2)
        (fun q ↦ ODE.globalSolution g hK q.1 q.2)
        ((TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ ball a δ) ×ˢ Ico 0 δ) := by
      rintro ⟨z, t⟩ ⟨⟨hz0, hz⟩, ht⟩
      have hderiv (s : ℝ) (hs : s ∈ Icc 0 t) :
          HasDerivAt (Φ z) (g (Φ z s)) s := by
        obtain ⟨hm, hd⟩ := hΦ z hz (TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hz0) s
          ⟨hs.1, hs.2.trans_lt ht.2⟩
        rwa [heq hm]
      exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ g) (s := fun _ ↦ univ) (K := K)
        (fun _ _ ↦ hK.lipschitzOnWith)
        (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
        (fun _ _ ↦ mem_univ _)
        (fun s _ ↦ (ODE.hasDerivAt_globalSolution g hK z s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (ODE.hasDerivAt_globalSolution g hK z s).hasDerivWithinAt)
        (fun _ _ ↦ mem_univ _)
        ((hΦ0 z).trans (ODE.globalSolution_zero g hK z).symm) ⟨ht.1, le_rfl⟩
    exact ((hSmooth.of_le (by exact_mod_cast le_self_add)).contDiffOn.congr hAgree) q hq
  · intro z hz hz0 t ht
    obtain ⟨⟨hupper, hr'⟩, hderiv⟩ := hΦ z hz hz0 t ht
    exact ⟨⟨hupper, hrU hr'⟩, hderiv⟩

/-- The same one-sided flow representative is jointly smooth on a fixed
rectangle, including points at strictly positive times. -/
theorem exists_halfSpaceInwardLocalFlow_smooth (v : ℝ × E → ℝ × E)
    {U : Set (ℝ × E)} (hU : IsOpen U) {p : E} (hp : (0, p) ∈ U)
    (hv : ContDiffOn ℝ ∞ v (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U))
    (hin : 0 < (v (0, p)).1) :
    ∃ Φ : (ℝ × E) → ℝ → ℝ × E,
      (∀ z, Φ z 0 = z) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ContDiffOn ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ Φ q.1 q.2)
          ((TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ ball (0, p) δ) ×ˢ Ico 0 δ) ∧
        ∀ z ∈ ball (0, p) δ, 0 ≤ z.1 →
          ∀ t ∈ Ico 0 δ, Φ z t ∈ TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U ∧
            HasDerivAt (Φ z) (v (Φ z t)) t := by
  obtain ⟨Φ, -, hΦ⟩ := exists_halfSpaceInwardLocalFlow_smooth_withAmbientC1 v hU hp hv hin
  exact ⟨Φ, hΦ⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpaceInwardLocalFlow_smooth

#print axioms PLaplaceGenus.exists_halfSpaceInwardLocalFlow_smooth_withAmbientC1
