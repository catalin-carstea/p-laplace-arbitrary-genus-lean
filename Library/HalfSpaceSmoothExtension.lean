import HalfSpaceNormalFlatness
import ParametricBorel

noncomputable section

open Set Filter Function Topology
open scoped ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.HalfSpaceExtension

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A smooth one-sided function with compact tangential support has one
smooth two-sided extension. The extension is exact on the whole upper
half-space. -/
theorem exists_smoothExtension_halfSpace_of_tangentialSupport
    (f : ℝ × E → V)
    (hf : ContDiffOn ℝ ∞ f (upperHalfSpace E))
    {K : Set E} (hK : IsCompact K)
    (hsupp : ∀ x ∉ K, ∀ t ∈ Ici (0 : ℝ), f (t, x) = 0) :
    ∃ g : ℝ × E → V, ContDiff ℝ ∞ g ∧ EqOn g f (upperHalfSpace E) := by
  classical
  let A (m : ℕ) (x : E) := normalTower m f (0, x)
  have hA : ∀ m, ContDiff ℝ ∞ (A m) := normalTower_boundary_smooth hf
  have hcA (m : ℕ) : HasCompactSupport (A m) := by
    change IsCompact (closure (Function.support (A m)))
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    apply hx
    change normalTower m f (0, x) = 0
    rw [normalTower_eq_iteratedDerivWithin hf m x (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)]
    have heq : EqOn (fun t ↦ f (t, x)) (0 : ℝ → V) (Ici 0) := hsupp x hxK
    rw [iteratedDerivWithin_congr heq (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)]
    simp
  obtain ⟨b, hb, hbjet⟩ := exists_parametricEndpointJets A hA hcA
  let u := f - b
  have hu : ContDiffOn ℝ ∞ u (upperHalfSpace E) := hf.sub hb.contDiffOn
  have hflat (m : ℕ) (x : E) : normalTower m u (0, x) = 0 := by
    have hfs : ContDiffOn ℝ ∞ (fun t ↦ f (t, x)) (Ici (0 : ℝ)) :=
      hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ ht ↦ mem_upperHalfSpace.mpr ht)
    have hbs : ContDiff ℝ ∞ (fun t ↦ b (t, x)) := hb.comp (contDiff_id.prodMk contDiff_const)
    have ht : (0 : ℝ) ∈ Ici (0 : ℝ) := by exact mem_Ici.mpr le_rfl
    rw [normalTower_eq_iteratedDerivWithin hu m x ht]
    change iteratedDerivWithin m ((fun t ↦ f (t, x)) - (fun t ↦ b (t, x))) (Ici 0) 0 = 0
    rw [iteratedDerivWithin_sub ht (uniqueDiffOn_Ici 0)
      ((hfs 0 ht).of_le (by simp)) (hbs.contDiffWithinAt.of_le (by simp)),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
        (hbs.contDiffAt.of_le (by simp)) ht,
      hbjet m x, ← normalTower_eq_iteratedDerivWithin hf m x ht]
    exact sub_self _
  let w := (upperHalfSpace E).piecewise u (0 : ℝ × E → V)
  have hw : ContDiff ℝ ∞ w := by
    have hp := hu.ftaylorSeriesWithin uniqueDiffOn_upperHalfSpace
    have hg : ContDiffOn ℝ ∞ (0 : ℝ × E → V) (lowerHalfSpace E) := contDiffOn_const
    have hq := hg.ftaylorSeriesWithin uniqueDiffOn_lowerHalfSpace
    refine HasFTaylorSeriesUpToOn.contDiff_piecewise (k := ⊤) hp hq
      isClosed_upperHalfSpace isClosed_lowerHalfSpace upperHalfSpace_union_lowerHalfSpace ?_
    rintro ⟨t, x⟩ h m _
    have ht : t = 0 := le_antisymm (mem_lowerHalfSpace.mp h.2) (mem_upperHalfSpace.mp h.1)
    subst t
    change iteratedFDerivWithin ℝ m u (upperHalfSpace E) (0, x) =
      iteratedFDerivWithin ℝ m (0 : ℝ × E → V) (lowerHalfSpace E) (0, x)
    rw [iteratedFDerivWithin_eq_zero_of_normalFlat m hu hflat x]
    rcases eq_or_ne m 0 with hm | hm
    · subst m
      ext z
      simp only [iteratedFDerivWithin_zero_apply, zero_apply, Pi.zero_apply]
    · symm
      exact congrFun (iteratedFDerivWithin_const_of_ne (𝕜 := ℝ) hm (0 : V) (lowerHalfSpace E)) (0, x)
  refine ⟨b + w, hb.add hw, ?_⟩
  intro p hp
  simp [w, hp, u]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_smoothExtension_halfSpace_of_tangentialSupport
