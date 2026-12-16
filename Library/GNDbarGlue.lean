import GNDbarCech
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Sheaf

/-!
# Gluing local data with holomorphic differences, allowing a pole at one point

Let `Z` be a compact connected Hausdorff Riemann surface and `p ∈ Z`. Suppose that every point
`x` carries an open neighbourhood `V x` and a function `g x : Z → ℂ`, such that every difference
`g y - g x` is holomorphic on `V x ∩ V y`. Then there are corrections `h x`, holomorphic on
`V x ∖ {p}`, with `g y - g x = h y - h x` on `(V x ∩ V y) ∖ {p}`
(`exists_holomorphic_correction`). Consequently the functions `g x - h x` agree on overlaps
outside `p` and glue to one function `u` on `Z` with `u - g x` holomorphic on `V x ∖ {p}`
(`exists_glue_off_point`).

This is the vanishing of `H¹(Z, 𝒪(N p))` for `N = 2 g` (degree `> 2 g - 2`,
`TauCeti.RiemannSurface.subsingleton_divisorCechCohomology_one_of_degree_gt`): the differences
form a holomorphic Čech cocycle on the point cover `V`, hence a cocycle of the divisor sheaf
`𝒪(N p)`, which is a coboundary on `V` (`GNDbar.exists_d₀₁_eq_of_subsingleton_cechCohomology`).
The coboundary's sections are holomorphic away from the support `{p}` of the divisor.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace Set Filter Topology
open TauCeti TauCeti.Topology TauCeti.Topology.CechOne TauCeti.RiemannSurface
open scoped Manifold ContDiff

namespace PLaplaceGenus.GNDbar

open TauCeti.AlgebraicGeometry (WeilDivisor)

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  [CompactSpace Z] [T2Space Z] [ConnectedSpace Z]

/-- **Holomorphic corrections with a pole allowed at `p`.** -/
theorem exists_holomorphic_correction (p : Z) (V : Z → Set Z) (hV : ∀ x, IsOpen (V x))
    (hxV : ∀ x, x ∈ V x) (g : Z → Z → ℂ)
    (hg : ∀ x y, ∀ z ∈ V x ∩ V y, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w => g y w - g x w) z) :
    ∃ h : Z → Z → ℂ, (∀ x, ∀ z ∈ V x, z ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (h x) z) ∧
      ∀ x y, ∀ z ∈ V x ∩ V y, z ≠ p → g y z - g x z = h y z - h x z := by
  classical
  -- the divisor `N p` with `N = 2 g`
  set N : ℤ := 2 * (analyticGenus Z : ℤ) with hN
  set D : WeilDivisor Z := Finsupp.single p N with hD
  have hdeg : 2 * (analyticGenus Z : ℤ) - 2 < WeilDivisor.degree D := by
    rw [hD]
    change _ < Finsupp.degree (Finsupp.single p N)
    rw [Finsupp.degree_single, hN]
    omega
  have hH := subsingleton_divisorCechCohomology_one_of_degree_gt hdeg
  have hD0 : (0 : WeilDivisor Z) ≤ D := fun z => by
    by_cases hz : z = p
    · subst hz; simp [hD, hN]
    · simp [hD, Ne.symm hz]
  have hDz : ∀ z, z ≠ p → D z = 0 := fun z hz => by
    simp [hD, Ne.symm hz]
  -- the point cover
  let W : PointOpenCover (TopCat.of Z) := ⟨fun x => ⟨V x, hV x⟩, hxV⟩
  -- the holomorphic difference cocycle, as sections of `𝒪_D`
  have hmem : ∀ i j, {y : ↥(W.opens i ⊓ W.opens j) | D y ≤ 0}.indicator
      (fun z => g j z - g i z) ∈ divisorSections D (W.opens i ⊓ W.opens j) := by
    intro i j
    refine indicator_mem_divisorSections hD0 ?_
    rw [mem_divisorSections_iff_contMDiff (fun _ _ => rfl)]
    intro z
    exact contMDiffAt_subtype_iff.2 (hg i j z.val z.property)
  let c : ∀ i j, (divisorSheaf D).obj.obj (op (W.opens i ⊓ W.opens j)) := fun i j =>
    (divisorSheafSectionsEquiv D _).symm ⟨_, hmem i j⟩
  have hcval : ∀ i j (z : ↥(W.opens i ⊓ W.opens j)),
      (divisorSheafSectionsEquiv D _ (c i j)).val z =
        {y : ↥(W.opens i ⊓ W.opens j) | D y ≤ 0}.indicator (fun z => g j z - g i z) z :=
    fun _ _ _ => rfl
  have hres : ∀ {U U' : Opens Z} (hle : U' ≤ U) (s : (divisorSheaf D).obj.obj (op U)) (z : U'),
      (divisorSheafSectionsEquiv D U' ((divisorSheaf D).obj.map (homOfLE hle).op s)).val z =
        (divisorSheafSectionsEquiv D U s).val ⟨z.val, hle z.property⟩ := fun _ _ _ => rfl
  have hc : c ∈ cocycles₁ (divisorSheaf D).obj W.opens := by
    rw [mem_cocycles₁_iff]
    intro i j k
    apply (divisorSheafSectionsEquiv D _).injective
    apply Subtype.ext
    funext z
    simp only [map_add, map_sub, map_zero, Submodule.coe_add, Submodule.coe_sub,
      Pi.add_apply, Pi.sub_apply, Submodule.coe_zero, Pi.zero_apply]
    simp only [hres, hcval]
    by_cases hz : D z.val ≤ 0
    · simp only [Set.indicator, Set.mem_ofPred_eq, hz, ite_true]
      ring
    · simp only [Set.indicator, Set.mem_ofPred_eq, hz, ite_false]
      ring
  obtain ⟨b, hb⟩ := exists_d₀₁_eq_of_subsingleton_cechCohomology (divisorSheaf D) hH W hc
  let bv : ∀ x, ↥(W.opens x) → ℂ := fun x => (divisorSheafSectionsEquiv D _ (b x)).val
  have hbv : ∀ x, bv x ∈ divisorSections D (W.opens x) := fun x =>
    (divisorSheafSectionsEquiv D _ (b x)).property
  refine ⟨fun x z => if hz : z ∈ V x then bv x ⟨z, hz⟩ else 0, ?_, ?_⟩
  · intro x z hz hzp
    obtain ⟨g', hg', he⟩ := hbv x ⟨z, hz⟩
    have hgz := (isDivisorSectionAt_iff_of_eq_zero (hDz z hzp)).1 hg'
    refine hgz.congr_of_eventuallyEq ?_
    have hnhds : (Subtype.val : ↥(W.opens x) → Z) '' {w | bv x w = g' w.val} ∈ 𝓝 z := by
      have := (W.opens x).isOpenEmbedding'.map_nhds_eq ⟨z, hz⟩
      rw [← this]
      exact image_mem_map he
    filter_upwards [hnhds, (hV x).mem_nhds hz] with w hw hwV
    obtain ⟨w', hw', rfl⟩ := hw
    show (if hz : (w' : Z) ∈ V x then bv x ⟨w', hz⟩ else 0) = g' w'
    simp only [show (w' : Z) ∈ V x from w'.property, ↓reduceDIte]
    exact hw'
  · intro x y z hz hzp
    have := congrArg (fun s => (divisorSheafSectionsEquiv D _ s).val ⟨z, hz⟩)
      (congrFun (congrFun hb x) y)
    simp only [d₀₁_apply, map_sub, Submodule.coe_sub, Pi.sub_apply, hres, hcval] at this
    show _ = (if hz : z ∈ V y then bv y ⟨z, hz⟩ else 0) - (if hz : z ∈ V x then bv x ⟨z, hz⟩ else 0)
    simp only [show z ∈ V x from hz.1, show z ∈ V y from hz.2, ↓reduceDIte]
    rw [Set.indicator_of_mem (show (⟨z, hz⟩ : ↥(W.opens x ⊓ W.opens y)) ∈
      {y : ↥(W.opens x ⊓ W.opens y) | D y ≤ 0} from (hDz z hzp).le)] at this
    exact this.symm

/-- **Gluing off one point.** If every difference `g y - g x` is holomorphic on `V x ∩ V y`, some
`u : Z → ℂ` has `u - g x` holomorphic on `V x ∖ {p}` for every `x`. -/
theorem exists_glue_off_point (p : Z) (V : Z → Set Z) (hV : ∀ x, IsOpen (V x))
    (hxV : ∀ x, x ∈ V x) (g : Z → Z → ℂ)
    (hg : ∀ x y, ∀ z ∈ V x ∩ V y, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w => g y w - g x w) z) :
    ∃ u : Z → ℂ, ∀ x, ∀ z ∈ V x, z ≠ p →
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w => u w - g x w) z := by
  obtain ⟨h, hh, hgh⟩ := exists_holomorphic_correction p V hV hxV g hg
  refine ⟨fun w => g w w - h w w, fun x z hz hzp => ?_⟩
  have hev : (fun w => g w w - h w w - g x w) =ᶠ[𝓝 z] fun w => -h x w := by
    filter_upwards [(hV x).mem_nhds hz, isOpen_compl_singleton.mem_nhds hzp] with w hwx hwp
    have := hgh x w w ⟨hwx, hxV w⟩ hwp
    linear_combination this
  exact (hh x z hz hzp).neg.congr_of_eventuallyEq hev

end PLaplaceGenus.GNDbar

#print axioms PLaplaceGenus.GNDbar.exists_holomorphic_correction
#print axioms PLaplaceGenus.GNDbar.exists_glue_off_point
