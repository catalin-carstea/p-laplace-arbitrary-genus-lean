import SurfaceHolderSmoothApproximation

noncomputable section

open Set Finset TauCeti
open scoped NNReal ContDiff Manifold BoundedContinuousFunction

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M} {α : ℝ≥0}

/-- Smooth compatible approximations have bounded full Hölder norms and
converge uniformly on every closed chart core. -/
theorem exists_bounded_smooth_surfaceHolder_approximation
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hα : 0 < α) (hα₁ : α ≤ 1) (F : SurfaceHolder c α) :
    ∃ B : ℝ≥0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∃ (Q : SurfaceHolder c α) (g : M → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g ∧ ‖Q‖ ≤ (B : ℝ) ∧
        (∀ i (x : (c i).coordinateClosure), Q.val i x = g ((c i).coordinates.symm x)) ∧
        ∀ i (x : (c i).coordinateClosure), dist (Q.val i x) (F.val i x) ≤ ε / 2 := by
  classical
  obtain ⟨K, hK⟩ := exists_surfaceHolder_smoothApproximation hc hcover ρ hρ
    (by exact_mod_cast hα) (by exact_mod_cast hα₁) F
  let B : ℝ≥0 := 1 + ‖F‖₊ + ∑ i, K i
  refine ⟨B, fun {ε} hε hε₁ => ?_⟩
  obtain ⟨g, hg, hgK, hgF⟩ := hK hε
  let H (i : ι) : (c i).coordinateClosure →ᵇ ℝ := by
    let : CompactSpace (c i).coordinateClosure :=
      isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
    exact BoundedContinuousFunction.mkOfCompact
      ⟨fun q => g ((c i).coordinates.symm q),
        hg.continuous.comp ((c i).chart.continuousOn_extend_symm.mono
          (c i).coordinateClosure_subset_extendedTarget).domRestrict⟩
  have hH (i : ι) : HolderWith (K i) α (H i) :=
    fun x y => hgK i x x.property y y.property
  let J (i : ι) : HolderSpace α (c i).coordinateClosure ℝ :=
    HolderSpace.ofBoundedContinuousFunction (H i) ⟨K i, hH i⟩
  let Q : SurfaceHolder c α := ⟨J, mem_compatibleChartHolder_iff.mpr
    fun i j x y hxy => congrArg g hxy⟩
  have hq (i : ι) (x : (c i).coordinateClosure) :
      dist (Q.val i x) (F.val i x) ≤ ε / 2 := by
    change dist (g ((c i).coordinates.symm x)) (F.val i x) ≤ _
    rw [← surfaceHolderValue_apply_coordinates c hcover F i x]
    exact hgF _
  refine ⟨Q, g, hg, ?_, fun _ _ => rfl, hq⟩
  change ‖J‖ ≤ (B : ℝ)
  apply (pi_norm_le_iff_of_nonneg B.coe_nonneg).mpr
  intro i
  have hJi (x : (c i).coordinateClosure) : ‖J i x‖ ≤ 1 + ‖F‖ := by
    calc
      ‖J i x‖ ≤ dist (J i x) (F.val i x) + ‖F.val i x‖ := by
        rw [dist_eq_norm]
        calc
          _ = ‖J i x - F.val i x + F.val i x‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      _ ≤ ε / 2 + ‖F‖ :=
        add_le_add (hq i x) (((F.val i).norm_apply_le x).trans (norm_le_pi_norm F.val i))
      _ ≤ 1 + ‖F‖ := by linarith
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (by positivity) hJi (hH i)).trans ?_
  have hs : K i ≤ ∑ j, K j := single_le_sum (fun j _ => (show (0 : ℝ≥0) ≤ K j from bot_le)) (mem_univ i)
  have hs' : (K i : ℝ) ≤ ∑ j, (K j : ℝ) := by exact_mod_cast hs
  simp only [B, NNReal.coe_add, NNReal.coe_one, coe_nnNorm, NNReal.coe_sum]
  linarith

#print axioms exists_bounded_smooth_surfaceHolder_approximation

end PLaplaceGenus.DirichletHolder
