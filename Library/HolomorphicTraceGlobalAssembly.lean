import HolomorphicTraceGlobalPhase

/-!
# B5a from Lemma 7 for surface 2 alone: the germ is an oscillating phase on the push-in surface

`PushInGermPhasePremise` (`HolomorphicTraceGlobalRealization`) is proved here:

* `V₀` is the connected component of `V` containing `toY M`, and `X` a compact neighbourhood of
  `toY M` inside `V₀` (`exists_compact_between`);
* `Xᶜ ≠ ∅`: the push-in surface is not compact (it is an open subset of `M°` and `∂M ≠ ∅`);
* by the identity theorem on `V₀` (`not_eventually_eq_of_preconnected`), `f` is nowhere locally
  constant on `V₀`, since `f ∘ toY` is nonconstant on `∂M`;
* small isothermal charts (`ConformalOpen.exists_chart_source_subset`) give a finite chart cover of
  `X` with sources in `V₀` (`exists_covers_source_subset`), on which `f` is an oscillating phase
  (`isOscillatingPhase_of_source_subset`: holomorphic in the charts, critical sets countable).

* `pushInGermPhasePremise` : **`PushInGermPhasePremise`, proved.**
* `globalFirstCGOPremisePushIn_proved` : **`GlobalFirstCGOPremisePushIn`, proved.**
* `conformalRecoveryPremiseDN_of_secondLemma7` : **B5a from `SecondLemma7ChartPremise`** and a
  root chart on the boundary.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function TopologicalSpace Complex
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι]

open SurfacePushIn in
/-- **`PushInGermPhasePremise`, proved.** -/
theorem pushInGermPhasePremise [CompactSpace M] [ConnectedSpace M] : PushInGermPhasePremise c := by
  intro hA hbd C₁ h₁ ψ hψ hinj hint hbij hor hemb hrep U hU Q hQ hconn f V hVo hMV hfV hnc
  have := U.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace (ConformalOpen hA Q) := inferInstanceAs (LocallyCompactSpace U)
  have : LocallyConnectedSpace (ConformalOpen hA Q) := ChartedSpace.locallyConnectedSpace ℂ _
  obtain ⟨b, hb⟩ := hbd
  have hcY : Continuous (toY hA hU (Q := Q)) := continuous_toY hA hψ hU
  -- the connected component of `V` containing `toY M`
  set V₀ := connectedComponentIn V (toY hA hU b) with hV₀def
  have hV₀o : IsOpen V₀ := hVo.connectedComponentIn
  have hV₀c : IsPreconnected V₀ := isPreconnected_connectedComponentIn
  have hMV₀ : range (toY hA hU) ⊆ V₀ :=
    (isPreconnected_range hcY).subset_connectedComponentIn (mem_range_self b) hMV
  have hV₀V : V₀ ⊆ V := connectedComponentIn_subset _ _
  have hfV₀ : ∀ y ∈ V₀, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y := fun y hy => hfV y (hV₀V hy)
  -- `f` is nowhere locally constant on `V₀`
  obtain ⟨b₁, -, b₂, -, hne⟩ := hnc
  have hloc := not_eventually_eq_of_preconnected hV₀o hV₀c hfV₀
    ⟨_, hMV₀ (mem_range_self b₁), _, hMV₀ (mem_range_self b₂), hne⟩
  -- a compact neighbourhood of `toY M` in `V₀`
  obtain ⟨X, hX, hMX, hXV⟩ := exists_compact_between (isCompact_range hcY) hV₀o hMV₀
  -- the push-in surface is not compact
  have hXc : (Xᶜ).Nonempty := by
    by_contra hXe
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hXe
    have hK : IsCompact (ConformalOpen.val '' (univ : Set (ConformalOpen hA Q))) :=
      (hXe ▸ hX).image (ConformalOpen.isOpenEmbedding_val (hA := hA) (N := Q)).continuous
    have hKU : ConformalOpen.val '' (univ : Set (ConformalOpen hA Q)) = (U : Set M) := by
      ext x
      exact ⟨by rintro ⟨y, -, rfl⟩; exact y.val_mem,
        fun hx => ⟨ConformalOpen.mk x hx, mem_univ _, rfl⟩⟩
    rw [hKU] at hK
    have hclo : IsClopen (U : Set M) := ⟨hK.isClosed, U.isOpen⟩
    have huniv := hclo.eq_univ ⟨ψ b, hU (mem_range_self b)⟩
    have hbI : b ∈ (𝓡∂ 2).interior M := Q.subset_interior (huniv ▸ mem_univ b)
    exact (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := M)).ne_of_mem hbI hb rfl
  -- a chart cover of `X` with sources in `V₀`
  obtain ⟨ι', hι', F, hF, hsrc⟩ := exists_covers_source_subset
    (fun y hy => ConformalOpen.exists_chart_source_subset hA Q y (hV₀o.mem_nhds hy)) hX hXV
  exact ⟨ι', hι', F, X, hX, hF, hXc, fun x => hMX (mem_range_self x), f,
    isOscillatingPhase_of_source_subset hsrc hfV₀ hloc, fun _ => rfl⟩

/-- **`GlobalFirstCGOPremisePushIn`, proved**: for the push-in realization chosen by the B5a
chain, ONE global CGO family of surface 1 (Lemma 6 with the germ as phase) read at every face
point, for every germ with nonconstant trace. -/
theorem globalFirstCGOPremisePushIn_proved [CompactSpace M] [ConnectedSpace M] :
    GlobalFirstCGOPremisePushIn c :=
  globalFirstCGOPremisePushIn_of_setting
    (globalFirstPushInSettingPremise_of_phase
      (globalFirstPushInPhasePremise_of_germ pushInGermPhasePremise))

/-- **B5a from Lemma 7 for surface 2** (`SecondLemma7ChartPremise`) and a root chart on the
boundary: the surface-1 CGO side is proved. -/
theorem conformalRecoveryPremiseDN_of_secondLemma7 [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (hL7 : SecondLemma7ChartPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_pushInCGO hc horient root hroot globalFirstCGOPremisePushIn_proved
    hL7

end PLaplaceGenus

#print axioms PLaplaceGenus.pushInGermPhasePremise
#print axioms PLaplaceGenus.globalFirstCGOPremisePushIn_proved
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_secondLemma7
