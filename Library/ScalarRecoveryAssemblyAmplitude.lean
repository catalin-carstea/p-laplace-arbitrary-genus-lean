import ScalarRecoveryAssemblyData
import FiberDiskAmplitude
import EnlargedRealization
import PhaseGoodPoints

/-!
# Scalar recovery assembly: the Lemma 4 side (`PhaseAmplitudePremise`), proved

For a push-in `ψ` with extended density `Q` on `U ⊇ ψ M`, the realization surface is
`Y = ConformalOpen hA Q₂` with `U₂` the connected component of `U` containing `ψ M`; `Ω` is the
connected component (containing `ψ M`) of an open set with compact closure in `U₂`, `K = closure Ω`,
and `F` a finite chart family covering `K` (as in `enlargedRealizationPremise'`).

* The phase: Lemma 4 (`exists_holomorphic_amplitude`) on `X₀ = ψ M` gives `fY` holomorphic near
  `ψ M` with `fY (ψ x₀) = 0`, `fY (ψ x₁) = 1` for two interior points; `f = fY ∘ ψ`.
* At a good point `p`: the Lemma 4 amplitude `aY` (`exists_holomorphic_amplitude_fiber`) is
  holomorphic on `V_p ⊇ ψ M`; the CGO surface is `Y' = ConformalOpen hA Q'` over the connected
  component `U'` of `V₀ ∩ V_p` containing `ψ M` (`Q'` the restriction of `Q`), so that `fY` and
  `aY` are holomorphic on all of `Y'`, read along the (holomorphic) inclusion `Y' → Y`.
* Oscillation of `(hY - c)^D`: `hY` is open on the connected `Y'` (identity theorem and open
  mapping, `PhaseGoodPointsHol.lean`), and `u ↦ (u - c)^D` is locally constant nowhere.
-/

open Set Filter Function TopologicalSpace Topology
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

/-- `u ↦ (u - c)^D` (`D ≥ 1`) is locally constant at no point of `ℂ`. -/
theorem not_eventually_pow_sub_const {c₀ u₀ : ℂ} {D : ℕ} (hD : 1 ≤ D) :
    ¬ ∀ᶠ u in 𝓝 u₀, (u - c₀) ^ D = (u₀ - c₀) ^ D := by
  intro h
  have hP : AnalyticOnNhd ℂ (fun u : ℂ => (u - c₀) ^ D) univ := fun u _ =>
    ((analyticAt_id.sub analyticAt_const).pow D)
  have hEq := hP.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (u₀ - c₀) ^ D))
    isPreconnected_univ (mem_univ u₀) h
  have h1 := hEq (mem_univ c₀)
  have h2 := hEq (mem_univ (c₀ + 1))
  simp only [sub_self, zero_pow (by omega : D ≠ 0), add_sub_cancel_left, one_pow] at h1 h2
  rw [← h1] at h2
  exact one_ne_zero h2

/-- On a connected Riemann surface, `(g - c)^D` (`D ≥ 1`) is locally constant nowhere for `g`
holomorphic and nonconstant. -/
theorem not_eventually_pow_sub_of_mdifferentiable {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) 1 X] [ConnectedSpace X] {g : X → ℂ}
    (hg : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g) (hne : ∃ x y, g x ≠ g y) (c₀ : ℂ) {D : ℕ}
    (hD : 1 ≤ D) (x : X) : ¬ ∀ᶠ y in 𝓝 x, (g y - c₀) ^ D = (g x - c₀) ^ D := by
  intro h
  have hopen := isOpenMap_of_not_eventually_const hg (not_eventually_const hg hne)
  have hle := hopen.nhds_le x
  apply not_eventually_pow_sub_const (c₀ := c₀) (u₀ := g x) hD
  exact hle (Filter.eventually_map.2 h)

/-- Reindex a finite chart family by `Fin`. -/
def HolChartFamily.finReindex {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {Y' : Type*}
    {s : Finset Y'} (F0 : HolChartFamily Y s) : HolChartFamily Y (Fin s.card) where
  chart i := F0.chart (s.equivFin.symm i)
  chart_mem_atlas _ := F0.chart_mem_atlas _
  core i := F0.core (s.equivFin.symm i)
  isCompact_core _ := F0.isCompact_core _
  core_subset_target _ := F0.core_subset_target _

theorem HolChartFamily.finReindex_covers {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {Y' : Type*} {s : Finset Y'} {F0 : HolChartFamily Y s} {K : Set Y} (hF0 : F0.covers K) :
    (HolChartFamily.finReindex F0).covers K := by
  intro y hy
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hF0 hy)
  refine mem_iUnion.2 ⟨s.equivFin j, ?_⟩
  show y ∈ (F0.chart (s.equivFin.symm (s.equivFin j))).symm ''
    interior (F0.core (s.equivFin.symm (s.equivFin j)))
  rw [Equiv.symm_apply_apply]
  exact hj

open EnlargedRealization SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- **The Lemma 4 side, proved.** -/
theorem phaseAmplitudePremise [CompactSpace M] [ConnectedSpace M] (hA : OrientedSurfaceCover c)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty) (N : InteriorConformalDensity c) :
    PhaseAmplitudePremise hA N := by
  intro ψ hψ hinj hint hbij hor hemb hintr U hU Q hQ
  obtain ⟨b, hb⟩ := hbd
  have hbint : b ∉ (𝓡∂ 2).interior M := fun h =>
    (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := M)).ne_of_mem h hb rfl
  have hcpt : IsCompact (range ψ) := isCompact_range hψ.continuous
  have := locallyConnectedSpace (M := M)
  have hrc : IsPreconnected (range ψ) := isPreconnected_range hψ.continuous
  -- the connected open set `U₂ ⊇ range ψ`
  set W2 := connectedComponentIn (U : Set M) (ψ b) with hW2def
  have hW2o : IsOpen W2 := U.isOpen.connectedComponentIn
  have hψW2 : range ψ ⊆ W2 := hrc.subset_connectedComponentIn (mem_range_self b) hU
  have hW2U : W2 ⊆ U := connectedComponentIn_subset _ _
  have hW2c : IsConnected W2 := isConnected_connectedComponentIn_iff.2 (hU (mem_range_self b))
  obtain ⟨V, hVo, hψV, hVW2, hVc⟩ := exists_open_between_and_isCompact_closure hcpt hW2o hψW2
  set W := connectedComponentIn V (ψ b) with hWdef
  have hWo : IsOpen W := hVo.connectedComponentIn
  have hψW : range ψ ⊆ W := hrc.subset_connectedComponentIn (mem_range_self b) hψV
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hclW : closure W ⊆ W2 := (closure_mono hWV).trans hVW2
  have hclWc : IsCompact (closure W) := hVc.of_isClosed_subset isClosed_closure (closure_mono hWV)
  let U2 : Opens M := ⟨W2, hW2o⟩
  let Q2 : OpenConformalDensity c U2 := restrictDensity Q hW2U
  have hU2 : range ψ ⊆ (U2 : Set M) := hψW2
  have hQ2 : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q2.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := hQ
  set emb : M → ConformalOpen hA Q2 := toY hA hU2 with hembdef
  have hembc : Continuous emb := Continuous.subtype_mk hψ.continuous _
  have hembi : Injective emb := fun x y h => hinj (congrArg ConformalOpen.val h)
  have hvalemb := ConformalOpen.isOpenEmbedding_val (hA := hA) (N := Q2)
  have hvalrange : range (ConformalOpen.val : ConformalOpen hA Q2 → M) = W2 := by
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.val_mem, fun hx => ⟨ConformalOpen.mk x hx, rfl⟩⟩
  set K : Set (ConformalOpen hA Q2) := ConformalOpen.val ⁻¹' closure W with hKdef
  set Ω : Set (ConformalOpen hA Q2) := ConformalOpen.val ⁻¹' W with hΩdef
  have hK : IsCompact K := hvalemb.isInducing.isCompact_preimage' hclWc (hvalrange ▸ hclW)
  obtain ⟨s, F0, hF0⟩ := HolChartFamily.exists_covers hK
  let F := HolChartFamily.finReindex F0
  have hF : F.covers K := HolChartFamily.finReindex_covers hF0
  have hKc : (Kᶜ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    have hsub : W2 ⊆ closure W := fun x hx => by
      have : ConformalOpen.mk (hA := hA) (N := Q2) x hx ∈ K := hne ▸ mem_univ _
      exact this
    have heq : closure W = W2 := subset_antisymm hclW hsub
    have hclo : IsClopen W2 := ⟨heq ▸ isClosed_closure, hW2o⟩
    have huniv := hclo.eq_univ ⟨ψ b, hψW2 (mem_range_self b)⟩
    exact hbint (Q.subset_interior (hW2U (huniv ▸ mem_univ b)))
  have hΩo : IsOpen Ω := hWo.preimage hvalemb.continuous
  have hΩK : Ω ⊆ interior K := interior_maximal (preimage_mono subset_closure) hΩo
  have hΩc : IsPreconnected Ω := by
    rw [← hvalemb.isInducing.isPreconnected_image,
      image_preimage_eq_of_subset (hvalrange ▸ (subset_closure.trans hclW))]
    exact hWc
  have hMΩ : range emb ⊆ Ω := by
    rintro _ ⟨x, rfl⟩
    exact hψW (mem_range_self x)
  have hM : (Ω \ range emb).Nonempty := by
    by_contra hne
    have hsub : W ⊆ range ψ := by
      intro w hw
      by_contra hwr
      refine hne ⟨ConformalOpen.mk w (subset_closure.trans hclW hw), hw, ?_⟩
      rintro ⟨z, hz⟩
      exact hwr ⟨z, congrArg ConformalOpen.val hz⟩
    have heq : range ψ = W := subset_antisymm hψW hsub
    have hclo : IsClopen (range ψ) := ⟨hcpt.isClosed, heq ▸ hWo⟩
    have huniv := hclo.eq_univ ⟨ψ b, mem_range_self b⟩
    obtain ⟨z, hz⟩ := (huniv ▸ mem_univ b : b ∈ range ψ)
    exact hbint (hz ▸ hint z)
  have hsrc : ∀ y ∈ Ω, ∃ j, y ∈ (F.chart j).source := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF (interior_subset (hΩK hy)))
    exact ⟨j, F.coreSet_subset_source j hj⟩
  -- instances on `Y`
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  have := U2.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace (ConformalOpen hA Q2) := inferInstanceAs (SigmaCompactSpace U2)
  have : ConnectedSpace (ConformalOpen hA Q2) := isConnected_iff_connectedSpace.1 hW2c
  -- two interior points
  have hI : ((𝓡∂ 2).interior M).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h := closure_interior_eq_univ (M := M)
    rw [hne, closure_empty] at h
    exact (h ▸ mem_univ b : b ∈ (∅ : Set M))
  obtain ⟨x₀, hx₀⟩ := hI
  obtain ⟨x₁, hx₁, hx₁₀⟩ : ∃ x₁ ∈ (𝓡∂ 2).interior M, x₁ ≠ x₀ := by
    by_contra hne
    push Not at hne
    have hsub : (𝓡∂ 2).interior M ⊆ {x₀} := fun x hx => hne x hx
    have h := closure_interior_eq_univ (M := M)
    have hb' : b ∈ closure ({x₀} : Set M) := closure_mono hsub (h ▸ mem_univ b)
    rw [closure_singleton] at hb'
    exact hbint (hb' ▸ hx₀)
  -- the phase (Lemma 4)
  obtain ⟨fY, V₀, hV₀o, hXV₀, hV₀Ω, hfYhol, hfY1, hfY0⟩ :=
    F.exists_holomorphic_amplitude hK hKc hF hΩo hΩK hΩc hMΩ hM (S := {emb x₀, emb x₁})
      (toFinite _) (by rintro y (rfl | rfl) <;> exact mem_range_self _) (y₀ := emb x₁)
      (by simp)
  have hfY0' : fY (emb x₀) = 0 := hfY0 _ (by simp) (hembi.ne hx₁₀.symm)
  have hmdV₀ : ∀ y ∈ V₀, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) fY y := fun y hy => by
    obtain ⟨j, hj⟩ := hsrc y (hV₀Ω hy)
    exact (hfYhol y hy).mdifferentiableAt hj
  set f : M → ℂ := fun x => fY (emb x) with hfdef
  have hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ConformalInterior hA N => f x.val) :=
    fun x => pullback_mdifferentiableAt hA hψ hinj hint hbij hor N hU2 hQ2 fY x
      (hmdV₀ _ (hXV₀ (mem_range_self _)))
  have hfs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f := contMDiff_pullback hA hψ hU2 fY fun x => by
    filter_upwards [hV₀o.mem_nhds (hXV₀ (mem_range_self x))] with y hy using hmdV₀ y hy
  have : ConnectedSpace (ConformalInterior hA N) :=
    ConformalInterior.connectedSpace ⟨⟨x₀, hx₀⟩, isPreconnected_interior⟩
  have hfne : ∃ x y : ConformalInterior hA N, f x.val ≠ f y.val :=
    ⟨ConformalInterior.mk x₀ hx₀, ConformalInterior.mk x₁ hx₁, by
      show fY (emb x₀) ≠ fY (emb x₁)
      rw [hfY0', hfY1]; exact zero_ne_one⟩
  have hloc : ∀ p ∈ (𝓡∂ 2).interior M, ¬ ∀ᶠ q in 𝓝 p, f q = f p := by
    intro p hp h
    apply not_eventually_const hf hfne (ConformalInterior.mk p hp)
    exact (ConformalInterior.isOpenEmbedding_val.continuous.tendsto
      (ConformalInterior.mk (hA := hA) (N := N) p hp)).eventually h
  refine ⟨f, hf, hfs, hloc, fun p hp hfin hbdp => ?_⟩
  -- the amplitude (Lemma 4 along the fiber)
  obtain ⟨aY, Vp, hVpo, hXVp, hVpΩ, hapHol, ha1, ha0⟩ :=
    F.exists_holomorphic_amplitude_fiber hK hKc hF hΩo hΩK hΩc hMΩ hM hembi
      (fun x => mem_range_self x) hfin
  have hmdVp : ∀ y ∈ Vp, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) aY y := fun y hy => by
    obtain ⟨j, hj⟩ := hsrc y (hVpΩ hy)
    exact (hapHol y hy).mdifferentiableAt hj
  -- the CGO surface `Y'` over the component of `V₀ ∩ V_p` containing `ψ M`
  set G : Set M := ConformalOpen.val '' (V₀ ∩ Vp) with hGdef
  have hGo : IsOpen G := hvalemb.isOpenMap _ (hV₀o.inter hVpo)
  have hψG : range ψ ⊆ G := by
    rintro _ ⟨x, rfl⟩
    exact ⟨emb x, ⟨hXV₀ (mem_range_self x), hXVp (mem_range_self x)⟩, rfl⟩
  set W' := connectedComponentIn G (ψ b) with hW'def
  have hW'o : IsOpen W' := hGo.connectedComponentIn
  have hψW' : range ψ ⊆ W' := hrc.subset_connectedComponentIn (mem_range_self b) hψG
  have hW'G : W' ⊆ G := connectedComponentIn_subset _ _
  have hW'c : IsConnected W' := isConnected_connectedComponentIn_iff.2 (hψG (mem_range_self b))
  have hW'W2 : W' ⊆ W2 := hW'G.trans (by rintro _ ⟨y, -, rfl⟩; exact y.val_mem)
  let U' : Opens M := ⟨W', hW'o⟩
  let Q' : OpenConformalDensity c U' := restrictDensity Q (hW'W2.trans hW2U)
  have hU' : range ψ ⊆ (U' : Set M) := hψW'
  have hQ' : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q'.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q := hQ
  have hconn : ConnectedSpace (ConformalOpen hA Q') := isConnected_iff_connectedSpace.1 hW'c
  have : IsManifold 𝓘(ℂ, ℂ) 1 (ConformalOpen hA Q') := IsManifold.of_le (n := ⊤) le_top
  let incl : ConformalOpen hA Q' → ConformalOpen hA Q2 :=
    ConformalOpen.inclusion hA (N := Q') (N' := Q2) (show (U' : Set M) ⊆ U2 from hW'W2)
  have hincl : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) incl :=
    ConformalOpen.mdifferentiable_inclusion hA (N := Q') (N' := Q2)
      (show (U' : Set M) ⊆ U2 from hW'W2) fun _ _ _ => rfl
  have hinclV : ∀ y, incl y ∈ V₀ ∩ Vp := by
    intro y
    obtain ⟨z, hz, hzy⟩ := hW'G y.val_mem
    have : z = incl y := ConformalOpen.val_injective hzy
    rw [← this]
    exact hz
  set hY : ConformalOpen hA Q' → ℂ := fun y => fY (incl y) with hYdef
  set aY' : ConformalOpen hA Q' → ℂ := fun y => aY (incl y) with haY'def
  have hYmd : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) hY := fun y =>
    (hmdV₀ _ (hinclV y).1).comp y (hincl y)
  have haYmd : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) aY' := fun y =>
    (hmdVp _ (hinclV y).2).comp y (hincl y)
  have hYf : ∀ x, hY (toY hA hU' x) = f x := fun x => rfl
  have hYne : ∃ x y, hY x ≠ hY y :=
    ⟨toY hA hU' x₀, toY hA hU' x₁, by
      rw [hYf, hYf]
      show fY (emb x₀) ≠ fY (emb x₁)
      rw [hfY0', hfY1]; exact zero_ne_one⟩
  -- the compact set `X` and the chart family
  obtain ⟨X, hX, hψX, s', F0', hF0'⟩ := exists_compact_nhds_range_toY hA hψ hU' (Q := Q')
  have hXc : (Xᶜ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    have hvr : ConformalOpen.val '' (univ : Set (ConformalOpen hA Q')) = W' := by
      ext x
      exact ⟨by rintro ⟨y, -, rfl⟩; exact y.val_mem,
        fun hx => ⟨ConformalOpen.mk x hx, mem_univ _, rfl⟩⟩
    have hWc' : IsCompact W' := hvr ▸ (hne ▸ hX).image ConformalOpen.continuous_val
    have hclo : IsClopen W' := ⟨hWc'.isClosed, hW'o⟩
    have huniv := hclo.eq_univ ⟨ψ b, hψW' (mem_range_self b)⟩
    exact hbint (Q.subset_interior (hW2U (hW'W2 (huniv ▸ mem_univ b))))
  refine ⟨U', hU', Q', hQ', hconn, X, s'.card, HolChartFamily.finReindex F0', hX,
    HolChartFamily.finReindex_covers hF0', hXc, hψX, hY, aY',
    fun j => differentiableOn_chart_symm hYmd (HolChartFamily.chart_mem_atlas _ j),
    fun j => differentiableOn_chart_symm haYmd (HolChartFamily.chart_mem_atlas _ j),
    fun D hD => ?_, hYf, ?_, ha1, ha0⟩
  · have hΦmd : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y => (hY y - f p) ^ D) :=
      ((differentiable_id.sub_const (f p)).pow D).comp_mdifferentiable hYmd
    exact HolChartFamily.IsOscillatingPhase.of_not_locallyConst
      (fun j => differentiableOn_chart_symm hΦmd (HolChartFamily.chart_mem_atlas _ j))
      (fun j => chart_not_eventually_const
        (fun y => not_eventually_pow_sub_of_mdifferentiable hYmd hYne (f p) hD y) _)
  · show Continuous fun x => aY (emb x)
    exact continuous_iff_continuousAt.2 fun x =>
      (hmdVp _ (hXVp (mem_range_self x))).continuousAt.comp hembc.continuousAt

end PLaplaceGenus

#print axioms PLaplaceGenus.phaseAmplitudePremise

#print axioms PLaplaceGenus.not_eventually_pow_sub_const
#print axioms PLaplaceGenus.not_eventually_pow_sub_of_mdifferentiable
