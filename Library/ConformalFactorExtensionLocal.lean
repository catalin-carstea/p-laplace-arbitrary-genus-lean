import SurfaceCGO

/-!
# Extending a smooth function on `M` along the push-in `ψ`

For a function `f : M → ℝ`, smooth up to the boundary, and the push-in `ψ = Fl(·, τ)` with its
local plane-flow representation (`PushInFlowRep ψ`, exported by
`SurfaceInwardCollar.exists_inward_flow_embedding`), there is a smooth `G : M → ℝ` with
`G ∘ ψ = f` (`exists_contMDiff_extension_of_flowRep`).

* `exists_chart_extension` : in the chart `extChartAt a`, the reading of `f` near a point is the
  restriction of a function smooth on an open set of the plane (Seeley extension across the flat
  face at boundary points, the reading itself at interior points).
* `exists_local_extension_of_flow` : near `ψ p`, the function `y ↦ g (Φ (E y) (-τ))` (`E` the
  chart, `Φ` the plane flow, `g` the extended reading) is smooth and agrees with `f ∘ ψ⁻¹` on
  `range ψ` (the neighbourhood is cut down with the embedding property of `ψ`).
* The local extensions are glued with a smooth partition of unity subordinate to a cover of the
  closed set `range ψ`.
-/

open Set Filter Function Metric TopologicalSpace Topology
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace ConformalFactorExtension

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The local plane-flow representation of a push-in `ψ = Fl(·, τ)`, as exported by
`SurfaceInwardCollar.exists_inward_flow_embedding`. -/
def PushInFlowRep (ψ : M → M) : Prop :=
  ∃ τ > 0, ∃ Fl : M → ℝ → M, (∀ x, Fl x τ = ψ x) ∧
    ∀ x, ∃ a : M, ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
      (∀ q, Φ q 0 = q) ∧ (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ (extChartAt (𝓡∂ 2) a).source ∧
      ∀ y ∈ N, ∀ t ∈ Icc 0 τ,
        Φ (extChartAt (𝓡∂ 2) a y) t ∈ (extChartAt (𝓡∂ 2) a).target ∧
        Fl y t = (extChartAt (𝓡∂ 2) a).symm (Φ (extChartAt (𝓡∂ 2) a y) t)

/-- **Chart extension of a smooth function.** The reading of `f` in `extChartAt a` near `E p`
is the restriction of a function smooth on an open neighbourhood of `E p` in the plane. -/
theorem exists_chart_extension {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (a : M)
    {p : M} (hp : p ∈ (extChartAt (𝓡∂ 2) a).source) :
    ∃ U₂ : Set E2, IsOpen U₂ ∧ extChartAt (𝓡∂ 2) a p ∈ U₂ ∧ ∃ g : E2 → ℝ,
      ContDiffOn ℝ ∞ g U₂ ∧ ∀ x ∈ (extChartAt (𝓡∂ 2) a).source,
        extChartAt (𝓡∂ 2) a x ∈ U₂ → g (extChartAt (𝓡∂ 2) a x) = f x := by
  set E := extChartAt (𝓡∂ 2) a with hE
  set z₀ := E p with hz₀
  have hfs : ContDiffOn ℝ ∞ (f ∘ E.symm) E.target :=
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn
  have hz₀t : z₀ ∈ E.target := E.map_source hp
  have hmem : E.target ∈ 𝓝[range (𝓡∂ 2)] z₀ := by
    have := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) a
    rw [← hE] at this
    have h2 : E.target ∈ 𝓝[range (𝓡∂ 2)] z₀ :=
      (extChartAt_target_mem_nhdsWithin_of_mem (I := 𝓡∂ 2) hz₀t)
    exact h2
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
  have hrange : ∀ z : E2, z ∈ range (𝓡∂ 2) ↔ 0 ≤ z 0 := by
    intro z
    rw [range_modelWithCornersEuclideanHalfSpace]
    rfl
  have hEx : ∀ x ∈ E.source, E x ∈ range (𝓡∂ 2) := fun x hx =>
    extChartAt_target_subset_range a (E.map_source hx)
  have hz₀0 : 0 ≤ z₀ 0 := (hrange z₀).1 (hEx p hp)
  rcases hz₀0.eq_or_lt with h0 | h0
  · -- boundary point: Seeley extension
    have hR : 0 < ε / 2 := half_pos hε
    have hset : closedBall z₀ (ε / 2) ∩ {z | 0 ≤ (z - z₀) 0} ⊆ E.target := by
      rintro z ⟨hz1, hz2⟩
      refine hsub ⟨closedBall_subset_ball (half_lt_self hε) hz1, (hrange z).2 ?_⟩
      simpa [← h0] using hz2
    obtain ⟨U₂, hU₂o, hz₀U, -, g, hg, hgf⟩ :=
      exists_contDiffOn_smoothChartExtension z₀ hR (hfs.mono hset)
    refine ⟨U₂, hU₂o, hz₀U, g, hg, fun x hx hxU => ?_⟩
    have hx0 : 0 ≤ (E x - z₀) 0 := by
      have := (hrange _).1 (hEx x hx)
      simpa [← h0] using this
    rw [hgf ⟨hxU, hx0⟩, Function.comp_apply, E.left_inv hx]
  · -- interior point: the reading itself
    have hIo : IsOpen (interior (range (𝓡∂ 2))) := isOpen_interior
    refine ⟨ball z₀ ε ∩ interior (range (𝓡∂ 2)), isOpen_ball.inter hIo, ⟨mem_ball_self hε, ?_⟩,
      f ∘ E.symm, hfs.mono fun z hz => hsub ⟨hz.1, interior_subset hz.2⟩,
      fun x hx _ => by rw [Function.comp_apply, E.left_inv hx]⟩
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact h0


/-- **Local extension along `ψ` near `ψ p`.** -/
theorem exists_local_extension_of_flow {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    {ψ : M → M} (hemb : IsEmbedding ψ) {τ : ℝ} (hτ : 0 < τ) {Fl : M → ℝ → M}
    (hFlψ : ∀ x, Fl x τ = ψ x) {p : M}
    (hloc : ∃ a : M, ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
      (∀ q, Φ q 0 = q) ∧ (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∃ N : Set M, IsOpen N ∧ p ∈ N ∧ N ⊆ (extChartAt (𝓡∂ 2) a).source ∧
      ∀ y ∈ N, ∀ t ∈ Icc 0 τ,
        Φ (extChartAt (𝓡∂ 2) a y) t ∈ (extChartAt (𝓡∂ 2) a).target ∧
        Fl y t = (extChartAt (𝓡∂ 2) a).symm (Φ (extChartAt (𝓡∂ 2) a y) t)) :
    ∃ W : Set M, IsOpen W ∧ ψ p ∈ W ∧ ∃ h : M → ℝ,
      (∀ y ∈ W, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h y) ∧ ∀ x, ψ x ∈ W → h (ψ x) = f x := by
  obtain ⟨a, Φ, hΦ, hΦ0, hΦadd, Nset, hNo, hpN, hNsub, hN⟩ := hloc
  set E := extChartAt (𝓡∂ 2) a with hE
  obtain ⟨U₂, hU₂o, hpU, g, hg, hgf⟩ := exists_chart_extension hf a (hNsub hpN)
  have hmc : ContDiff ℝ ∞ (fun z => Φ z (-τ)) := hΦ.comp (contDiff_id.prodMk contDiff_const)
  set O := (fun w => Φ w (-τ)) ⁻¹' U₂ with hO
  have hOo : IsOpen O := hU₂o.preimage hmc.continuous
  set V₀ := Nset ∩ (E.source ∩ E ⁻¹' U₂) with hV₀
  have hV₀o : IsOpen V₀ := hNo.inter (isOpen_extChartAt_preimage' a hU₂o)
  obtain ⟨t, hto, htV⟩ := hemb.isInducing.isOpen_iff.1 hV₀o
  set W := t ∩ (E.source ∩ E ⁻¹' O) with hW
  have hWo : IsOpen W := hto.inter (isOpen_extChartAt_preimage' a hOo)
  have hψN : ∀ x ∈ Nset, ψ x ∈ E.source ∧ E (ψ x) = Φ (E x) τ := by
    intro x hx
    obtain ⟨htg, heq⟩ := hN x hx τ ⟨hτ.le, le_rfl⟩
    rw [← hFlψ, heq]
    exact ⟨E.map_target htg, E.right_inv htg⟩
  have hpV₀ : p ∈ V₀ := ⟨hpN, hNsub hpN, hpU⟩
  refine ⟨W, hWo, ?_, fun y => g (Φ (E y) (-τ)), ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hψN p hpN
    refine ⟨?_, h1, ?_⟩
    · have : p ∈ ψ ⁻¹' t := by rw [htV]; exact hpV₀
      exact this
    · show Φ (E (ψ p)) (-τ) ∈ U₂
      rw [h2, flow_inv hΦ0 hΦadd]; exact hpU
  · intro y hy
    have hys : y ∈ (chartAt (EuclideanHalfSpace 2) a).source := by
      have := hy.2.1; rwa [hE, extChartAt_source] at this
    have hE' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E2) ∞ E y := contMDiffAt_extChartAt' hys
    have hgU : ContDiffAt ℝ ∞ g (Φ (E y) (-τ)) := hg.contDiffAt (hU₂o.mem_nhds hy.2.2)
    have hcomp : ContDiffAt ℝ ∞ (g ∘ fun z => Φ z (-τ)) (E y) :=
      ContDiffAt.comp (E y) hgU hmc.contDiffAt
    exact hcomp.comp_contMDiffAt hE'
  · intro x hx
    have hxV : x ∈ V₀ := by
      have : x ∈ ψ ⁻¹' t := hx.1
      rwa [htV] at this
    obtain ⟨hxN, hxs, hxU⟩ := hxV
    show g (Φ (E (ψ x)) (-τ)) = f x
    rw [(hψN x hxN).2, flow_inv hΦ0 hΦadd]
    exact hgf x hxs hxU

/-- **Smooth extension along the push-in.** -/
theorem exists_contMDiff_extension_of_flowRep [CompactSpace M] {ψ : M → M}
    (hemb : IsClosedEmbedding ψ) (hrep : PushInFlowRep ψ) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ G : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G ∧ ∀ x, G (ψ x) = f x := by
  obtain ⟨τ, hτ, Fl, hFlψ, hloc⟩ := hrep
  choose W hWo hpW h hh hhf using fun p =>
    exists_local_extension_of_flow hf hemb.isEmbedding hτ hFlψ (hloc p)
  have hcov : range ψ ⊆ ⋃ p, W p := by
    rintro _ ⟨p, rfl⟩
    exact mem_iUnion.2 ⟨p, hpW p⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) hemb.isClosed_range W
    hWo hcov
  refine ⟨fun y => ∑ᶠ p, ρ p y • h p y,
    ρ.contMDiff_finsum_smul fun p y hy => hh p y (hρ p hy), fun x => ?_⟩
  have hterm : ∀ p, ρ p (ψ x) • h p (ψ x) = ρ p (ψ x) • f x := by
    intro p
    by_cases hp : ρ p (ψ x) = 0
    · simp [hp]
    · rw [hhf p x (hρ p (subset_tsupport _ hp))]
  simp only [hterm]
  rw [← finsum_smul, ρ.sum_eq_one (mem_range_self x), one_smul]

end ConformalFactorExtension

end PLaplaceGenus

#print axioms PLaplaceGenus.ConformalFactorExtension.exists_chart_extension
#print axioms PLaplaceGenus.ConformalFactorExtension.exists_local_extension_of_flow
#print axioms PLaplaceGenus.ConformalFactorExtension.exists_contMDiff_extension_of_flowRep
