import SurfacePushInOrientation

/-!
# Interior and frontier of the push-in image

For the push-in `ψ` with its local plane-flow structure, the interior of the compact image
`range ψ` is `ψ '' interior M` and its frontier is `ψ '' boundary M`: near a boundary point `b`,
`ψ = E⁻¹ ∘ Φ(·, τ) ∘ E` with `Φ(·, τ)` a homeomorphism of the plane, so if `range ψ` were a
neighbourhood of `ψ b`, the chart image of a neighbourhood of `b` would be a neighbourhood of
`E b`, making `b` an interior point.

`exists_inward_embedding_full` collects all the properties of the push-in.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus.SurfacePushIn

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- A boundary point is not mapped into the interior of the image. -/
theorem not_mem_interior_range_of_boundary [CompactSpace M] [T2Space M] {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M) {τ : ℝ} (hτ : 0 < τ) {Fl : M → ℝ → M}
    (hFlψ : ∀ x, Fl x τ = ψ x)
    (hloc : ∀ x, ∃ a : M, ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
      (∀ q, Φ q 0 = q) ∧ (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ (extChartAt (𝓡∂ 2) a).source ∧
      ∀ y ∈ N, ∀ t ∈ Icc 0 τ,
        Φ (extChartAt (𝓡∂ 2) a y) t ∈ (extChartAt (𝓡∂ 2) a).target ∧
        Fl y t = (extChartAt (𝓡∂ 2) a).symm (Φ (extChartAt (𝓡∂ 2) a y) t))
    {b : M} (hb : b ∈ (𝓡∂ 2).boundary M) : ψ b ∉ interior (range ψ) := by
  intro hmem
  obtain ⟨a, Φ, hΦ, hΦ0, hΦadd, N, hNo, hbN, hNs, hN⟩ := hloc b
  set e₀ := chartAt (EuclideanHalfSpace 2) a
  have he₀ : e₀ ∈ atlas (EuclideanHalfSpace 2) M := chart_mem_atlas _ a
  set E := e₀.extend (𝓡∂ 2) with hE
  have hNs' : N ⊆ e₀.source := fun y hy => by
    have := hNs hy; rwa [extChartAt_source] at this
  have hN' : ∀ y ∈ N, Φ (E y) τ ∈ E.target ∧ ψ y = E.symm (Φ (E y) τ) := fun y hy => by
    obtain ⟨h1, h2⟩ := hN y hy τ ⟨hτ.le, le_rfl⟩
    exact ⟨h1, (hFlψ y) ▸ h2⟩
  -- `ψ '' N` is a neighbourhood of `ψ b`
  have hemb := (hψ.continuous.isClosedEmbedding hinj).isEmbedding
  obtain ⟨W, hWo, hWN⟩ := hemb.isInducing.isOpen_iff.1 hNo
  have hψN : ψ '' N ∈ 𝓝 (ψ b) := by
    have h1 : W ∩ range ψ ∈ 𝓝 (ψ b) :=
      inter_mem (hWo.mem_nhds (by rw [← mem_preimage, hWN]; exact hbN))
        (mem_interior_iff_mem_nhds.1 hmem)
    refine mem_of_superset h1 ?_
    rintro _ ⟨hW, y, rfl⟩
    exact ⟨y, by rw [← hWN]; exact hW, rfl⟩
  have hψb : ψ b ∈ e₀.source := by
    have := E.map_target (hN' b hbN).1
    rw [← (hN' b hbN).2, hE, e₀.extend_source] at this
    exact this
  have hEψN : E '' (ψ '' N ∩ e₀.source) ∈ 𝓝 (E (ψ b)) :=
    e₀.extend_image_nhds_mem_nhds_of_mem_interior_range hψb
      (extend_mem_interior_range he₀ hψb (hint b))
      (inter_mem hψN (e₀.open_source.mem_nhds hψb))
  set Φτ : E2 → E2 := fun q => Φ q τ
  have hEψb : E (ψ b) = Φτ (E b) := by
    rw [(hN' b hbN).2]; exact E.right_inv (hN' b hbN).1
  have hsub : E '' (ψ '' N ∩ e₀.source) ⊆ Φτ '' (E '' N) := by
    rintro _ ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, rfl⟩
    refine ⟨E y, ⟨y, hy, rfl⟩, ?_⟩
    rw [(hN' y hy).2]; exact (E.right_inv (hN' y hy).1).symm
  have hΦinj : Injective Φτ := by
    intro p q hpq
    have h := congrArg (fun v => Φ v (-τ)) hpq
    simp only [Φτ, ← hΦadd, add_neg_cancel, hΦ0] at h
    exact h
  have hΦc : Continuous Φτ := hΦ.continuous.comp (continuous_id.prodMk continuous_const)
  have hEN : E '' N ∈ 𝓝 (E b) := by
    have h := hΦc.continuousAt.preimage_mem_nhds (x := E b)
      (show Φτ '' (E '' N) ∈ 𝓝 (Φτ (E b)) by rw [← hEψb]; exact mem_of_superset hEψN hsub)
    rwa [hΦinj.preimage_image] at h
  have htgt : E.target ∈ 𝓝 (E b) := mem_of_superset hEN (by
    rintro _ ⟨y, hy, rfl⟩
    exact E.map_source (by rw [hE, e₀.extend_source]; exact hNs' hy))
  have hbint : b ∈ (𝓡∂ 2).interior M :=
    ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he₀ (hNs' hbN)).2
      (mem_interior_iff_mem_nhds.2 htgt)
  exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hbint, hb⟩

/-- **Interior and frontier of the push-in image.** -/
theorem interior_frontier_range [CompactSpace M] [T2Space M] {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) {τ : ℝ} (hτ : 0 < τ)
    {Fl : M → ℝ → M} (hFlψ : ∀ x, Fl x τ = ψ x)
    (hloc : ∀ x, ∃ a : M, ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
      (∀ q, Φ q 0 = q) ∧ (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ (extChartAt (𝓡∂ 2) a).source ∧
      ∀ y ∈ N, ∀ t ∈ Icc 0 τ,
        Φ (extChartAt (𝓡∂ 2) a y) t ∈ (extChartAt (𝓡∂ 2) a).target ∧
        Fl y t = (extChartAt (𝓡∂ 2) a).symm (Φ (extChartAt (𝓡∂ 2) a y) t)) :
    interior (range ψ) = ψ '' (𝓡∂ 2).interior M ∧
      frontier (range ψ) = ψ '' (𝓡∂ 2).boundary M := by
  obtain ⟨-, -, -, -, hsub, -⟩ := pushIn_topology hψ hinj hint hbij
  have hint' : interior (range ψ) = ψ '' (𝓡∂ 2).interior M := by
    refine Subset.antisymm ?_ hsub
    intro y hy
    obtain ⟨x, rfl⟩ := interior_subset hy
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · exact ⟨x, hx, rfl⟩
    · exact absurd hy (not_mem_interior_range_of_boundary hψ hinj hint hτ hFlψ hloc hx)
  refine ⟨hint', ?_⟩
  have hcl : IsClosed (range ψ) := (isCompact_range hψ.continuous).isClosed
  rw [frontier, hcl.closure_eq, hint', ← image_univ, ← image_sdiff hinj,
    ← (𝓡∂ 2).compl_interior, compl_eq_univ_sdiff]

/-- **The push-in embedding, all properties.** A smooth injective self-map of the compact
surface with: image in the interior; bijective differential; closed embedding with compact image;
`ψ '' interior M` open, equal to the interior of the image; frontier of the image equal to
`ψ '' boundary M`; open embedding on the interior; orientation preserving for every oriented
cover. -/
theorem exists_inward_embedding_full [CompactSpace M] [T2Space M] :
    ∃ ψ : M → M, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧ Injective ψ ∧
      (∀ x, ψ x ∈ (𝓡∂ 2).interior M) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) ∧
      IsClosedEmbedding ψ ∧ IsCompact (range ψ) ∧
      IsOpen (ψ '' (𝓡∂ 2).interior M) ∧
      interior (range ψ) = ψ '' (𝓡∂ 2).interior M ∧
      frontier (range ψ) = ψ '' (𝓡∂ 2).boundary M ∧
      IsOpenEmbedding (fun x : (𝓡∂ 2).interior M => ψ x) ∧
      ∀ {ι : Type*} (c : ι → RelativelyCompactSurfaceChart M), OrientedSurfaceCover c →
        SurfaceOrientationPreserving c ψ := by
  obtain ⟨ψ, hψ, hinj, hint, hbij, τ, hτ, Fl, hFlψ, hFl0, hFlint, hloc⟩ :=
    SurfaceInwardCollar.exists_inward_flow_embedding (M := M)
  obtain ⟨h1, h2, -, h4, -, h6⟩ := pushIn_topology hψ hinj hint hbij
  obtain ⟨h7, h8⟩ := interior_frontier_range hψ hinj hint hbij hτ hFlψ hloc
  exact ⟨ψ, hψ, hinj, hint, hbij, h1, h2, h4, h7, h8, h6, fun c hA =>
    orientationPreserving_of_flow hA hτ hFlψ hFl0 hFlint hloc⟩

end PLaplaceGenus.SurfacePushIn

#print axioms PLaplaceGenus.SurfacePushIn.not_mem_interior_range_of_boundary
#print axioms PLaplaceGenus.SurfacePushIn.interior_frontier_range
#print axioms PLaplaceGenus.SurfacePushIn.exists_inward_embedding_full
