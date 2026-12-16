import SurfaceInwardCollarFlowEmbed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Topology of the inward push-in embedding

For a `C¹` map `f` between half-plane surfaces whose differential at an interior point `x` is
bijective, the inverse function theorem in the charts at `x` and `f x` shows that `f` maps
neighbourhoods of `x` to neighbourhoods of `f x`. Hence the inward push-in `ψ` of
`SurfaceInwardCollar.exists_inward_embedding` is

* a closed embedding with compact image inside the manifold interior, and
* an open embedding on the manifold interior, whose image `ψ '' interior M` is open in `M`
  and contained in the interior of `ψ '' M`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace PLaplaceGenus.SurfacePushIn

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 2) M']
  [IsManifold (𝓡∂ 2) ∞ M']

/-- **Inverse function theorem, open-map form.** A `C¹` map with bijective differential at an
interior point maps neighbourhoods of the point to neighbourhoods of its image. -/
theorem image_mem_nhds_of_bijective_mfderiv {f : M → M'} {x : M}
    (hf : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) 1 f x) (hx : x ∈ (𝓡∂ 2).interior M)
    (hbij : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) {V : Set M} (hV : V ∈ 𝓝 x) :
    f '' V ∈ 𝓝 (f x) := by
  set e := extChartAt (𝓡∂ 2) x
  set e' := extChartAt (𝓡∂ 2) (f x)
  set F := e' ∘ f ∘ e.symm with hFdef
  have hr : range (𝓡∂ 2) ∈ 𝓝 (e x) := range_mem_nhds_isInteriorPoint hx
  obtain ⟨hfc, hF⟩ := contMDiffAt_iff.1 hf
  have hFc : ContDiffAt ℝ 1 F (e x) := hF.contDiffAt hr
  have hmf : (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x : _ → _) = fderiv ℝ F (e x) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv_abuse, fderivWithin_of_mem_nhds hr]
    rfl
  have hmap : map F (𝓝 (e x)) = 𝓝 (F (e x)) := by
    refine (hFc.hasStrictFDerivAt_fderiv one_ne_zero).map_nhds_eq_of_surj ?_
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨v, hv⟩ := hbij.2 y
    exact ⟨v, by rw [ContinuousLinearMap.coe_coe, ← hmf]; exact hv⟩
  have hS : {w | e.symm w ∈ V ∧ f (e.symm w) ∈ e'.source} ∈ 𝓝 (e x) := by
    have h1 : V ∩ f ⁻¹' e'.source ∈ 𝓝 (e.symm (e x)) := by
      rw [extChartAt_to_inv]
      exact inter_mem hV (hfc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (f x)))
    exact (continuousAt_extChartAt_symm x).preimage_mem_nhds h1
  have hFS : F '' {w | e.symm w ∈ V ∧ f (e.symm w) ∈ e'.source} ∈ map F (𝓝 (e x)) :=
    image_mem_map hS
  rw [hmap] at hFS
  have hFx : F (e x) = e' (f x) := by
    simp only [hFdef, Function.comp_apply, e, extChartAt_to_inv]
  rw [hFx] at hFS
  have hT := inter_mem ((continuousAt_extChartAt (I := 𝓡∂ 2) (f x)).preimage_mem_nhds hFS)
    (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (f x))
  refine mem_of_superset hT ?_
  rintro y ⟨⟨w, ⟨hwV, hws⟩, hwy⟩, hy⟩
  exact ⟨e.symm w, hwV, (extChartAt (𝓡∂ 2) (f x)).injOn hws hy hwy⟩

/-- A `C¹` map with bijective differential at every interior point is open on open subsets of
the interior. -/
theorem isOpen_image_of_subset_interior {f : M → M'} (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 f)
    (hbij : ∀ x ∈ (𝓡∂ 2).interior M, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x))
    {O : Set M} (hO : IsOpen O) (hOi : O ⊆ (𝓡∂ 2).interior M) : IsOpen (f '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact image_mem_nhds_of_bijective_mfderiv (hf x) (hOi hx) (hbij x (hOi hx)) (hO.mem_nhds hx)

theorem isOpen_surfaceInterior : IsOpen ((𝓡∂ 2).interior M) :=
  (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)

/-- **Topology of an inward push-in.** For a smooth injective self-map of a compact surface with
image in the interior and bijective differential everywhere:
`ψ` is a closed embedding, `ψ '' univ` is compact and lies in the interior, `ψ '' interior` is
open and contained in the interior of `ψ '' univ`, and `ψ` restricted to the interior is an open
embedding. -/
theorem pushIn_topology [CompactSpace M] [T2Space M] {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) :
    IsClosedEmbedding ψ ∧ IsCompact (range ψ) ∧ range ψ ⊆ (𝓡∂ 2).interior M ∧
      IsOpen (ψ '' (𝓡∂ 2).interior M) ∧ ψ '' (𝓡∂ 2).interior M ⊆ interior (range ψ) ∧
      IsOpenEmbedding (fun x : (𝓡∂ 2).interior M => ψ x) := by
  have hψ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 ψ := hψ.of_le (by simp)
  have hopen : IsOpen (ψ '' (𝓡∂ 2).interior M) :=
    isOpen_image_of_subset_interior hψ1 (fun x _ => hbij x) isOpen_surfaceInterior subset_rfl
  refine ⟨hψ.continuous.isClosedEmbedding hinj, isCompact_range hψ.continuous,
    range_subset_iff.2 hint, hopen,
    interior_maximal (image_subset_range _ _) hopen, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hψ.continuous.comp continuous_subtype_val) (hinj.comp Subtype.val_injective) ?_
  intro O hO
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  have h : (fun x : (𝓡∂ 2).interior M => ψ x) '' (Subtype.val ⁻¹' O') =
      ψ '' (O' ∩ (𝓡∂ 2).interior M) := by
    ext y
    constructor
    · rintro ⟨⟨x, hxi⟩, hx, rfl⟩
      exact ⟨x, ⟨hx, hxi⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxi⟩, rfl⟩
      exact ⟨⟨x, hxi⟩, hx, rfl⟩
  rw [h]
  exact isOpen_image_of_subset_interior hψ1 (fun x _ => hbij x)
    (hO'.inter isOpen_surfaceInterior) inter_subset_right

/-- **The push-in embedding with its topology.** -/
theorem exists_inward_embedding_topology [CompactSpace M] [T2Space M] :
    ∃ ψ : M → M, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧ Injective ψ ∧
      (∀ x, ψ x ∈ (𝓡∂ 2).interior M) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) ∧
      IsClosedEmbedding ψ ∧ IsCompact (range ψ) ∧
      IsOpen (ψ '' (𝓡∂ 2).interior M) ∧ ψ '' (𝓡∂ 2).interior M ⊆ interior (range ψ) ∧
      IsOpenEmbedding (fun x : (𝓡∂ 2).interior M => ψ x) := by
  obtain ⟨ψ, hψ, hinj, hint, hbij⟩ := SurfaceInwardCollar.exists_inward_embedding (M := M)
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := pushIn_topology hψ hinj hint hbij
  exact ⟨ψ, hψ, hinj, hint, hbij, h1, h2, h4, h5, h6⟩

end PLaplaceGenus.SurfacePushIn

#print axioms PLaplaceGenus.SurfacePushIn.image_mem_nhds_of_bijective_mfderiv
#print axioms PLaplaceGenus.SurfacePushIn.pushIn_topology
#print axioms PLaplaceGenus.SurfacePushIn.exists_inward_embedding_topology
