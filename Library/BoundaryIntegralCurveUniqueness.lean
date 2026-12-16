import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Topology NNReal

namespace IsMIntegralCurveOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x} {γ δ : ℝ → M}
  {s : Set ℝ} {t₀ : ℝ}

/-- Two integral curves that agree at a parameter agree near it within a preconnected
parameter set including at boundary points. The vector field is C¹ at the common value. -/
theorem eventuallyEq_of_isPreconnected_with_boundary
    (hγ : IsMIntegralCurveOn γ v s) (hδ : IsMIntegralCurveOn δ v s)
    (hs : IsPreconnected s) (ht : t₀ ∈ s)
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t₀))
    (heq : γ t₀ = δ t₀) : γ =ᶠ[𝓝[s] t₀] δ := by
  let φ := extChartAt I (γ t₀)
  let w : E → E := fun y ↦ tangentCoordChange I (φ.symm y) (γ t₀) (φ.symm y) (v (φ.symm y))
  obtain ⟨_, hv⟩ := contMDiffAt_iff.mp hv
  obtain ⟨K, z, hz, hlip⟩ : ∃ K, ∃ z ∈ 𝓝[range I] (φ (γ t₀)), LipschitzOnWith K w z :=
    hv.snd.exists_lipschitzOnWith I.convex_range
  have hsrcγ : ∀ᶠ r in 𝓝[s] t₀, γ r ∈ φ.source :=
    (hγ.continuousWithinAt ht).preimage_mem_nhdsWithin (extChartAt_source_mem_nhds _)
  have hδt : δ t₀ ∈ φ.source := by
    rw [← heq]
    exact mem_extChartAt_source (I := I) _
  have hsrcδ : ∀ᶠ r in 𝓝[s] t₀, δ r ∈ φ.source :=
    (hδ.continuousWithinAt ht).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source (γ t₀)).mem_nhds hδt)
  have hzφ {c : ℝ → M} (hc : ContinuousWithinAt c s t₀) (hcsrc : c t₀ ∈ φ.source)
      (hs' : ∀ᶠ r in 𝓝[s] t₀, c r ∈ φ.source)
      {z' : Set E} (hz' : z' ∈ 𝓝[range I] (φ (c t₀))) :
      ∀ᶠ r in 𝓝[s] t₀, φ (c r) ∈ z' := by
    rw [nhdsWithin] at hz'
    obtain ⟨u, hu, w, hw, huw⟩ := Filter.mem_inf_iff_superset.mp hz'
    filter_upwards [((continuousAt_extChartAt' hcsrc).comp_continuousWithinAt hc).eventually hu,
      hs'] with r hr hsrc
    exact huw ⟨hr, hw (extChartAt_target_subset_range (γ t₀) (φ.map_source hsrc))⟩
  have hzγ : ∀ᶠ r in 𝓝[s] t₀, φ (γ r) ∈ z :=
    hzφ (hγ.continuousWithinAt ht) (mem_extChartAt_source _) hsrcγ hz
  have hzδ₀ : z ∈ 𝓝[range I] (φ (δ t₀)) := by rw [← heq]; exact hz
  have hzδ : ∀ᶠ r in 𝓝[s] t₀, φ (δ r) ∈ z :=
    hzφ (hδ.continuousWithinAt ht) hδt hsrcδ hzδ₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hsrcγ.and (hsrcδ.and (hzγ.and hzδ)))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hε),
    self_mem_nhdsWithin] with r hr hrs
  have hsub : uIcc t₀ r ⊆ Metric.ball t₀ ε ∩ s :=
    ((convex_ball t₀ ε).ordConnected.inter hs.ordConnected).uIcc_subset
      ⟨Metric.mem_ball_self hε, ht⟩ ⟨hr, hrs⟩
  have hlocal : ∀ u ∈ uIcc t₀ r,
      γ u ∈ φ.source ∧ δ u ∈ φ.source ∧ φ (γ u) ∈ z ∧ φ (δ u) ∈ z :=
    fun u hu ↦ hball (hsub hu)
  exact (hγ.mono (fun u hu ↦ (hsub hu).2)).eqOn_Icc_of_lipschitzOnWith_extChartAt
    (hδ.mono (fun u hu ↦ (hsub hu).2)) (fun u hu ↦ (hlocal u hu).1)
    (fun u hu ↦ (hlocal u hu).2.1) (fun u hu ↦ (hlocal u hu).2.2.1)
    (fun u hu ↦ (hlocal u hu).2.2.2) hlip
    ⟨min_le_left _ _, le_max_left _ _⟩ heq right_mem_uIcc

/-- Integral curves of a vector field on a preconnected real parameter set are determined
by their value at any one parameter, including an endpoint, provided the vector field is C¹ at each point of the first curve. -/
theorem eqOn_of_isPreconnected_with_boundary [T2Space M]
    (hγ : IsMIntegralCurveOn γ v s) (hδ : IsMIntegralCurveOn δ v s)
    (hs : IsPreconnected s) (ht : t₀ ∈ s)
    (hv : ∀ t ∈ s, CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) (γ t))
    (heq : γ t₀ = δ t₀) : EqOn γ δ s := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hcγ : Continuous (fun t : s ↦ γ t) := hγ.continuousOn.domRestrict
  have hcδ : Continuous (fun t : s ↦ δ t) := hδ.continuousOn.domRestrict
  have hopen : IsOpen {t : s | γ t = δ t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht'
    have he := hγ.eventuallyEq_of_isPreconnected_with_boundary hδ hs t.property
      (hv t t.property) ht'
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact Filter.preimage_mem_comap he
  have hall := IsClopen.eq_univ (s := {t : s | γ t = δ t})
    ⟨isClosed_eq hcγ hcδ, hopen⟩ ⟨⟨t₀, ht⟩, heq⟩
  intro t ht'
  exact Set.eq_univ_iff_forall.mp hall ⟨t, ht'⟩


end IsMIntegralCurveOn

#print axioms IsMIntegralCurveOn.eqOn_of_isPreconnected_with_boundary
