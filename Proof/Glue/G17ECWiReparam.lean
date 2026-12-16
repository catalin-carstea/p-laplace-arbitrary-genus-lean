import Proof.Glue.G17ECPremises
import Proof.Glue.G17ECWiLift
import Proof.Glue.G17ECWiSign
import Proof.Glue.G17ECWiShift

/-!
# Endpoint clauses for Theorem 1.7: the circle families reparametrise the curves

`reparam17 : Reparam17`.  Each curve `γ k`, read in the boundary, is lifted through the boundary
circle `e i` whose range contains `γ k 0` (`exists_smooth_lift`); the chart condition of
`CurveHyp` makes the lift's derivative nonvanishing, and injectivity of the curves modulo `ℤ`
makes its degree `±1` (`exists_sign_of_lift`).  The component map `k ↦ i` is a bijection.
-/

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.EndpointClauses17

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

theorem reparam17 : Reparam17 := by
  intro M _ _ _ _ _ ι κ _ c hc hcover γ dens hyp hγb _ e he heinj hdisj hecover
  obtain ⟨hγs, hγper, hγinj, hγsurj, hγder, -, -, -⟩ := hyp
  obtain ⟨g, hgv⟩ : ∃ g : κ → ℝ → ↥((HS).boundary M), ∀ k t, (g k t : M) = γ k t :=
    ⟨fun k t => ⟨γ k t, hγb k t⟩, fun _ _ => rfl⟩
  have hval : ContMDiff IB HS ∞ (Subtype.val : ↥((HS).boundary M) → M) :=
    (isSmoothEmbedding_subtypeVal_boundary M).contMDiff
  have hg : ∀ k, ContMDiff IR IB ∞ (g k) := fun k =>
    (Manifold.IsSmoothEmbedding.contMDiff_iff_comp (isSmoothEmbedding_subtypeVal_boundary M)).mpr
      (by
        have : (Subtype.val ∘ g k) = γ k := funext (hgv k)
        rw [this]
        exact hγs k)
  have key : ∀ k, ∃ (i : ConnectedComponents ↥((HS).boundary M)) (φ : ℝ → ℝ) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ (∀ t, φ (t + 1) = φ t + ε) ∧ ContDiff ℝ ∞ φ ∧
      (∀ t, 0 < ε * deriv φ t) ∧ ∀ t, g k t = e i (standardBoundaryCircle (φ t)) := by
    intro k
    have h0 : g k 0 ∈ ⋃ i, range (e i) := hecover ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp h0
    have hper : ∀ t, g k (t + 1) = g k t := fun t => Subtype.ext (by rw [hgv, hgv, hγper])
    obtain ⟨φ, hφ, ⟨n, hn⟩, hlift⟩ :=
      exists_smooth_lift (e i) (he i) (heinj i) (g k) (hg k) hper hi
    have hd : ∀ t, deriv φ t ≠ 0 := by
      intro t0 h0
      have hx : γ k t0 ∈ ⋃ j, (c j).innerSource := hcover ▸ mem_univ _
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      have hsrc : γ k t0 ∈ (c j).source := (c j).innerSource_subset_source hj
      have hneg := hγder k t0 j hsrc
      have hF : ContMDiff IR HS ∞ (fun y => ((e i (standardBoundaryCircle y) : _) : M)) :=
        hval.comp ((he i).contMDiff.comp isLocalDiffeomorph_standardBoundaryCircle.contMDiff)
      have hxe : ((e i (standardBoundaryCircle (φ t0)) : _) : M) = γ k t0 := by
        rw [← hlift, hgv]
      have hcoord : ContMDiffAt HS 𝓘(ℝ, E) ∞ (c j).coordinates
          ((e i (standardBoundaryCircle (φ t0)) : _) : M) := by
        rw [hxe]
        exact (c j).chart.contMDiffAt_extend (IsManifold.subset_maximalAtlas (hc j))
          ((c j).source_subset hsrc)
      have h1 := hcoord.comp (φ t0) (hF (φ t0))
      have h2 := (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
      have hH : DifferentiableAt ℝ
          (fun y => (c j).coordinates ((e i (standardBoundaryCircle y) : _) : M) 1) (φ t0) :=
        differentiableAt_euclidean.mp h2 1
      have hcomp : (fun s => (c j).coordinates (γ k s) 1) =
          (fun y => (c j).coordinates ((e i (standardBoundaryCircle y) : _) : M) 1) ∘ φ := by
        funext s
        simp only [comp_apply]
        rw [← hlift s, hgv]
      have hφd : HasDerivAt φ 0 t0 :=
        h0 ▸ ((hφ.differentiable (by simp)) t0).hasDerivAt
      have := (hH.hasDerivAt.comp t0 hφd).deriv
      rw [← hcomp, mul_zero] at this
      linarith
    have hinjφ : ∀ s t, standardBoundaryCircle (φ s) = standardBoundaryCircle (φ t) →
        ∃ m : ℤ, t = s + m := by
      intro s t hst
      have : γ k s = γ k t := by rw [← hgv, ← hgv, hlift, hlift, hst]
      exact (hγinj k k s t this).2
    obtain ⟨ε, hε, hεs, hεd⟩ :=
      exists_sign_of_lift (hφ.of_le (by simp)) hd hn hinjφ
    exact ⟨i, φ, ε, hε, hεs, hφ, hεd, hlift⟩
  choose τ0 φ ε hε hshift hsmooth hpos hlift using key
  have hτinj : Injective τ0 := by
    intro k k' hkk
    obtain ⟨t', ht'⟩ := surjective_of_shift (hsmooth k').continuous (hε k') (hshift k') (φ k 0)
    have : γ k' t' = γ k 0 := by
      rw [← hgv, ← hgv, hlift, hlift, ht', hkk]
    exact ((hγinj k' k t' 0 this).1).symm
  have hτsurj : Surjective τ0 := by
    intro i
    obtain ⟨k, t, hkt⟩ := hγsurj _ (e i 1).2
    refine ⟨k, ?_⟩
    by_contra hne
    have hz : g k t = e i 1 := Subtype.ext (by rw [hgv, hkt])
    exact disjoint_left.mp (hdisj hne)
      (show g k t ∈ range (e (τ0 k)) from ⟨standardBoundaryCircle (φ k t), (hlift k t).symm⟩)
      ⟨1, hz.symm⟩
  refine ⟨Equiv.ofBijective τ0 ⟨hτinj, hτsurj⟩, fun k => ⟨φ k, deriv (φ k), ε k, hε k,
    hshift k, fun t => ((hsmooth k).differentiable (by simp) t).hasDerivAt,
    (hsmooth k).continuous_deriv (by simp), hpos k, fun t => ?_⟩⟩
  exact (Subtype.ext (hgv k t).symm).trans (hlift k t)

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.reparam17
