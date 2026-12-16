import Proof.Glue.G17Winding
import BoundaryCirclePeriod
import BoundaryCapParametrizationDiffeomorph

/-!
# Endpoint clauses for Theorem 1.7: smooth lifts of closed curves through a boundary circle

For a smooth injective local diffeomorphism `e : Circle → N` into a one-manifold and a smooth
`1`-periodic curve `g` meeting `range e`, there is a smooth `φ : ℝ → ℝ` with
`g t = e (standardBoundaryCircle (φ t))` and `φ (t + 1) = φ t + n` for an integer `n`.
-/

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.EndpointClauses17

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

/-- The standard loop is a local diffeomorphism. -/
theorem isLocalDiffeomorph_standardBoundaryCircle :
    IsLocalDiffeomorph IR I₁ ∞ standardBoundaryCircle := by
  have hexp : IsLocalDiffeomorph IR I₁ ∞ Circle.exp := by
    intro t
    apply isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
      contMDiff_circleExp.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp)
    · exact injective_mfderiv_circleExp t
    · simp
  let S : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi) (by positivity)).toContinuousLinearEquiv
  have hS : IsLocalDiffeomorph IR IR ∞ S := S.toDiffeomorph.isLocalDiffeomorph
  have hcomp : standardBoundaryCircle = Circle.exp ∘ S := by
    funext t
    rfl
  rw [hcomp]
  exact fun x => (hS x).comp (hg := hexp (S x))

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E₁ N]

/-- **Smooth lift through a boundary circle.** -/
theorem exists_smooth_lift (e : Circle → N) (he : IsLocalDiffeomorph I₁ I₁ ∞ e)
    (hinj : Injective e) (g : ℝ → N) (hg : ContMDiff IR I₁ ∞ g)
    (hper : ∀ t, g (t + 1) = g t) (hmem : g 0 ∈ range e) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∃ n : ℤ, ∀ t, φ (t + 1) = φ t + n) ∧
      ∀ t, g t = e (standardBoundaryCircle (φ t)) := by
  have hec : Continuous e := he.contMDiff.continuous
  have hemb : Topology.IsClosedEmbedding e := hec.isClosedEmbedding hinj
  have hclopen : IsClopen (range e) := ⟨hemb.isClosed_range, he.isOpen_range⟩
  have hsub : range g ⊆ range e :=
    (isPreconnected_range hg.continuous).subset_isClopen hclopen ⟨g 0, mem_range_self 0, hmem⟩
  choose h hh using fun t => hsub (mem_range_self t)
  have hhc : Continuous h := by
    rw [hemb.isEmbedding.continuous_iff]
    have : e ∘ h = g := funext hh
    rw [this]
    exact hg.continuous
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  obtain ⟨a, ha⟩ := Circle.exp_surjective (h 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨h, hhc⟩ 0 a ha
  let φ : ℝ → ℝ := fun t => F t / (2 * Real.pi)
  have hφc : Continuous φ := F.continuous.div_const _
  have hsbc : ∀ t, standardBoundaryCircle (φ t) = h t := by
    intro t
    have h1 := congrFun hF t
    simp only [comp_apply, ContinuousMap.coe_mk] at h1
    rw [← h1]
    unfold standardBoundaryCircle
    congr 1
    simp only [φ]
    field_simp
  have hlift : ∀ t, g t = e (standardBoundaryCircle (φ t)) := fun t => by rw [hsbc, hh]
  -- integer shift
  have hshift : ∀ t, ∃ m : ℤ, φ (t + 1) - φ t = m := by
    intro t
    have heq : standardBoundaryCircle (φ (t + 1)) = standardBoundaryCircle (φ t) :=
      hinj (by rw [← hlift, ← hlift, hper])
    obtain ⟨m, hm⟩ := standardBoundaryCircle_eq_parameter_shift heq
    exact ⟨m, by rw [hm]; ring⟩
  have hdc : Continuous fun t => φ (t + 1) - φ t :=
    (hφc.comp (continuous_id.add continuous_const)).sub hφc
  obtain ⟨n, hn⟩ := hshift 0
  have hconst := Genus17.eq_of_continuous_intValued hdc hshift
  -- smoothness
  have hsm : ∀ t0, ContMDiffAt IR IR ∞ φ t0 := by
    intro t0
    have hFd : IsLocalDiffeomorphAt IR I₁ ∞ (e ∘ standardBoundaryCircle) (φ t0) :=
      (isLocalDiffeomorph_standardBoundaryCircle (φ t0)).comp (hg := he _)
    have hev : ∀ᶠ t in 𝓝 t0, φ t ∈ hFd.localInverse.target :=
      hφc.continuousAt.preimage_mem_nhds
        (hFd.localInverse.open_target.mem_nhds hFd.localInverse_mem_target)
    have heq : φ =ᶠ[𝓝 t0] (hFd.localInverse ∘ g) := by
      filter_upwards [hev] with t ht
      simp only [comp_apply]
      rw [hlift t]
      exact (hFd.localInverse_left_inv ht).symm
    have hG : ContMDiffAt I₁ IR ∞ hFd.localInverse (g t0) := by
      rw [hlift t0]
      exact hFd.contMDiffAt_localInverse
    exact (hG.comp t0 (hg t0)).congr_of_eventuallyEq heq
  refine ⟨φ, contDiff_iff_contDiffAt.mpr fun t => contMDiffAt_iff_contDiffAt.mp (hsm t),
    ⟨n, fun t => ?_⟩, hlift⟩
  have h1 : φ (t + 1) - φ t = φ (0 + 1) - φ 0 := hconst t
  linarith

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.exists_smooth_lift
