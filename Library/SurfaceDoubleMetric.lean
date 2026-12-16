import SurfaceDoubleAmbientMap
import CompleteTangentMetric
import SurfaceMetricExtensionSmooth

noncomputable section

open Set Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty (Boundary M)]
  [RiemannianBundle (TangentSpace HS : M → Type _)]
  [IsContMDiffRiemannianBundle HS ∞ EM (TangentSpace HS : M → Type _)]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The actual smooth double has a global positive metric whose exact
pullback along the closed front is the original metric, including at the seam. -/
theorem exists_metric_pullback_front (d : Data M) :
    ∃ g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _),
      ∀ x v w, g.inner (front d x) (mfderiv HS I₂ (front d) x v)
          (mfderiv HS I₂ (front d) x w) = inner ℝ v w := by
  classical
  obtain ⟨Q, W, hW, hfrontW, hQ, hSym, hPos, hPull⟩ := d.exists_smoothMetricExtension
  let : Nonempty d.Space := ⟨d.inclusion (Classical.choice ‹Nonempty (Boundary M)›).val⟩
  have hloc : IsLocalDiffeomorphOn I₂ I₂ ∞ (ambientMap d) W :=
    fun z ↦ ambientMap_isLocalDiffeomorph d z.val
  let e : PartialDiffeomorph I₂ I₂ d.Space (Space d) ∞ :=
    hloc.partialDiffeomorphOfInjOn hW (ambientMap_injective d).injOn
  have hsource : e.source = W := rfl
  have hforward : ⇑e = ambientMap d := rfl
  have hxSource (x : M) : d.inclusion x ∈ e.source :=
    hsource ▸ hfrontW (mem_range_self x)
  have hx (x : M) : front d x ∈ e.target := by
    have hn := e.map_source (hxSource x)
    rw [hforward, ambientMap_inclusion] at hn
    exact hn
  have hInv (x : M) : e.symm (front d x) = d.inclusion x := by
    have he := e.left_inv (hxSource x)
    rwa [hforward, ambientMap_inclusion] at he
  let R (z : Space d) : BilinearFiber I₂ z :=
    let D := mfderiv I₂ I₂ e.symm z
    (ContinuousLinearMap.precomp ℝ D).comp ((Q (e.symm z)).comp D)
  have hR : ContMDiffOn I₂ ((𝓡 2).prod 𝓘(ℝ, BilinearModel EM)) ∞
      (fun z ↦ TotalSpace.mk' (BilinearModel EM) z (R z)) e.target := by
    intro z hz
    exact (Bundle.contMDiffAt_bilinearForm_pullback
      (hQ.contMDiffAt (x := e.symm z))
      (e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hz))).contMDiffWithinAt
  have hRapply (z : Space d) (v w : TangentSpace I₂ z) :
      R z v w = Q (e.symm z) (mfderiv I₂ I₂ e.symm z v) (mfderiv I₂ I₂ e.symm z w) := rfl
  have hRs (z : Space d) (hz : z ∈ e.target) (v w : TangentSpace I₂ z) :
      R z v w = R z w v := by
    rw [hRapply, hRapply]
    exact hSym _ _ _
  have hRp (z : Space d) (hz : z ∈ e.target) (v : TangentSpace I₂ z) (hv : v ≠ 0) :
      0 < R z v v := by
    rw [hRapply]
    apply hPos (e.symm z) (hsource ▸ e.map_target hz)
    apply (map_ne_zero_iff _ _).2 hv
    exact ((e.symm.isLocalDiffeomorphAt _ _ _ hz).isInvertible_mfderiv (by simp)).injective
  obtain ⟨g, hg⟩ := exists_completedTangentMetric (range (front d)) e.target
    (isCompact_range (continuous_front d)) e.open_target (by rintro _ ⟨x, rfl⟩; exact hx x)
    R hR hRs hRp
  refine ⟨g, fun x v w ↦ ?_⟩
  rw [hg (front d x) (mem_range_self x), hRapply]
  have hd : mfderiv HS I₂ d.inclusion x =
      (mfderiv I₂ I₂ e.symm (front d x)).comp (mfderiv HS I₂ (front d) x) := by
    have heq : e.symm ∘ front d = d.inclusion := funext hInv
    rw [← heq]
    exact mfderiv_comp x
      ((e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds (hx x))).mdifferentiableAt (by simp))
      ((smooth_sheet d false).mdifferentiableAt (by simp))
  rw [hInv x]
  have hh := hPull x v w
  rw [hd] at hh
  exact hh

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.exists_metric_pullback_front
