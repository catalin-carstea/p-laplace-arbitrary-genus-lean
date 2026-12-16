import OpenFlowComponentCircle
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓘(ℝ, E₁)
local notation "Iℝ" => 𝓘(ℝ, ℝ)

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace E₁ N] [IsManifold I₁ ∞ N]

/-- Each component of a compact one-dimensional manifold with a
nowhere-zero smooth tangent field admits a periodic smooth traversal. The derivative
of the traversal is the given tangent field at the point reached. -/
theorem exists_boundaryComponentCircleFlow_of_nowhereZero
    (v : (x : N) → TangentSpace I₁ x)
    (hv : ContMDiff I₁ (I₁).tangent ∞ (fun x ↦ (⟨x,v x⟩ : TangentBundle I₁ N)))
    (hvn : ∀ x, v x ≠ 0) (x : N) :
    ∃ (p : ℝ) (_ : 0 < p) (e : AddCircle p ≃ₜ connectedComponent x) (Q : ℝ → N),
      ContMDiff Iℝ I₁ ∞ Q ∧
      (∀ t : ℝ, (e t : N) = Q t) ∧ Q 0 = x ∧
      ∀ t, HasMFDerivAt Iℝ I₁ Q t ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Q t))) := by
  have hv₁ := hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hcomplete := isCompleteVectorField_of_compactSpace hv₁
  let Φ := globalFlow v hv₁ hcomplete
  have hflow : ContMDiff ((Iℝ).prod I₁) I₁ ∞ (fun z : ℝ × N => Φ z.1 z.2) :=
    contMDiff_globalFlow_uncurry hcomplete (n := (⊤ : ℕ∞)) (by simp) hv
  have hopen (y : N) : IsOpenMap (fun t : ℝ => Φ t y) := by
    let Q (t : ℝ) := Φ t y
    have hQ : ContMDiff Iℝ I₁ ∞ Q := hflow.comp (contMDiff_id.prodMk contMDiff_const)
    have hI : IsMIntegralCurve Q v := isMIntegralCurve_globalFlow hv₁ hcomplete y
    have hld : IsLocalDiffeomorph Iℝ I₁ ∞ Q := by
      intro t
      apply isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
        hQ.contMDiffOn isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp)
      · rw [(hI t).mfderiv]
        intro a b hab
        change (show ℝ from a) • v (Q t) = (show ℝ from b) • v (Q t) at hab
        change (show ℝ from a) = (show ℝ from b)
        by_contra hn
        exact (smul_ne_zero (sub_ne_zero.mpr hn) (hvn (Q t)))
          (by rw [sub_smul, hab, sub_self])
      · simp
    exact hld.isOpenMap
  let _ : PerfectSpace N := ChartedSpace.perfectSpace (H := E₁)
  obtain ⟨p,hp,e,he⟩ := exists_componentCircle_of_open_flow Φ hopen x
  exact ⟨p,hp,e,fun t => Φ t x,hflow.comp (contMDiff_id.prodMk contMDiff_const),
    he,Φ.map_zero_apply x,isMIntegralCurve_globalFlow hv₁ hcomplete x⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundaryComponentCircleFlow_of_nowhereZero
