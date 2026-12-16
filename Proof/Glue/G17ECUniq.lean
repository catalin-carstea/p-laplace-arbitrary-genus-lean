import Proof.Glue.G17ECPremises
import Proof.Glue.G17ECUnPos

/-!
# Endpoint clauses for Theorem 1.7: uniqueness of the current density (`CurrentUniqueness17`)

Two continuous periodic currents `J₁`, `J₂` on the boundary curves with equal pairings against
every smooth boundary test are equal: apply `nonpos_of_pairing` (in `G17ECUnPos`) to `J₁ - J₂`
and to `J₂ - J₁`.
-/

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

set_option autoImplicit false

namespace PLaplaceGenus.EndpointClauses17

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

/-- **`CurrentUniqueness17`.** -/
theorem currentUniqueness17 : CurrentUniqueness17 := by
  intro M _ _ _ _ _ ι κ _ c hc hcover γ dens hyp hγboundary
  let _ : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
  intro J₁ J₂ h₁ h₂ hp₁ hp₂ hpair
  obtain ⟨hγ, hγperiodic, hγinj, -, -, hdens, -, hdenspos⟩ := hyp
  have hγc : ∀ k, Continuous (γ k) := fun k => (hγ k).continuous
  have hdc : ∀ k, Continuous (dens k) := fun k => (hdens k).continuous
  have hlin : ∀ (A B : κ → ℝ → ℝ), (∀ k, Continuous (A k)) → (∀ k, Continuous (B k)) →
      ∀ φ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯,
        ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * (A k t - B k t) * dens k t =
          (∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * A k t * dens k t) -
            ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * B k t * dens k t := by
    intro A B hA hB φ
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hφc : Continuous fun t => φ ⟨γ k t, hγboundary k t⟩ :=
      φ.contMDiff.continuous.comp ((hγc k).subtype_mk _)
    have iA : Continuous fun t => φ ⟨γ k t, hγboundary k t⟩ * A k t * dens k t :=
      (hφc.mul (hA k)).mul (hdc k)
    have iB : Continuous fun t => φ ⟨γ k t, hγboundary k t⟩ * B k t * dens k t :=
      (hφc.mul (hB k)).mul (hdc k)
    rw [← intervalIntegral.integral_sub (iA.intervalIntegrable 0 1) (iB.intervalIntegrable 0 1)]
    congr 1
    funext t
    ring
  have hle₁ := nonpos_of_pairing γ hγc hγperiodic hγinj hγboundary dens hdc hdenspos
    (fun k t => J₁ k t - J₂ k t) (fun k => (h₁ k).sub (h₂ k))
    (fun k t => by simp only [hp₁, hp₂])
    (fun φ => by rw [hlin J₁ J₂ h₁ h₂ φ, hpair φ, sub_self])
  have hle₂ := nonpos_of_pairing γ hγc hγperiodic hγinj hγboundary dens hdc hdenspos
    (fun k t => J₂ k t - J₁ k t) (fun k => (h₂ k).sub (h₁ k))
    (fun k t => by simp only [hp₁, hp₂])
    (fun φ => by rw [hlin J₂ J₁ h₂ h₁ φ, hpair φ, sub_self])
  funext k t
  have a := hle₁ k t
  have b := hle₂ k t
  linarith

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.currentUniqueness17
