import WolffDevelopingBranchDerivative
import WolffModulatedPhysicalRead
import Proof.WolffProfileJetNaturality

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The ambient recursive residual and the one read on an actual
developing sheet agree as functions of wavelength. -/
theorem jointProfileResidual_eq_on_developingSheet
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (heInt : e.source ⊆ (𝓡∂ 2).interior M)
    (a : M → P) (ha : ContMDiff I 𝓘(ℝ, P) ∞ a)
    (Y : Fin 2 → P → P) (hY : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (Y k))
    (hFrame : ∀ k x, x ∈ e.source →
      mfderiv I 𝓘(ℝ, P) a x (surfaceDevelopingDualVector κ k x) = Y k (a x))
    (p : ℝ) (J : E → E) (ℓ : P → Fin 2 → ℝ)
    (V : ℝ × (P × ℝ) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (x : E) (hx : x ∈ e.target) (s : ℝ) :
    let r := a ∘ e.symm
    (fun h => jointProfileResidual p J (ℓ ∘ r) wolffDevelopedProfileDirection
      (fun z => V (z.1,r z.2.1,z.2.2)) (h,x,s)) =
      fun h => jointProfileResidual p J ℓ (profileProductDirections Y) V (h,r x,s) := by
  intro r
  have hr : ContDiffOn ℝ ∞ r e.target :=
    contDiffOn_developingBranch_vector_read c hc hCov κ hκ hImm e he heInt a ha
  let S : Set (E × ℝ) := Prod.fst ⁻¹' e.target
  have hS : IsOpen (S : Set (E × ℝ)) := e.open_target.preimage continuous_fst
  let R (z : E × ℝ) : P × ℝ := (r z.1,z.2)
  have hR (z : E × ℝ) (hz : z ∈ S) :
      HasFDerivAt R
        (((fderiv ℝ r z.1).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
          (ContinuousLinearMap.snd ℝ E ℝ)) z := by
    have hAt := (hr.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
    exact (hAt.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt
  have hD (k : Fin 3) (z : E × ℝ) (hz : z ∈ S) :
      fderiv ℝ R z (wolffDevelopedProfileDirection k z) =
        profileProductDirections Y k (r z.1,z.2) := by
    rw [(hR z hz).fderiv,wolffDevelopedProfileDirection_eq_product]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · rw [show Fin.last 2 = 2 from rfl, profileProductDirections_fast,profileProductDirections_fast]
      change (fderiv ℝ r z.1 0, 1) = (0,1)
      rw [map_zero]
    · rw [profileProductDirections_slow,profileProductDirections_slow]
      change (fderiv ℝ r z.1 (chartAxis i), 0) = (Y i (r z.1),0)
      rw [show fderiv ℝ r z.1 (chartAxis i) =
          mfderiv I 𝓘(ℝ, P) a (e.symm z.1)
            (surfaceDevelopingDualVector κ i (e.symm z.1)) from
          fderiv_developingBranch_eq_mfderiv c hc hCov κ hκ hImm e he heInt a ha hz i,
        hFrame i _ (e.map_target hz)]
      rfl
  exact jointProfileResidual_pullback_eq p J ℓ (profileProductDirections Y)
    wolffDevelopedProfileDirection (profileProductDirections_smooth Y hY) V hV r S hS
    (fun z hz => (hR z hz).differentiableAt.differentiableWithinAt) hD (x,s) hx

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.jointProfileResidual_eq_on_developingSheet
