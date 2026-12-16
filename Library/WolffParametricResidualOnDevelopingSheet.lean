import WolffResidualOnDevelopingSheet

noncomputable section
open Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The cutoff profile on a developing sheet has the same wavelength
residual as the ambient recursion. -/
theorem diagonalProfileResidual_eq_on_developingSheet
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source) (heInt : e.source ⊆ (I).interior M)
    (a : M → P) (ha : ContMDiff I 𝓘(ℝ, P) ∞ a)
    (Y : Fin 2 → P → P) (hY : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (Y k))
    (hFrame : ∀ k x, x ∈ e.source →
      mfderiv I 𝓘(ℝ, P) a x (surfaceDevelopingDualVector κ k x) = Y k (a x))
    (p : ℝ) (J : E → E) (ℓ : P → Fin 2 → ℝ) (ℓ' : E → Fin 2 → ℝ)
    (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (W : ℝ × (ℝ × (E × ℝ)) → ℝ) (x : E) (hx : x ∈ e.target) (s : ℝ)
    (hℓ : ℓ' x = ℓ (a (e.symm x)))
    (hW : ∀ h : ℝ, W =ᶠ[𝓝 (h,h,x,s)]
      (fun z => V (z.1,z.2.1,a (e.symm z.2.2.1),z.2.2.2))) :
    (fun h => jointProfileResidual p J ℓ' wolffDevelopedProfileDirection (W.curry h) (h,x,s)) =
      fun h => jointProfileResidual p J ℓ (profileProductDirections Y) (V.curry h) (h,a (e.symm x),s) := by
  funext h
  let r := a ∘ e.symm
  let u (z : E × ℝ) : ℝ × (ℝ × (E × ℝ)) := (h,h,z)
  have hu : Tendsto u (𝓝 (x,s)) (𝓝 (h,h,x,s)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hGerm : (fun z : E × ℝ => W (h,h,z)) =ᶠ[𝓝 (x,s)]
      (fun z => V (h,h,r z.1,z.2)) := hu.eventually (hW h)
  have hJet := profileJetOf_congr_of_eventuallyEq wolffDevelopedProfileDirection hGerm
  have hVs : ContDiff ℝ (⊤ : ℕ∞) (V.curry h) := hV.comp (contDiff_const.prodMk contDiff_id)
  let V₀ (z : ℝ × (E × ℝ)) := V (h,z.1,r z.2.1,z.2.2)
  have heq := congrFun (jointProfileResidual_eq_on_developingSheet c hc hCov
    κ hκ hImm e he heInt a ha Y hY hFrame p J ℓ (V.curry h) hVs x hx s) h
  calc
    _ = jointProfileResidual p J (ℓ ∘ r) wolffDevelopedProfileDirection V₀ (h,x,s) := by
      change profileResidualJet p J (ℓ' x) h (profileJetOf wolffDevelopedProfileDirection
        (fun z => W (h,h,z)) (x,s)) = profileResidualJet p J (ℓ (r x)) h
          (profileJetOf wolffDevelopedProfileDirection (fun z => V (h,h,r z.1,z.2)) (x,s))
      rw [hJet,hℓ]
      rfl
    _ = _ := heq

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.diagonalProfileResidual_eq_on_developingSheet
