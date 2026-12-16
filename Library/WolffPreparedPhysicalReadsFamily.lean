import WolffPreparedPhysicalCoefficientRead

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Every moving chart reads the same intrinsic principal and log-weight
covector obtained from the actual prepared approximate solution. -/
theorem preparedPhysicalReads_family
    {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    {a : M → P} (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (K U : ι → Set E) (hUK : ∀ i, U i ⊆ K i) (hKT : ∀ i, K i ⊆ (e i).target)
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N)
    (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    (Φ : ℝ → M → E) {ε : ℝ}
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hΦImm : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hΦEq : ∀ h ∈ Ioc (0 : ℝ) ε, Φ h =
      globalModulatedDeveloping hp h κ (fun x => b (h,a x)) (fun x => θ (h,a x)))
    (hG : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (g h i) (Φ h) (g h i).source)
    (hGInt : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).source ⊆ (HS).interior M)
    (hInverse : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hTarget : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).target = F h i '' U i)
    (Jprincipal : E → E) (hJprincipal : ∀ v, (1/4 : ℝ) < ‖v‖ →
      Jprincipal =ᶠ[𝓝 v] radialPFlux p)
    (hAnn : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i q, q ∈ K i →
      (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp ((Q i).B.curry h)
        ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖) :
    let B (i : ι) (h : ℝ) := modulatedPrincipalCoefficient hp ((Q i).B.curry h)
      ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) h (F h i).symm
    let ℓ (i : ι) (h : ℝ) (x : E) (j : Fin 2) :=
      fderiv ℝ ((Real.log ∘ (Q i).Γ) ∘ (F h i).symm) x (chartAxis j)
    let u (h : ℝ) := ambientApproximateProfile h κ a V
    let A (h : ℝ) := intrinsicPhysicalPrincipal (Real.sqrt (p-1)) h Jprincipal κ (Φ h) (u h)
    let ℓ₀ (h : ℝ) := intrinsicPhysicalLogDerivative (Φ h) γ
    ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      EqOn (B i h) (A h ∘ (g h i).symm) (g h i).target ∧
      ∀ j, EqOn (fun x => ℓ i h x j) (ℓ₀ h j ∘ (g h i).symm) (g h i).target := by
  intro B ℓ u A ℓ₀ h hh i
  have hSmooth := hΦ h hh
  have hImm' := hΦImm h hh
  have hg := hG h hh i
  rw [hΦEq h hh] at hSmooth hImm' hg
  have hR := (Q i).physical_coefficient_reads hh.1 c hc hCov κ hκ hImm (he i) (hKT i)
    hγ hγpos (g h i) (F h i) (hInverse h hh i) (hGInt h hh i)
    (hUK i) (le_of_eq (hTarget h hh i).symm) hg hSmooth hImm'
    (by norm_num : (0 : ℝ) < 1/4) Jprincipal hJprincipal
    (fun q hq => (by norm_num : (1/4 : ℝ) < 1/2).trans_le (hAnn h hh i q (hUK i hq)))
  simpa only [A,B,ℓ,ℓ₀,u,hΦEq h hh,hTarget h hh i] using hR

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.preparedPhysicalReads_family
