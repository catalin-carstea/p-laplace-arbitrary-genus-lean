import WolffPreparedRescaledFamily
import WolffIntrinsicPhysicalCoefficients
import WolffDevelopingBranchSmooth

noncomputable section

open Function Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The intrinsic principal on the moving inverse sheets has the uniform
rescaled bounds of the prepared profiles. -/
theorem exists_actualPreparedRescaledBounds
    {p : ℝ} {hp : 1 < p} {e : ι → OpenPartialHomeomorph M E} {K : ι → Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N)
    (hK : ∀ i, IsCompact (K i))
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (Φ : ℝ → M → E) (g : ℝ → ι → OpenPartialHomeomorph M E) (u : ℝ → M → ℝ)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (Jprincipal : E → E) (hJprincipal : ContDiff ℝ ∞ Jprincipal)
    (β : ℝ → ι → E → E) (S : ℝ → ι → Set E) {ε A : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hΦImm : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hu : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IR ∞ (u h))
    (hPos : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, 0 < (intrinsicAdaptedJacobian κ (Φ h) x).det)
    (hg : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (g h i) (Φ h) (g h i).source)
    (hInt : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).source ⊆ (HS).interior M)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, IsOpen (S h i) ∧ S h i ⊆ (g h i).target)
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiffOn ℝ ∞ (β h i) (S h i) ∧
      MapsTo (β h i) (S h i) (K i) ∧ ∀ x ∈ S h i,
        ‖iteratedFDeriv ℝ 1 (β h i) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h i) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h i) x‖ ≤ A)
    {R : ℝ} (hR : 2 < R) :
    let B (h : ℝ) (i : ι) := intrinsicPhysicalPrincipal (Real.sqrt (p-1)) h Jprincipal κ (Φ h) (u h) ∘
      (g h i).symm
    let L (h : ℝ) (i : ι) (j : Fin 2) := physicalChartPartial j ((Real.log ∘ (Q i).Γ) ∘ β h i)
    (∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (B h i)
      (modulatedPrincipalCoefficient hp ((Q i).B.curry h) ((Q i).Θ.curry h)
        ((Q i).W.curry h) (fun j _ => chartAxis j) h (β h i)) (S h i)) →
    ∃ η C : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ C ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ i q, MapsTo (affineDilation q h) (ball 0 R) (S h i) →
        let T := affineDilation q h
        LocalRescaledDriftBounds R (1/2) (3/2) C C C C C
          (physicalChartTransposePrincipalL (B h i) ∘ T)
          (fun y => h • physicalChartDivergenceDrift p h (B h i) (L h i) (T y))
          (fun y => h^2 * physicalChartMass p h (B h i) (L h i) (T y)) := by
  intro B L hRead
  have hC : Real.sqrt (p-1) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
  have hB (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) (j k : Fin 2) :
      ContDiffOn ℝ ∞ (fun q => B h i q j k) (S h i) := by
    have hEntry := intrinsicPhysicalPrincipal_smooth (Real.sqrt (p-1)) h hC Jprincipal hJprincipal
      κ (Φ h) (u h) hκ hImm (hΦ h hh) (hu h hh) (hPos h hh) j k
    exact (contDiffOn_developingBranch_read c hc hCov (Φ h) (hΦ h hh) (hΦImm h hh)
      (g h i) (hg h hh i) (hInt h hh i) _ hEntry).mono (hS h hh i).2
  exact exists_preparedRescaledFamily Q hK β S hε hε₁ hA
    (fun h hh i => (hS h hh i).1) hβ B hB hRead hR

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_actualPreparedRescaledBounds
