import WolffPreparedPhysicalReadsFamily
import WolffFinitePreparedCoefficients
import WolffIntrinsicAdjointBounds
import WolffMovingWindowGeometry
import Proof.WolffSmoothFlux
import WolffActualPreparedRescaledBounds

noncomputable section

open Filter Function Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Bound the actual intrinsic adjoint errors using the prepared
coefficients on the entire physical inverse domain. -/
theorem exists_preparedAdjointErrors
    {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    {a : M → P} (γ : M → ℝ) (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (K : ι → Set E) (U : ι → Opens E) (hUK : ∀ i, (U i : Set E) ⊆ K i)
    (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ (e i).target)
    (O : Set M) (hO : O ⊆ ⋃ i, (e i).symm '' (U i : Set E))
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N)
    (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    (Φ : ℝ → M → E) {ε A₀ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA₀ : 1 ≤ A₀)
    (hU : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IR ∞ (ambientApproximateProfile h κ a V))
    (hQpos : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, 0 < (intrinsicAdaptedJacobian κ (Φ h) x).det)
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hΦImm : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hΦEq : ∀ h ∈ Ioc (0 : ℝ) ε, Φ h =
      globalModulatedDeveloping hp h κ (fun x => b (h,a x)) (fun x => θ (h,a x)))
    (hG : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (g h i) (Φ h) (g h i).source)
    (hGInt : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).source ⊆ (HS).interior M)
    (hInverse : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hTarget : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, (g h i).target = F h i '' (U i : Set E))
    (hSmooth : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hJet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ x ∈ F h i '' (U i : Set E),
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
        h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A₀) :
    let B (i : ι) (h : ℝ) := modulatedPrincipalCoefficient hp ((Q i).B.curry h)
      ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) h (F h i).symm
    let ℓ (i : ι) (h : ℝ) (x : E) (j : Fin 2) :=
      fderiv ℝ ((Real.log ∘ (Q i).Γ) ∘ (F h i).symm) x (chartAxis j)
    let u (h : ℝ) := ambientApproximateProfile h κ a V
    ∃ (Jprincipal : E → E) (η W C₄ : ℝ),
      ContDiff ℝ ∞ Jprincipal ∧
      (∀ v, (1/4 : ℝ) < ‖v‖ → Jprincipal =ᶠ[𝓝 v] radialPFlux p) ∧
      0 < η ∧ η ≤ ε ∧ 0 ≤ W ∧ 0 ≤ C₄ ∧
      ∀ h ∈ Ioc (0 : ℝ) η,
        let A (x : M) := intrinsicPhysicalPrincipal (Real.sqrt (p-1)) h Jprincipal κ (Φ h) (u h) x
        let ℓ₀ := intrinsicPhysicalLogDerivative (Φ h) γ
        let D := surfaceDevelopingDualDerivative (Φ h)
        let E₀ := physicalPrincipalDifference h (fun i j x => A x i j)
        (∀ i, EqOn (B i h) (A ∘ (g h i).symm) (g h i).target ∧
          ∀ j, EqOn (fun x => ℓ i h x j) (ℓ₀ j ∘ (g h i).symm) (g h i).target) ∧
        (∀ i q, q ∈ K i → (1/2 : ℝ) ≤ ‖adaptedRelativeProfileCovector hp ((Q i).B.curry h)
          ((Q i).Θ.curry h) ((Q i).W.curry h) (fun j _ => chartAxis j) (h,q,q 1/h)‖) ∧
        (∀ i q, MapsTo (affineDilation q h) (ball 0 3) (g h i).target →
          let T := affineDilation q h
          let B' := A ∘ (g h i).symm
          let L (j : Fin 2) := fun z => ℓ i h z j
          LocalRescaledDriftBounds 3 (1/2) (3/2) C₄ C₄ C₄ C₄ C₄
            (physicalChartTransposePrincipalL B' ∘ T)
            (fun y => h • physicalChartDivergenceDrift p h B' L (T y))
            (fun y => h^2 * physicalChartMass p h B' L (T y))) ∧
        ∀ x ∈ O, (∀ i j, |h * E₀ i j x| ≤ W*h) ∧
          (∀ j, |h * correctionAdjointDriftFactor p (fun i k => E₀ i k x)
            (A x) (fun k i j => D k (fun z => A z i j) x) (fun i => ℓ₀ i x) j| ≤ W*h) ∧
          |h * correctionAdjointMassFactor p h (fun i j => E₀ i j x) (A x)
            (fun k i j => D k (fun z => A z i j) x) (fun i => ℓ₀ i x) (fun k i => D k (ℓ₀ i) x)| ≤ W*h := by
  intro B ℓ u
  obtain ⟨η,C,D,hη,hηε,hC,hD,hAnn,hPrincipal,hLog⟩ :=
    exists_finite_preparedChartCoefficientBounds Q U hK hUK F hε hε₁ hA₀ hSmooth hJet
  have hDom {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) η) : h ∈ Ioc (0 : ℝ) ε :=
    ⟨hh.1,hh.2.trans hηε⟩
  obtain ⟨Jprincipal,hJ,hJGerm⟩ := @exists_smooth_radialPFlux_extension E _ _ _ p (1/4) (by norm_num)
  let A (h : ℝ) (i j : Fin 2) (x : M) :=
    intrinsicPhysicalPrincipal (Real.sqrt (p-1)) h Jprincipal κ (Φ h) (u h) x i j
  let ℓ₀ (h : ℝ) := intrinsicPhysicalLogDerivative (Φ h) γ
  have hRead := preparedPhysicalReads_family hp c hc hCov κ hκ hImm γ hγ hγpos e he
    K (fun i => U i) hUK hKT Q F g Φ (ε := η) (fun h hh => hΦ h (hDom hh))
    (fun h hh => hΦImm h (hDom hh)) (fun h hh => hΦEq h (hDom hh)) (fun h hh => hG h (hDom hh))
    (fun h hh => hGInt h (hDom hh)) (fun h hh => hInverse h (hDom hh))
    (fun h hh => hTarget h (hDom hh)) Jprincipal hJGerm hAnn
  have hCscale : Real.sqrt (p-1) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hp)).ne'
  have ha (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) (i j : Fin 2) :
      ContMDiff HS IR ∞ (A h i j) :=
    intrinsicPhysicalPrincipal_smooth (Real.sqrt (p-1)) h hCscale Jprincipal hJ κ (Φ h) (u h)
      hκ hImm (hΦ h (hDom hh)) (hU h (hDom hh)) (hQpos h (hDom hh)) i j
  have hℓ (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) (i : Fin 2) :
      ContMDiff HS IR ∞ (ℓ₀ h i) :=
    intrinsicPhysicalLogDerivative_smooth (Φ h) γ (hΦ h (hDom hh)) (hΦImm h (hDom hh)) hγ hγpos i
  have hCover (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) (x : M) (hx : x ∈ O) :
      ∃ i q, q ∈ F h i '' (U i : Set E) ∧ (g h i).symm q = x :=
    exists_movingWindow_cover_read e (g h) (F h) (hInverse h (hDom hh)) rfl x (hO hx)
  have hBRead (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) (k : ι) (i j : Fin 2) :
      EqOn (A h i j ∘ (g h k).symm) (fun q => B k h q i j) (g h k).target :=
    fun q hq => congrArg (fun X : Mat₂ => X i j) ((hRead h hh k).1 hq).symm
  obtain ⟨W,hW,hErrors⟩ := exists_intrinsicPhysicalAdjointError_bound c hc hCov p Φ A ℓ₀ g
    B ℓ (fun k h => F h k '' (U k : Set E)) O (hηε.trans hε₁) hC hD
    (fun h hh => hΦ h (hDom hh)) (fun h hh => hΦImm h (hDom hh)) ha hℓ
    (fun h hh => hG h (hDom hh)) (fun h hh => hGInt h (hDom hh))
    (fun h hh k => le_of_eq (hTarget h (hDom hh) k).symm) hCover hBRead
    (fun h hh k i => ((hRead h hh k).2 i).symm)
    (fun k h hh i j x hx n hn => hPrincipal h hh k i j x hx n (hn.trans (by decide)))
    (fun k h hh x hx => hLog h hh k x hx)
  have hβ (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) (i : ι) :
      ContDiffOn ℝ ∞ ((F h i).symm : E → E) (g h i).target ∧
      MapsTo (F h i).symm (g h i).target (K i) ∧
      ∀ x ∈ (g h i).target, ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
        h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A₀ ∧
        h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A₀ := by
    rw [hTarget h (hDom hh) i]
    refine ⟨(hSmooth h (hDom hh) i).contDiffOn,?_,hJet h (hDom hh) i⟩
    rintro _ ⟨q,hq,rfl⟩
    rw [(F h i).symm_apply_apply]
    exact hUK i hq
  obtain ⟨η₄,C₄,hη₄,hη₄η,hC₄,hDirect⟩ := exists_actualPreparedRescaledBounds Q hK
    c hc hCov Φ g u κ hκ hImm Jprincipal hJ (fun h i => (F h i).symm) (fun h i => (g h i).target)
    hη (hηε.trans hε₁) hA₀ (fun h hh => hΦ h (hDom hh)) (fun h hh => hΦImm h (hDom hh))
    (fun h hh => hU h (hDom hh)) (fun h hh => hQpos h (hDom hh))
    (fun h hh => hG h (hDom hh)) (fun h hh => hGInt h (hDom hh))
    (fun h _ i => ⟨(g h i).open_target,subset_rfl⟩) hβ
    (by norm_num : (2 : ℝ) < 3) (fun h hh i => ((hRead h hh i).1).symm)
  have hSmall {h : ℝ} (hh : h ∈ Ioc (0 : ℝ) η₄) : h ∈ Ioc (0 : ℝ) η :=
    ⟨hh.1,hh.2.trans hη₄η⟩
  exact ⟨Jprincipal,η₄,W,C₄,hJ,hJGerm,hη₄,hη₄η.trans hηε,hW,hC₄,
    fun h hh => ⟨hRead h (hSmall hh),hAnn h (hSmall hh),hDirect h hh,hErrors h (hSmall hh)⟩⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedAdjointErrors
