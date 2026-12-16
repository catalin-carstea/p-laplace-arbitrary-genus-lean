import WolffChartConductivityExtension
import WolffParametricDevelopingProfile
import WolffParametricResidualOnDevelopingSheet

noncomputable section

set_option maxHeartbeats 6200000

open Function Filter Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Protect the physical profile and conductivity on one true
developing sheet. The Euclidean cutoffs retain the actual wavelength
cancellation on the entire compact window. -/
theorem exists_preparedProfileSheet {p : ℝ} (hp : 1 < p)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    (heInt : e.source ⊆ (I).interior M)
    {K : Set E} (hK : IsCompact K) (hKT : K ⊆ e.target)
    (a : M → P) (ha : ContMDiff I 𝓘(ℝ,P) ∞ a)
    (γ : M → ℝ) (hγ : ContMDiff I IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (ℓ : P → Fin 2 → ℝ) (J : E → E)
    (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV₀ : ∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t))
    (hVper : ∀ t h x, Periodic (fun s => V (t,h,x,s)) (period p))
    (hFrame : ∀ i x, x ∈ e.source →
      mfderiv I 𝓘(ℝ,P) a x (surfaceDevelopingDualVector κ i x) = Y i (a x))
    (hLog : ∀ i x, x ∈ e.source →
      surfaceDevelopingDualDerivative κ i (Real.log ∘ γ) x = ℓ (a x) i)
    (N : ℕ)
    (hZero : ∀ x ∈ e.source, ∀ s n, n ≤ N →
      iteratedDeriv n (fun h =>
        jointProfileResidual p J ℓ (profileProductDirections Y) (V.curry h) (h,a x,s)) 0 = 0) :
    ∃ (L : Set E) (B Θ : ℝ × E → ℝ) (W : ℝ × (ℝ × (E × ℝ)) → ℝ) (Γ : E → ℝ),
      IsCompact L ∧ L ⊆ e.target ∧
      ContDiff ℝ (⊤ : ℕ∞) B ∧ ContDiff ℝ (⊤ : ℕ∞) Θ ∧ ContDiff ℝ (⊤ : ℕ∞) W ∧
      ContDiff ℝ ∞ Γ ∧ (∀ x, 0 < Γ x) ∧ ContDiff ℝ ∞ (wolffDevelopedLogConductivity Γ) ∧
      (∀ t, tsupport (B.curry t) ∪ tsupport (Θ.curry t) ⊆ L) ∧
      (∀ t, (W.curry t).curry 0 = modulatedLeadingProfile hp (B.curry t) (Θ.curry t)) ∧
      (∀ t h q, Periodic (fun s => W (t,h,q,s)) (period p)) ∧
      (∀ z : ℝ × E, z.2 ∈ K →
        (B =ᶠ[𝓝 z] fun w => b (w.1,a (e.symm w.2))) ∧
        (Θ =ᶠ[𝓝 z] fun w => θ (w.1,a (e.symm w.2)))) ∧
      (∀ z : ℝ × (ℝ × (E × ℝ)), z.2.2.1 ∈ K →
        W =ᶠ[𝓝 z] fun w => V (w.1,w.2.1,a (e.symm w.2.2.1),w.2.2.2)) ∧
      (∀ q ∈ K, Γ =ᶠ[𝓝 q] γ ∘ e.symm) ∧
      ∀ q ∈ K, ∀ s n, n ≤ N → iteratedDeriv n (fun h =>
        jointProfileResidual p J (wolffDevelopedLogConductivity Γ)
          wolffDevelopedProfileDirection (W.curry h) (h,q,s)) 0 = 0 := by
  let r := a ∘ e.symm
  have hr : ContDiffOn ℝ ∞ r e.target :=
    contDiffOn_developingBranch_vector_read c hc hCov κ hκ hImm e he heInt a ha
  obtain ⟨L,B,Θ,W,hL,hLT,hB,hΘ,hW,hS,hW₀,hWp,hBΘ,hWN⟩ :=
    exists_parametricProfile_on_developingWindow hp b θ V hb hθ hV hV₀ hVper r
      hK e.open_target hKT hr
  have hγr : ContDiffOn ℝ ∞ (γ ∘ e.symm) e.target :=
    contDiffOn_developingBranch_vector_read c hc hCov κ hκ hImm e he heInt γ hγ
  obtain ⟨G,Γ,_,hΓ,_,hΓexp,hΓlog,hΓRead⟩ :=
    exists_positive_chartConductivity_of_log hK e.open_target hKT (γ ∘ e.symm) hγr
      (fun q _ => hγpos (e.symm q))
  have hLogγ : ContMDiff I IR ∞ (Real.log ∘ γ) := by
    intro x
    exact ((Real.contDiffAt_log.mpr (hγpos x).ne').contMDiffAt).comp x hγ.contMDiffAt
  refine ⟨L,B,Θ,W,Γ,hL,hLT,hB,hΘ,hW,hΓ,
    fun x => (hΓexp x).symm ▸ Real.exp_pos _,hΓlog,hS,hW₀,hWp,hBΘ,hWN,fun q hq => (hΓRead q hq).2.1,?_⟩
  intro q hq s n hn
  have hqT := hKT hq
  have hℓ : wolffDevelopedLogConductivity Γ q = ℓ (a (e.symm q)) := by
    rw [(hΓRead q hq).2.2]
    funext i
    change fderiv ℝ ((Real.log ∘ γ) ∘ e.symm) q (chartAxis i) = _
    exact (fderiv_developingBranch_eq_dualDerivative c hc hCov κ hκ hImm e he heInt
      (Real.log ∘ γ) hLogγ hqT i).trans (hLog i (e.symm q) (e.map_target hqT))
  rw [diagonalProfileResidual_eq_on_developingSheet c hc hCov κ hκ hImm e he heInt
    a ha Y hY hFrame p J ℓ (wolffDevelopedLogConductivity Γ) V hV W q hqT s hℓ
    (fun h => hWN (h,h,q,s) hq)]
  exact hZero (e.symm q) (e.map_target hqT) s n hn

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedProfileSheet
