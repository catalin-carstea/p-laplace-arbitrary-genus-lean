import WolffFullDiscRemainderChartData
import WolffFullDiscRadialScaled
import WolffPreparedRemainderIntrinsicReads
import WolffRoughFluxPiolaResidual
import Proof.WolffFiniteParametricRemainderBounds

noncomputable section

set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 270000
set_option backward.isDefEq.respectTransparency false

open Filter Function Matrix MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ContDiff ENNReal Manifold Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)
local notation "Vol" => (volume : Measure E)
local notation "Mat" => (Fin 2 × Fin 2)

variable {M ι P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype ι]

universe v

/-- Produce the actual inside-chart remainder data from the same prepared
scalar, physical conductivity and literal moving sheet. Only the protected
full-disc cover itself is supplied at the working wavelength. -/
theorem exists_preparedFullDiscRemainderChartData
    {p : ℝ} (hp : 1 < p)
    {e : ι → OpenPartialHomeomorph M E} {K : ι → Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {n : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V n)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (hK : ∀ i, IsCompact (K i)) (hKT : ∀ i, K i ⊆ (e i).target)
    (T : ι → Opens E) (hTK : ∀ i, (T i : Set E) ⊆ K i)
    (F : ℝ → ι → E ≃ₜ E) (g : ℝ → ι → OpenPartialHomeomorph M E)
    {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hInverse : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ((g h i).symm : E → M) = (e i).symm ∘ (F h i).symm)
    (hInvDiff : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ ∞ ((F h i).symm : E → E))
    (hInvJet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ∀ x ∈ F h i '' (T i : Set E),
      ‖iteratedFDeriv ℝ 1 ((F h i).symm : E → E) x‖ ≤ A ∧
      h * ‖iteratedFDeriv ℝ 2 ((F h i).symm : E → E) x‖ ≤ A ∧
      h^2 * ‖iteratedFDeriv ℝ 3 ((F h i).symm : E → E) x‖ ≤ A) :
    let Φ (h : ℝ) := globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y))
    let u (h : ℝ) := ambientApproximateProfile h κ a V
    let Jaco (h : ℝ) := intrinsicAdaptedJacobian κ (Φ h)
    (∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h)) →
    ∃ η H A₀ : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ H ∧ 0 ≤ A₀ ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ i (Ω : Opens E), (Ω : Set E) ⊆ F h i '' (T i : Set E) →
      ∀ (β : Type v) [Fintype β] (R : WolffAffineRemainderCover Ω h β) (N : ℕ),
      (∀ j, R.rescaled j = discHalfDiscModel 0 2 false) → R.overlap ≤ N →
      Nonempty (FullDiscRemainderChartData (U := Ω) (h := h) H A₀ N β
        (intrinsicNormalizedBackground h κ (Φ h) (u h) ∘ (g h i).symm) adaptedCoordinateFrame
        (fun k y => (Jaco h ((g h i).symm y))ᵀ k.1 k.2)
        (fun k y => (γ ((g h i).symm y) * (Jaco h ((g h i).symm y)).det⁻¹) * Jaco h ((g h i).symm y) k.1 k.2)
        (fun y => (Real.sqrt (p-1) * γ ((g h i).symm y))⁻¹)) := by
  intro Φ u Jaco hΦ
  let inv (h : ℝ) (i : ι) : E → E := (F h i).symm
  let S (h : ℝ) (i : ι) : Set E := F h i '' (T i : Set E)
  have hS (h : ℝ) (_ : h ∈ Ioc (0 : ℝ) ε) (i : ι) : IsOpen (S h i) :=
    (F h i).isOpenMap _ (T i).isOpen
  have hInv (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (i : ι) :
      ContDiff ℝ ∞ (inv h i) ∧ MapsTo (inv h i) (S h i) (K i) ∧
      ∀ x ∈ S h i,
        ‖iteratedFDeriv ℝ 1 (inv h i) x‖ ≤ A ∧
        h * ‖iteratedFDeriv ℝ 2 (inv h i) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (inv h i) x‖ ≤ A := by
    refine ⟨hInvDiff h hh i, ?_, hInvJet h hh i⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa only [inv, Homeomorph.symm_apply_apply] using hTK i hx
  obtain ⟨εc, C, hεc, hεcε, hC, hCoeff⟩ :=
    exists_finite_parametricRemainderCoefficient_reads hp (Real.sqrt_pos.2 (sub_pos.mpr hp))
      (fun i => (Q i).B) (fun i => (Q i).Θ) (fun i => (Q i).Γ)
      (fun i => (Q i).smooth_B) (fun i => (Q i).smooth_Θ) (fun i => (Q i).smooth_Γ)
      (fun i => (Q i).positive_Γ) K hK inv S hε hε₁ hA hS hInv
  let Y := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  obtain ⟨εa, B, hεa, _, hB, hBack⟩ :=
    exists_finite_parametricProfile_scaledRead hp (fun i => (Q i).B) (fun i => (Q i).Θ)
      (fun i => (Q i).W) (fun _ j _ => chartAxis j) (fun i => (Q i).smooth_B)
      (fun i => (Q i).smooth_Θ) (fun i => (Q i).smooth_W) (fun _ _ => contDiff_const)
      (fun i => (Q i).leading) (fun i => (Q i).periodic) K hK inv S hε hε₁ hA hS hInv
  let H := max 1 C
  let A₀ := B + lpNorm (fun _ : E => B) 2 ((Vol).restrict (discHalfDiscModel 0 2 false))
  refine ⟨min εc εa, H, A₀, lt_min hεc hεa, (min_le_left ..).trans hεcε,
    zero_le_one.trans (le_max_left ..), add_nonneg hB lpNorm_nonneg, ?_⟩
  intro h hh i Ω hΩ β _ R N hShape hOverlap
  have hhC : h ∈ Ioc (0 : ℝ) εc := ⟨hh.1, hh.2.trans (min_le_left ..)⟩
  have hhB : h ∈ Ioc (0 : ℝ) εa := ⟨hh.1, hh.2.trans (min_le_right ..)⟩
  have hh₀ : h ∈ Ioc (0 : ℝ) ε := ⟨hh.1, hhC.2.trans hεcε⟩
  obtain ⟨f, hf, hfJet, hfRead⟩ := hCoeff h hhC
  let a₀ (x : E) := adaptedRelativeProfileCovector hp ((Q i).B.curry h) ((Q i).Θ.curry h)
    ((Q i).W.curry h) (fun j _ => chartAxis j) (h, fastPhaseGraph Y h (inv h i x))
  have ha₀ : ContDiff ℝ ∞ a₀ ∧ (∀ x ∈ S h i, 1/2 ≤ ‖a₀ x‖ ∧ ‖a₀ x‖ ≤ 3/2) ∧
      ∀ n ≤ 3, ∀ x ∈ S h i, h^n * ‖iteratedFDeriv ℝ n a₀ x‖ ≤ B := hBack h hhB i
  let P₀ (k : Mat) := f i (some (false,k))
  let W₀ (k : Mat) := f i (some (true,k))
  let q₀ := f i none
  have hc (k : Mat) : ContDiff ℝ ∞ (adaptedCoordinateFrame k) := by
    unfold adaptedCoordinateFrame
    exact contDiff_const
  have hcJet (k : Mat) (n : ℕ) (_ : n ≤ 3) (x : E) (_ : x ∈ Ω) :
      h^n * ‖iteratedFDeriv ℝ n (adaptedCoordinateFrame k) x‖ ≤ H := by
    unfold adaptedCoordinateFrame
    by_cases hn : n = 0
    · subst n
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      split <;> simp [H, hC]
    · simp only [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero, mul_zero]
      exact zero_le_one.trans (le_max_left ..)
  have hJets : WolffRescaledCoefficientJets R adaptedCoordinateFrame P₀ W₀ q₀ H :=
    WolffRescaledCoefficientJets.of_physical_scaled_bounds R hh.1.le hc
      (fun k => hf i (some (false,k))) (fun k => hf i (some (true,k))) (hf i none) hcJet
      (fun k n hn x hx => (hfJet i _ n hn x (hΩ hx)).trans (le_max_right ..))
      (fun k n hn x hx => (hfJet i _ n hn x (hΩ hx)).trans (le_max_right ..))
      (fun n hn x hx => (hfJet i _ n (hn.trans (by decide)) x (hΩ hx)).trans (le_max_right ..))
  have hRad := fullDisc_radialBackground_of_scaled hh.1 hB R hShape a₀ ha₀.1
    (fun x hx => ha₀.2.1 x (hΩ hx)) (fun n hn x hx => ha₀.2.2 n hn x (hΩ hx))
  have hRead (y : E) (hy : y ∈ Ω) :
      a₀ y = intrinsicNormalizedBackground h κ (Φ h) (u h) ((g h i).symm y) ∧
      γ ((g h i).symm y) = (Q i).Γ (inv h i y) ∧
      Jaco h ((g h i).symm y) = parametricAdaptedJacobian hp (Q i).B (Q i).Θ
        (h,inv h i y, (inv h i y) 1 / h) := by
    have hj : ((g h i).symm y : M) = (e i).symm (inv h i y) := congrFun (hInverse h hh₀ i) y
    have hyK := (hInv h hh₀ i).2.1 (hΩ hy)
    have hReads := (Q i).remainder_intrinsic_reads hh.1 κ hκ hImm (he i) (hKT i) hyK (hΦ h hh₀)
    have hPhase : fastPhaseGraph Y h (inv h i y) = (inv h i y, (inv h i y) 1 / h) := by
      refine Prod.ext rfl ?_
      change h⁻¹ * (inv h i y) 1 = (inv h i y) 1 / h
      rw [div_eq_mul_inv, mul_comm]
    rw [hj]
    refine ⟨?_, hReads.2.1, hReads.2.2⟩
    unfold a₀
    rw [hPhase]
    exact hReads.1.symm
  have hMem := ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet
  refine ⟨⟨R, hShape, hOverlap, a₀, adaptedCoordinateFrame, P₀, W₀, q₀,
    hJets, hRad, hMem.mono (fun y hy => (hRead y hy).1), fun _ => EventuallyEq.rfl, ?_, ?_, ?_⟩⟩
  · intro k
    filter_upwards [hMem] with y hy
    rw [(hRead y hy).2.2]
    exact (hfRead i y (hΩ hy)).2.1 k.1 k.2
  · intro k
    filter_upwards [hMem] with y hy
    rw [(hRead y hy).2.1, (hRead y hy).2.2]
    exact (hfRead i y (hΩ hy)).2.2 k.1 k.2
  · filter_upwards [hMem] with y hy
    rw [(hRead y hy).2.1]
    exact (hfRead i y (hΩ hy)).1

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedFullDiscRemainderChartData
