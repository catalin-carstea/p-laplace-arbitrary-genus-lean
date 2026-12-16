import SurfaceDevelopingDualCommute
import SurfaceDevelopingCarlemanSlab
import SurfaceDevelopingScaledPhase
import Proof.WolffCoframeAdjointEstimate

noncomputable section

set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [Fintype ι] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))
  {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)
local notation "A" => (surfaceDevelopingAffineTestEnd (O := O) κ hκ)
local notation "mulTest" => (surfaceSmoothMultiplyTestEnd (O := O))

include horient in
/-- The conjugated adjoint estimate on actual surface tests in the
adapted area. The smooth coefficient multipliers are the coefficients
of the perturbation after scaling both derivatives. -/
theorem surfaceDeveloping_conjugatedAdjoint_estimate
    (hdet : ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (p h L T₀ ε B : ℝ) (hp : 0 < p) (hh : 0 < h) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hε : |ε| = 1) (hT₀ : 0 ≤ T₀) (hslab : ∀ x ∈ O, |κ x 0| ≤ T₀)
    (hsmall : h * L * T₀ ≤ p / 4) (hShift : h * L * T₀ ≤ 1) (hShift' : h ^ 2 * L ≤ 1)
    (r₂ : Fin 2 → Fin 2 → M → ℝ) (r₁ : Fin 2 → M → ℝ) (r₀ : M → ℝ)
    (hr₂ : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₂ i j))
    (hr₁ : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₁ i))
    (hr₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r₀)
    (h₂ : ∀ i j x, x ∈ O → |r₂ i j x| ≤ B * h)
    (h₁ : ∀ i x, x ∈ O → |r₁ i x| ≤ B * h)
    (h₀ : ∀ x, x ∈ O → |r₀ x| ≤ B * h)
    (hAbs : (25 * B * (2 * (1 + (3 * p / 4) ^ 2 + (p - 2) ^ 2 / 4)) * (1 + 2 / p)) *
      (h + (Real.sqrt L)⁻¹) ≤ 1 / 4) (f : V) :
    let μ := surfaceDevelopingAreaMeasure c κ ρ
    letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
    let hInj := surfaceDevelopingTestAreaToLp_injective c hc κ hκ hImm ρ hρ hO
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    let X := D 0
    let Y := D 1
    let A₀ := A (ε * p / (2 * h)) L
    let freq := (p - 2) ^ 2 / (4 * h ^ 2)
    let S := X ^ 2 + Y ^ 2 + A₀ ^ 2 - freq • (1 : Module.End ℝ V)
    let K := (2 : ℝ) • (A₀ * X) - L • (1 : Module.End ℝ V)
    let d := surfaceDevelopingScaledPhaseShift (O := O) κ hκ h L
    let E₀ := (h ^ 2)⁻¹ • Wolff.coframePerturbation (fun i => h • D i - d i)
      (fun i j => mulTest (r₂ i j) (hr₂ i j)) (fun i => mulTest (r₁ i) (hr₁ i)) (mulTest r₀ hr₀)
    ‖f‖ ≤ (4 / p) * h * ‖((S + K) + E₀) f‖ := by
  intro μ
  let _ := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
  let hInj := surfaceDevelopingTestAreaToLp_injective c hc κ hκ hImm ρ hρ hO
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  let X := D 0
  let Y := D 1
  let A₀ := A (ε * p / (2 * h)) L
  let freq := (p - 2) ^ 2 / (4 * h ^ 2)
  let S := X ^ 2 + Y ^ 2 + A₀ ^ 2 - freq • (1 : Module.End ℝ V)
  let K := (2 : ℝ) • (A₀ * X) - L • (1 : Module.End ℝ V)
  let d := surfaceDevelopingScaledPhaseShift (O := O) κ hκ h L
  let E₀ := (h ^ 2)⁻¹ • Wolff.coframePerturbation (fun i => h • D i - d i)
    (fun i j => mulTest (r₂ i j) (hr₂ i j)) (fun i => mulTest (r₁ i) (hr₁ i)) (mulTest r₀ hr₀)
  change ‖f‖ ≤ (4 / p) * h * ‖((S + K) + E₀) f‖
  let d' := surfaceDevelopingScaledPhaseSecond (M := M) (O := O) h L
  let b := ε * p / (2 * h)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hPX := surfaceDevelopingDualTestEnd_affineCommutator c hc hcover κ hκ hImm hO b L 0
  have hXA : X * A₀ - A₀ * X = -L • 1 := by
    simpa only [eq_self, ite_true] using hPX
  have hYA : Commute Y A₀ :=
    surfaceDevelopingDualTestEnd_second_commute_affine c hc hcover κ hκ hImm hO b L
  have hYX : Commute Y X := surfaceDevelopingDualTestEnd_commute c hc hcover κ hκ hImm hO 1 0
  have hX := surfaceDevelopingDualTestEnd_skew c hc horient hcover κ hκ hImm ρ hρ hO hdet 0
  have hY := surfaceDevelopingDualTestEnd_skew c hc horient hcover κ hκ hImm ρ hρ hO hdet 1
  have hA₀ := surfaceSmoothMultiplyTestEnd_symmetric μ hInj _
    (contMDiff_surfaceDevelopingAffineCoefficient κ hκ b L)
  have hAup (v : V) : h * ‖A₀ v‖ ≤ (3 * p / 4) * ‖v‖ := by
    have hup (x : M) (hx : x ∈ O) : |surfaceDevelopingAffineCoefficient κ b L x| ≤ (3 * p / 4) / h :=
      (le_div_iff₀ hh).mpr (by
        rw [mul_comm]
        exact (affineCarlemanSlab p h L T₀ ε (κ x 0) hh hp.le hL₀ hε (hslab x hx) hsmall).2)
    have hn := surfaceSmoothMultiplyTestEnd_norm_le μ hInj _
      (contMDiff_surfaceDevelopingAffineCoefficient κ hκ b L) _ (by positivity) hup v
    calc
      h * ‖A₀ v‖ ≤ h * (((3 * p / 4) / h) * ‖v‖) := mul_le_mul_of_nonneg_left hn hh.le
      _ = (3 * p / 4) * ‖v‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hh.ne']
  have hFloor (v : V) : (p / (4 * h)) * ‖v‖ ≤ ‖A₀ v‖ := by
    apply surfaceSmoothMultiplyTestEnd_norm_floor μ hInj _
      (contMDiff_surfaceDevelopingAffineCoefficient κ hκ b L) _ (by positivity) ?_ v
    intro x hx
    have hlo := (affineCarlemanSlab p h L T₀ ε (κ x 0) hh hp.le hL₀ hε (hslab x hx) hsmall).1
    apply (div_le_iff₀ (show 0 < 4 * h by positivity)).mpr
    change p ≤ |b - L * κ x 0| * (4 * h)
    nlinarith only [hlo]
  have hfreq : h ^ 2 * |freq| ≤ (p - 2) ^ 2 / 4 := (affineCarlemanSpectralScale p h hh).le
  obtain ⟨hd, hd'⟩ := surfaceDevelopingScaledPhase_bounds κ hκ μ hInj h L T₀ hh.le hL₀ hT₀
    hShift hShift' hslab
  have hT : (![h • X, h • Y] : Fin 2 → Module.End ℝ V) = fun i => h • D i := by
    funext i
    fin_cases i <;> rfl
  have hComm : ∀ i j, (![h • X, h • Y] : Fin 2 → Module.End ℝ V) i * d j -
      d j * (![h • X, h • Y] : Fin 2 → Module.End ℝ V) i = d' i j := by
    rw [hT]
    exact surfaceDevelopingScaledPhase_commutator κ hκ c hc hcover hImm hO h L
  have h₂' i j := surfaceSmoothMultiplyTestEnd_norm_le μ hInj _ (hr₂ i j)
    (B * h) (mul_nonneg hB hh.le) (h₂ i j)
  have h₁' i := surfaceSmoothMultiplyTestEnd_norm_le μ hInj _ (hr₁ i)
    (B * h) (mul_nonneg hB hh.le) (h₁ i)
  have h₀' := surfaceSmoothMultiplyTestEnd_norm_le μ hInj _ hr₀
    (B * h) (mul_nonneg hB hh.le) h₀
  have hEstimate := Wolff.coframe_carleman_absorb_perturbation X Y A₀ p h L freq (3 * p / 4)
    ((p - 2) ^ 2 / 4) B hp hh hL (by positivity) (by positivity) hB hXA hYA hYX hX hY
    hA₀ hAup hFloor hfreq _ _ d _ d' h₂' h₁' h₀' hd hd' hComm hAbs f
  simpa only [hT] using hEstimate

#print axioms surfaceDeveloping_conjugatedAdjoint_estimate

end PLaplaceGenus
