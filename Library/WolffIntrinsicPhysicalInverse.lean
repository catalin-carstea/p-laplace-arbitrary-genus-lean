import WolffIntrinsicPhysicalCoefficients
import WolffPhysicalAbsorptionScale
import SurfaceDevelopingPhysicalInverse

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology BigOperators Matrix

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "IE" => 𝓘(ℝ, E)
local notation "Smooth" => (ContMDiff HS 𝓘(ℝ, ℝ) ∞)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [Fintype ι] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- The intrinsic physical adjoint has a single wavelength-uniform
inverse bound and the exact tested right-inverse law. The only quantitative
coefficient input is the bound on the literal lower-order adjoint errors. -/
theorem exists_intrinsicPhysicalDistributionalL2RightInverse
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {O : Set M} (hO : O ⊆ (HS).interior M)
    (p C : ℝ) (hp : 0 < p) (hC : C ≠ 0) (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (κ : M → E) (Φ : ℝ → M → E) (u : ℝ → M → ℝ) (γ : M → ℝ)
    (hκ : ContMDiff HS IE ∞ κ) (hκImm : ∀ x, Injective (mfderiv HS IE κ x))
    (hγ : Smooth γ) (hγpos : ∀ x, 0 < γ x)
    {ε T B : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hΦImm : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (hU : ∀ h ∈ Ioc (0 : ℝ) ε, Smooth (u h))
    (hQpos : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, 0 < (intrinsicAdaptedJacobian κ (Φ h) x).det)
    (hdet : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (Φ h ∘ (c j).coordinates.symm) q)).det)
    (hslab : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ O, |Φ h x 0| ≤ T)
    (hErrors : ∀ h ∈ Ioc (0 : ℝ) ε,
      let D := surfaceDevelopingDualDerivative (Φ h)
      let a (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h J κ (Φ h) (u h) x i j
      let ℓ := intrinsicPhysicalLogDerivative (Φ h) γ
      let E₀ := physicalPrincipalDifference h a
      ∀ x ∈ O, (∀ i j, |h * E₀ i j x| ≤ B*h) ∧
        (∀ j, |h * correctionAdjointDriftFactor p (fun i j => E₀ i j x)
          (fun i j => a i j x) (fun k i j => D k (a i j) x) (fun i => ℓ i x) j| ≤ B*h) ∧
        |h * correctionAdjointMassFactor p h (fun i j => E₀ i j x)
          (fun i j => a i j x) (fun k i j => D k (a i j) x) (fun i => ℓ i x)
          (fun k i => D k (ℓ i) x)| ≤ B*h) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 < K ∧
      ∀ h (hhe : h ∈ Ioc (0 : ℝ) ε), h ≤ δ →
        let D := surfaceDevelopingDualDerivative (Φ h)
        let a (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h J κ (Φ h) (u h) x i j
        let ℓ := intrinsicPhysicalLogDerivative (Φ h) γ
        let b := surfaceDevelopingPhysicalDrift (Φ h) p h a ℓ
        let d (x : M) := correctionPhysicalMass p h (fun i j => a i j x)
          (fun k i j => D k (a i j) x) (fun i => ℓ i x)
        let μ := surfaceDevelopingAreaMeasure c (Φ h) ρ
        let ν := μ.restrict O
        letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc (hΦ h hhe) ρ
        let coeff := intrinsicPhysicalCoefficients_smooth_readout p h C hhe.1.ne' hC J hJ κ (Φ h)
          (u h) γ hκ hκImm (hΦ h hhe) (hΦImm h hhe) (hU h hhe) hγ hγpos (hQpos h hhe)
        let Pstar := surfaceDevelopingTransposeEnd c hc hcover (Φ h) (hΦ h hhe)
          (hΦImm h hhe) hO a b d coeff.1 coeff.2.1 coeff.2.2.1
        ∃ R : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν, ‖R‖ ≤ K/h ∧
          (∀ (F : Lp ℝ 2 ν) (f : SurfaceCompactSmoothTests O),
            (∫ x, (R F : M → ℝ) x * ((h^2) • Pstar f).val x ∂ν) =
              ∫ x, (F : M → ℝ) x * f.val x ∂ν) ∧
          (∀ F, R F ∈ ((surfaceCompactSmoothTestsToLp ν).comp
            ((h^2) • Pstar)).range.topologicalClosure) := by
  obtain ⟨L,δ,hL,hδ,hδε,hScale⟩ := exists_physicalAdjointInverse_scale hp hT hB hε
  let K := (4 / p) * Real.exp (L*T^2/2)
  have hK : 0 < K := mul_pos (div_pos (by norm_num) hp) (Real.exp_pos _)
  refine ⟨δ,K,hδ,hδε,hK,fun h hhe hhδ => ?_⟩
  have hh : h ∈ Ioc (0 : ℝ) δ := ⟨hhe.1,hhδ⟩
  dsimp only
  let D := surfaceDevelopingDualDerivative (Φ h)
  let a (i j : Fin 2) (x : M) := intrinsicPhysicalPrincipal C h J κ (Φ h) (u h) x i j
  let ℓ := intrinsicPhysicalLogDerivative (Φ h) γ
  let E₀ := physicalPrincipalDifference h a
  let b := surfaceDevelopingPhysicalDrift (Φ h) p h a ℓ
  let d (x : M) := correctionPhysicalMass p h (fun i j => a i j x)
    (fun k i j => D k (a i j) x) (fun i => ℓ i x)
  let r₂ (i j : Fin 2) (x : M) := h * E₀ i j x
  let r₁ (j : Fin 2) (x : M) := h * correctionAdjointDriftFactor p (fun i j => E₀ i j x)
    (fun i j => a i j x) (fun k i j => D k (a i j) x) (fun i => ℓ i x) j
  let r₀ (x : M) := h * correctionAdjointMassFactor p h (fun i j => E₀ i j x)
    (fun i j => a i j x) (fun k i j => D k (a i j) x) (fun i => ℓ i x)
    (fun k i => D k (ℓ i) x)
  obtain ⟨ha,hb,hd,ha₁,ha₂,hb₁,hr₂,hr₁,hr₀,hPrincipal,hDrift,hMass⟩ :=
    intrinsicPhysicalCoefficients_smooth_readout p h C hhe.1.ne' hC J hJ κ (Φ h)
      (u h) γ hκ hκImm (hΦ h hhe) (hΦImm h hhe) (hU h hhe) hγ hγpos (hQpos h hhe)
  obtain ⟨hSmall,hShift,hQuad,hAbs⟩ := hScale h hh
  exact (surfaceDeveloping_physicalDistributionalL2RightInverse c hc horient hcover
    (Φ h) (hΦ h hhe) (hΦImm h hhe) ρ hρ hO (hdet h hhe)
    p h L T B hp hh.1 hL hB hT (hslab h hhe) hSmall hShift hQuad
    r₂ r₁ r₀ hr₂ hr₁ hr₀
    (fun i j x hx => (hErrors h hhe x hx).1 i j)
    (fun j x hx => (hErrors h hhe x hx).2.1 j)
    (fun x hx => (hErrors h hhe x hx).2.2) hAbs
    a b d ha hb hd ha₁ ha₂ hb₁ hPrincipal hDrift hMass).2

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_intrinsicPhysicalDistributionalL2RightInverse
