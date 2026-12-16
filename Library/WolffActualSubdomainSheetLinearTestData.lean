import WolffActualSubdomainSheetFormalTestLift
import WolffActualSheetCoefficientRead

noncomputable section

open Filter Function Set Matrix MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Topology ENNReal Manifold Matrix Distributions BigOperators

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "∂" => adaptedChartPartial

private theorem partial_eq_on {O : Opens E} {f g : E → ℝ}
    (he : EqOn f g O) (j : Fin 2) : EqOn (∂ j f) (∂ j g) O := by
  intro x hx
  exact DFunLike.congr_fun (he.eventuallyEq_of_mem (O.isOpen.mem_nhds hx)).fderiv_eq (chartAxis j)

private theorem flatTranspose_eq_on {O : Opens E}
    {a a' : Fin 2 → Fin 2 → E → ℝ} {b b' : Fin 2 → E → ℝ} {d d' : E → ℝ}
    (ha : ∀ i j, EqOn (a i j) (a' i j) O)
    (hb : ∀ j, EqOn (b j) (b' j) O) (hd : EqOn d d' O) (φ : E → ℝ) :
    EqOn (wolffSheetFlatTranspose a b d φ) (wolffSheetFlatTranspose a' b' d' φ) O := by
  intro x hx
  have ha₁ (i j : Fin 2) : EqOn (fun y => a i j y * φ y) (fun y => a' i j y * φ y) O :=
    fun y hy => congrArg (· * φ y) (ha i j hy)
  have hb₀ (j : Fin 2) : EqOn (fun y => b j y * φ y) (fun y => b' j y * φ y) O :=
    fun y hy => congrArg (· * φ y) (hb j hy)
  have ha₂ (i j : Fin 2) := partial_eq_on (partial_eq_on (ha₁ i j) i) j hx
  have hb₁ (j : Fin 2) := partial_eq_on (hb₀ j) j hx
  simp only [wolffSheetFlatTranspose, ha₂, hb₁, hd hx]

set_option maxHeartbeats 4200000 in
/-- Construct the data of the physical graph caller on the actual
moving sheet. The transpose pairs with exactly the same H⁴ correction
used in the normalized linear divergence. -/
theorem exists_wolffActualSubdomainSheet_linearTestData
    {M ι ν : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {Ω : ι → Opens E}
    (D : Opens M) (devAtlas : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω) (i : ι)
    (c : ν → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ j, (c j).innerSource) = univ)
    (Φ : M → E) (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (g : OpenPartialHomeomorph M E) (hg : EqOn g Φ g.source)
    (hgInt : g.source ⊆ (HS).interior M)
    (hO : (Ω i : Set E) ⊆ g.target) (hRead : EqOn (Subtype.val ∘ devAtlas.read i) g.symm (Ω i))
    (hPatch : devAtlas.patch i = Subtype.val ⁻¹' (g.symm '' (Ω i : Set E)))
    (hD : (D : Set M) ⊆ (HS).interior M) (hOD : g.symm '' (Ω i : Set E) ⊆ (D : Set M))
    {p h κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (γM : M → ℝ) (hγM : ContMDiff HS IR ∞ γM) (hγMpos : ∀ y, 0 < γM y)
    (γ : E → ℝ) (hγ : ContDiffOn ℝ ∞ γ (Ω i)) (hγread : EqOn γ (γM ∘ g.symm) (Ω i))
    (Q : E → Mat₂) (a : E → E) (hQ : ∀ x ∈ Ω i, 0 < (Q x).det)
    (ha : ∀ x ∈ Ω i, a x ≠ 0)
    (a₂ : Fin 2 → Fin 2 → M → ℝ) (ha₂ : ∀ j k, ContMDiff HS IR ∞ (a₂ j k))
    (hPrincipal : ∀ x ∈ Ω i, (fun j k => a₂ j k (g.symm x)) = (κ * (Q x).det)⁻¹ •
      (Q x * euclideanJacobian (fderiv ℝ (radialPFlux p) (a x)) * (Q x)ᵀ))
    (hb : ∀ j, ContMDiff HS IR ∞
      (surfaceDevelopingPhysicalDrift Φ p h a₂ (intrinsicPhysicalLogDerivative Φ γM) j))
    (hd : ContMDiff HS IR ∞ (fun x => correctionPhysicalMass p h (fun j k => a₂ j k x)
      (fun l j k => surfaceDevelopingDualDerivative Φ l (a₂ j k) x)
      (fun j => intrinsicPhysicalLogDerivative Φ γM j x)))
    {r : ChartH (Ω i) 4} (jet : PhysicalClosedH4Jet (Ω i) h r) :
    let ℓ := intrinsicPhysicalLogDerivative Φ γM
    let b := surfaceDevelopingPhysicalDrift Φ p h a₂ ℓ
    let d := fun x => correctionPhysicalMass p h (fun j k => a₂ j k x)
      (fun l j k => surfaceDevelopingDualDerivative Φ l (a₂ j k) x) (fun j => ℓ j x)
    let P := surfaceDevelopingTransposeEnd c hc hcover Φ hΦ hImm hD a₂ b d ha₂ hb hd
    let D₁ := wolffAdaptedLinearFluxDivergenceDensity p h γ Q a r
    let n₁ := fun x => wolffAdaptedNormalization p h κ γ x * D₁ x
    WolffTestedFluxDivergence (Ω i) (wolffAdaptedLinearFlux p h γ Q a r) D₁ ∧
    (n₁ =ᵐ[(volume : Measure E).restrict (Ω i)] fun x => wolffAdaptedNormalization p h κ γ x * D₁ x) ∧
    ∃ (tOf : 𝓓(Ω i, ℝ) → SurfaceCompactSmoothTests D) (transpose : 𝓓(Ω i, ℝ) → E → ℝ)
      (hMeas : ∀ f, Measurable (transpose f))
      (hLp : ∀ f, MemLp (transpose f) 2 ((volume : Measure E).restrict (Ω i))),
      (∀ f, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) (tOf f)) = developingCompactChartTestLp devAtlas i f) ∧
      (∀ f, developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • P (tOf f))) =
        developingChartTestLp devAtlas i (hMeas f) (hLp f)) ∧
      ∀ f : 𝓓(Ω i, ℝ), (∫ x in (Ω i : Set E), transpose f x * Wkp.value 4 r x) =
        ∫ x in (Ω i : Set E), f x * n₁ x := by
  classical
  intro ℓ b d P D₁ n₁
  let A (x : E) : Mat₂ := fun j k => a₂ j k (g.symm x)
  have hγpos (x : E) (hx : x ∈ Ω i) : 0 < γ x := by
    rw [hγread hx]
    exact hγMpos (g.symm x)
  have hCov : (univ : Set M) ⊆ ⋃ j, (c j).source := by
    rw [← hcover]
    exact iUnion_mono fun j => (c j).innerSource_subset_source
  obtain ⟨hA,hbRead,hdRead⟩ := intrinsicPhysicalLinearTerms_eq_openSheet
    c hc hCov Φ hΦ hImm g hg hgInt hO p h a₂ ha₂ γM hγM hγMpos γ hγ hγread A
    (fun _ _ _ _ => rfl)
  obtain ⟨hLin,hn₁,hTranspose⟩ :=
    wolff_local_physical_linear_equation hp hh hκ γ hγ hγpos Q a hQ ha A hA hPrincipal jet
  have hLift (f : 𝓓(Ω i, ℝ)) :=
    exists_actualSubdomainSheet_formalTest_zeroExtension D devAtlas i c hc hcover Φ hΦ hImm g hg hgInt
      hO hRead hPatch hD hOD a₂ b d ha₂ hb hd h f
  choose tOf transpose hMeas hLp hAE hφ hψ using hLift
  refine ⟨hLin,hn₁,tOf,transpose,hMeas,hLp,hφ,hψ,fun f => ?_⟩
  refine (integral_congr_ae ?_).trans (hTranspose f)
  filter_upwards [hAE f, ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx hmem
  rw [hx]
  have hFlat := flatTranspose_eq_on (O := Ω i) (a := fun j k => a₂ j k ∘ g.symm)
    (fun _ _ _ _ => rfl) hbRead hdRead (f : E → ℝ) hmem
  change (h^2 * wolffSheetFlatTranspose (fun j k => a₂ j k ∘ g.symm)
    (fun j => b j ∘ g.symm) (d ∘ g.symm) f x) * Wkp.value 4 r x = _
  rw [hFlat]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_wolffActualSubdomainSheet_linearTestData
