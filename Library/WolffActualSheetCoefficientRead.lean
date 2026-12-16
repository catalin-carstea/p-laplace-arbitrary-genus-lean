import WolffLocalPhysicalLinearEquation
import WolffIntrinsicPhysicalCoefficients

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

/-- The intrinsic smooth drift and mass on an actual inverse sheet are
the local physical coefficients of the same developing principal. -/
theorem intrinsicPhysicalLinearTerms_eq_openSheet
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (Φ : M → E) (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (g : OpenPartialHomeomorph M E) (hg : EqOn g Φ g.source)
    (hgInt : g.source ⊆ (HS).interior M)
    {O : Opens E} (hO : (O : Set E) ⊆ g.target)
    (p h : ℝ) (a : Fin 2 → Fin 2 → M → ℝ)
    (ha : ∀ i j, ContMDiff HS IR ∞ (a i j))
    (γM : M → ℝ) (hγM : ContMDiff HS IR ∞ γM) (hγMpos : ∀ y, 0 < γM y)
    (γ : E → ℝ) (hγ : ContDiffOn ℝ ∞ γ O) (hγread : EqOn γ (γM ∘ g.symm) O)
    (A : E → Mat₂) (hA : ∀ i j, EqOn (fun x => A x i j) (a i j ∘ g.symm) O) :
    let ℓ := intrinsicPhysicalLogDerivative Φ γM
    let b := surfaceDevelopingPhysicalDrift Φ p h a ℓ
    let d := fun x => correctionPhysicalMass p h (fun i j => a i j x)
      (fun k i j => surfaceDevelopingDualDerivative Φ k (a i j) x) (fun i => ℓ i x)
    let D : E → Fin 2 → Mat₂ := fun x k i j => ∂ k (fun y => A y i j) x
    let L : E → Covector := fun x i => ∂ i γ x / γ x
    (∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) O) ∧
    (∀ j, EqOn (b j ∘ g.symm) (fun x => correctionPhysicalDrift p h (A x) (D x) (L x) j) O) ∧
    EqOn (d ∘ g.symm) (fun x => correctionPhysicalMass p h (A x) (D x) (L x)) O := by
  intro ℓ b d D L
  have hEntry (x : E) (hx : x ∈ O) : A x = fun i j => a i j (g.symm x) :=
    funext fun i => funext fun j => hA i j hx
  have hDer (x : E) (hx : x ∈ O) :
      D x = fun k i j => surfaceDevelopingDualDerivative Φ k (a i j) (g.symm x) := by
    funext k i j
    unfold D adaptedChartPartial
    rw [((hA i j).eventuallyEq_of_mem (O.isOpen.mem_nhds hx)).fderiv_eq]
    exact fderiv_developingBranch_eq_dualDerivative c hc hCov Φ hΦ hImm
      g hg hgInt (a i j) (ha i j) (hO hx) k
  have hLog (x : E) (hx : x ∈ O) : L x = fun i => ℓ i (g.symm x) := by
    funext i
    have hγd := (hγ.contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hγp : γ x ≠ 0 := by rw [hγread hx]; exact (hγMpos (g.symm x)).ne'
    have he : (Real.log ∘ γ) =ᶠ[𝓝 x] (Real.log ∘ γM) ∘ g.symm :=
      ((hγread).eventuallyEq_of_mem (O.isOpen.mem_nhds hx)).fun_comp Real.log
    have hLogD := (Real.hasDerivAt_log hγp).hasFDerivAt.comp x hγd.hasFDerivAt
    have hℓ := intrinsicPhysicalLogDerivative_eq_adaptedSheet c hc hCov Φ γM hΦ hImm
      hγM hγMpos g hg hgInt (hO hx) i
    change ℓ i (g.symm x) = _ at hℓ
    rw [← he.fderiv_eq,hLogD.fderiv] at hℓ
    simpa only [L, div_eq_mul_inv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, adaptedChartPartial] using hℓ.symm
  refine ⟨?_,?_,?_⟩
  · intro i j
    exact ((contDiffOn_developingBranch_vector_read c hc hCov Φ hΦ hImm
      g hg hgInt (a i j) (ha i j)).mono hO).congr (hA i j)
  · intro j x hx
    change surfaceDevelopingPhysicalDrift Φ p h a ℓ j (g.symm x) =
      correctionPhysicalDrift p h (A x) (D x) (L x) j
    rw [surfaceDevelopingPhysicalDrift_eq, hEntry x hx,hDer x hx,hLog x hx]
  · intro x hx
    change correctionPhysicalMass p h (fun i j => a i j (g.symm x))
      (fun k i j => surfaceDevelopingDualDerivative Φ k (a i j) (g.symm x))
      (fun i => ℓ i (g.symm x)) = correctionPhysicalMass p h (A x) (D x) (L x)
    rw [hEntry x hx,hDer x hx,hLog x hx]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.intrinsicPhysicalLinearTerms_eq_openSheet
