import WolffPhysicalChartScaledJets
import WolffDevelopingBranchDerivative
import SurfaceDevelopingPhysicalDrift
import WolffSurfaceDevelopingFlatTranspose

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- Principal, drift and mass in the physical chart are the exact
coefficients of the same intrinsic transpose on lifted tests. -/
theorem physicalChartCoefficients_read_intrinsic
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (Φ : M → E) (hΦ : ContMDiff HS IE ∞ Φ) (hImm : ∀ x, Injective (mfderiv HS IE Φ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e Φ e.source)
    (heInt : e.source ⊆ (HS).interior M)
    {U : Set E} (hU : IsOpen U) (hUT : U ⊆ e.target)
    (p h : ℝ) (a : Fin 2 → Fin 2 → M → ℝ) (ℓ : Fin 2 → M → ℝ)
    (ha : ∀ i j, ContMDiff HS IR ∞ (a i j))
    (B : E → Mat₂) (L : Fin 2 → E → ℝ)
    (hB : ∀ i j, EqOn (fun q => B q i j) (a i j ∘ e.symm) U)
    (hL : ∀ i, EqOn (L i) (ℓ i ∘ e.symm) U) :
    let b := surfaceDevelopingPhysicalDrift Φ p h a ℓ
    let d (x : M) := correctionPhysicalMass p h (fun i j => a i j x)
      (fun k i j => surfaceDevelopingDualDerivative Φ k (a i j) x) (fun i => ℓ i x)
    (∀ i j, EqOn (transposeTestCoefficient (physicalChartTransposePrincipalL B) i j)
      (a i j ∘ e.symm) U) ∧
    (∀ j, EqOn (fun q => physicalChartDivergenceDrift p h B L q j)
      (fun q => b j (e.symm q) - ∑ i, adaptedChartPartial i (a i j ∘ e.symm) q) U) ∧
    EqOn (physicalChartMass p h B L) (d ∘ e.symm) U := by
  intro b d
  have hD (q : E) (hq : q ∈ U) (k i j : Fin 2) :
      physicalChartPartial k (fun y => B y i j) q =
        surfaceDevelopingDualDerivative Φ k (a i j) (e.symm q) := by
    have hGerm := (hB i j).eventuallyEq_of_mem (hU.mem_nhds hq)
    change fderiv ℝ (fun y => B y i j) q (chartAxis k) = _
    rw [hGerm.fderiv_eq]
    exact fderiv_developingBranch_eq_dualDerivative c hc hCov Φ hΦ hImm e he heInt
      (a i j) (ha i j) (hUT hq) k
  have hEntries (q : E) (hq : q ∈ U) :
      B q = fun i j => a i j (e.symm q) :=
    funext fun i => funext fun j => hB i j hq
  have hLog (q : E) (hq : q ∈ U) : (fun i => L i q) = fun i => ℓ i (e.symm q) :=
    funext fun i => hL i hq
  have hJet (q : E) (hq : q ∈ U) :
      (fun k i j => physicalChartPartial k (fun y => B y i j) q) =
        fun k i j => surfaceDevelopingDualDerivative Φ k (a i j) (e.symm q) :=
    funext fun k => funext fun i => funext fun j => hD q hq k i j
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [transposeTestCoefficient_physicalChart]
    exact hB i j
  · intro j q hq
    change correctionPhysicalDrift p h (B q) _ (fun i => L i q) j -
      ∑ i, physicalChartPartial i (fun y => B y i j) q =
        surfaceDevelopingPhysicalDrift Φ p h a ℓ j (e.symm q) -
          ∑ i, adaptedChartPartial i (a i j ∘ e.symm) q
    rw [hEntries q hq,hLog q hq,hJet q hq,surfaceDevelopingPhysicalDrift_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact (hD q hq i i j).trans
      (fderiv_developingBranch_eq_dualDerivative c hc hCov Φ hΦ hImm e he heInt
        (a i j) (ha i j) (hUT hq) i).symm
  · intro q hq
    unfold physicalChartMass
    rw [hEntries q hq,hLog q hq,hJet q hq]
    rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.physicalChartCoefficients_read_intrinsic
