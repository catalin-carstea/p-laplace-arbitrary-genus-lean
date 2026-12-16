import WolffPreparedProfileData
import WolffParametricRescaledChart
import WolffUniformRescaledBounds

noncomputable section

open Function Metric Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M ι P : Type*} [TopologicalSpace M] [Fintype ι]

/-- Uniform rescaled ball estimates on the finite prepared family. -/
theorem exists_preparedRescaledFamily
    {p : ℝ} {hp : 1 < p} {e : ι → OpenPartialHomeomorph M E} {K : ι → Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : ∀ i, PreparedProfileData hp (e i) (K i) a γ J b θ V N)
    (hK : ∀ i, IsCompact (K i))
    (β : ℝ → ι → E → E) (S : ℝ → ι → Set E) {ε A : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, IsOpen (S h i))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiffOn ℝ ∞ (β h i) (S h i) ∧
      MapsTo (β h i) (S h i) (K i) ∧ ∀ x ∈ S h i,
        ‖iteratedFDeriv ℝ 1 (β h i) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h i) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h i) x‖ ≤ A)
    (B : ℝ → ι → E → Mat₂)
    (hB : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i j k,
      ContDiffOn ℝ ∞ (fun x => B h i x j k) (S h i))
    (hRead : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, EqOn (B h i)
      (modulatedPrincipalCoefficient hp ((Q i).B.curry h) ((Q i).Θ.curry h)
        ((Q i).W.curry h) (fun j _ => chartAxis j) h (β h i)) (S h i))
    {R : ℝ} (hR : 2 < R) :
    let ℓ (h : ℝ) (i : ι) (j : Fin 2) := physicalChartPartial j ((Real.log ∘ (Q i).Γ) ∘ β h i)
    ∃ η C : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ C ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ i q, MapsTo (affineDilation q h) (ball 0 R) (S h i) →
        let T := affineDilation q h
        LocalRescaledDriftBounds R (1/2) (3/2) C C C C C
          (physicalChartTransposePrincipalL (B h i) ∘ T)
          (fun y => h • physicalChartDivergenceDrift p h (B h i) (ℓ h i) (T y))
          (fun y => h^2 * physicalChartMass p h (B h i) (ℓ h i) (T y)) := by
  intro ℓ
  let Cores (h : ℝ) (i : ι) := {q : E | MapsTo (affineDilation q h) (ball 0 R) (S h i)}
  refine exists_uniform_finite_localRescaledDriftBounds hε Cores
    (fun h i q => physicalChartTransposePrincipalL (B h i) ∘ affineDilation q h)
    (fun h i q y => h • physicalChartDivergenceDrift p h (B h i) (ℓ h i) (affineDilation q h y))
    (fun h i q y => h^2 * physicalChartMass p h (B h i) (ℓ h i) (affineDilation q h y)) ?_
  intro i
  have hL : ContDiff ℝ ∞ (Real.log ∘ (Q i).Γ) :=
    (Q i).smooth_Γ.log (fun x => ((Q i).positive_Γ x).ne')
  obtain ⟨η,C,D,hη,_,_,_,hData⟩ := exists_parametricPhysicalChart_localRescaledDriftBounds hp
    (Q i).B (Q i).Θ (Q i).W (fun j _ => chartAxis j)
    (Q i).smooth_B (Q i).smooth_Θ (Q i).smooth_W (fun _ => contDiff_const)
    (Q i).leading (Q i).periodic (hK i) (fun h => β h i) (fun h => S h i)
    hε hε₁ hA (fun h hh => hS h hh i) (fun h hh => hβ h hh i)
    (Real.log ∘ (Q i).Γ) hL (fun h => B h i) (fun h hh => hB h hh i) (fun h hh => hRead h hh i) hR
  let K := (C+1) + ((|p| + |p-1|) * (C+1) + 2 * ((C+1) + 4 * (D * (C+1))))
  exact ⟨η,K,3*K,K,4*(C+1),4*(C+1),hη,hData⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedRescaledFamily
