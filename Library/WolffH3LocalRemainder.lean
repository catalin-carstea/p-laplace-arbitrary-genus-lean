module

public import WolffH3ProductEstimate
public import WolffH3ScalarTaylor
import WolffH3JointComposition

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Opens D} [IsFiniteMeasure ((volume : Measure D).restrict Ω)]
variable {ι : Type*} [Fintype ι]

local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure D) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

/-- A local H³ estimate for the scalar flux linearization error difference.
The perturbation components and their difference use their actual graph norms.
Only the smooth coefficient composition uses the uniform local jet bounds. -/
theorem exists_H3_scalar_remainder_difference
    (hΩ : HasH3Mul Ω) (b : OrthonormalBasis ι ℝ E)
    (J : E → ℝ) (hJ : ContDiff ℝ ∞ J)
    {K : Set (E × E × E)} (hK : IsCompact K) (B L : ℝ) (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : D → E × E × E) (z v : ι → V) (Z W Δ : ℝ),
      ContDiffOn ℝ 3 f Ω → MapsTo f Ω K →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B) →
      MemLp (iteratedFDeriv ℝ 2 f) 2 ν → MemLp (iteratedFDeriv ℝ 3 f) 2 ν →
      lpNorm (1 : D → ℝ) 2 ν + lpNorm (iteratedFDeriv ℝ 2 f) 2 ν +
        lpNorm (iteratedFDeriv ℝ 3 f) 2 ν ≤ L →
      0 ≤ Z → 0 ≤ W → 0 ≤ Δ →
      (∀ i, ‖z i‖ ≤ Z) → (∀ i, ‖v i‖ ≤ W) → (∀ i, ‖z i - v i‖ ≤ Δ) →
      (∀ i, (val (z i) : D → ℝ) =ᵐ[ν] fun x => b.repr (f x).2.1 i) →
      (∀ i, (val (v i) : D → ℝ) =ᵐ[ν] fun x => b.repr (f x).2.2 i) →
      ∃ R : V, (val R : D → ℝ) =ᵐ[ν] (fun x =>
        nonlinearRemainder J (f x).1 (f x).2.1 -
          nonlinearRemainder J (f x).1 (f x).2.2) ∧
        ‖R‖ ≤ C * (Z + W) * Δ := by
  classical
  let I := Bool × ι × ι
  let G (i : I) := doubleSegmentHessianCoefficient J (b i.2.1) (b i.2.2) i.1
  have hG (i : I) : ContDiff ℝ ∞ (G i) :=
    contDiff_doubleSegmentHessianCoefficient J hJ (b i.2.1) (b i.2.2) i.1
  obtain ⟨M, hM, hcoeff⟩ := exists_H3_composed_coeff_family (Ω := Ω) G hG hK B L hB hL
  obtain ⟨A, hA, hprod⟩ := exists_H3_quadratic_coeff_sum (ι := I) hΩ
  refine ⟨A * M, mul_nonneg hA hM, ?_⟩
  intro f z v Z W Δ hf hmap hfB hf₂ hf₃ hfL hZ hW hΔ hz hv hd hzval hvval
  obtain ⟨a, ha, haval⟩ := hcoeff f hf hmap hfB hf₂ hf₃ hfL
  let u (i : I) := if i.1 then z i.2.1 else v i.2.1
  let d (i : I) := z i.2.2 - v i.2.2
  have hu (i : I) : ‖u i‖ ≤ Z + W := by
    dsimp [u]
    split
    · exact (hz _).trans (le_add_of_nonneg_right hW)
    · exact (hv _).trans (le_add_of_nonneg_left hZ)
  obtain ⟨R, hR, hnorm⟩ := hprod a u d M (Z + W) Δ hM (add_nonneg hZ hW) hΔ
    ha hu (fun i => hd i.2.2)
  refine ⟨R, ?_, hnorm⟩
  have hzval' := ae_all_iff.mpr hzval
  have hvval' := ae_all_iff.mpr hvval
  have haval' := ae_all_iff.mpr haval
  have hdval : ∀ᵐ x ∂ν, ∀ j, val (z j - v j) x = val (z j) x - val (v j) x := by
    rw [ae_all_iff]
    intro j
    rw [Wkp.value_sub 3 (z j) (v j)]
    exact Lp.coeFn_sub (val (z j)) (val (v j))
  filter_upwards [hR, hzval', hvval', haval', hdval] with x hx hz' hv' ha' hd'
  rw [hx, scalar_remainder_difference_eq_coefficients J hJ b]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ha']
  change G (θ,i,j) (f x) * val (u (θ,i,j)) x * val (z j - v j) x = _
  rw [hd', hz', hv']
  have hrepr : b.repr ((f x).2.1 - (f x).2.2) j =
      b.repr (f x).2.1 j - b.repr (f x).2.2 j := by
    rw [map_sub]
    rfl
  rw [hrepr]
  cases θ <;> simp [u, G, hz', hv']

#print axioms exists_H3_scalar_remainder_difference
end PLaplaceGenus.Wolff
