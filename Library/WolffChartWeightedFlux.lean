module

public import WolffChartRemainderAssembly
public import WolffH3VectorEndpoint
import Mathlib.Data.Finset.Max

public section

noncomputable section
open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens E}
local notation "ν" => Measure.restrict (volume : Measure E) Ω
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The local radial graph estimate with the smallness radius and bound
made explicit, so a finite family of rescaled shapes may share them. -/
@[expose] def ChartRadialBound (Ω : Opens E) (p A δ C : ℝ) : Prop :=
  ∀ a : E → E, ContDiff ℝ ∞ a →
    (∀ x ∈ Ω, (1 / 2 : ℝ) ≤ ‖a x‖ ∧ ‖a x‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 1 a x‖ ≤ A) →
    (∀ n ∈ ({2,3} : Set ℕ),
      MemLp (iteratedFDeriv ℝ n a) 2 ((volume : Measure E).restrict Ω) ∧
      lpNorm (iteratedFDeriv ℝ n a) 2 ((volume : Measure E).restrict Ω) ≤ A) →
    ∀ (u v : ChartVector Ω 3), ‖u‖ ≤ δ → ‖v‖ ≤ δ →
      ∃ R : ChartVector Ω 3, h3CoordinateRead basis R =ᵐ[(volume : Measure E).restrict Ω]
        (fun x => nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead basis u x) -
          nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead basis v x)) ∧
      ‖R‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖

/-- Uniform constants are selected from the fixed finite family of rescaled
shapes. The number of patches of each shape does not enter these constants. -/
theorem exists_radial_bound_of_finite_models {σ : Type*} [Fintype σ]
    (model : σ → Opens E) (p A : ℝ)
    (hmodel : ∀ i, H3RadialVectorEstimate (model i) basis p A) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ i, ChartRadialBound (model i) p A δ C := by
  classical
  choose d c hd hc hRad using hmodel
  let S := insert (1 : ℝ) (Finset.univ.image d)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  let δ := S.min' hS
  have hδ : 0 < δ := by
    apply (Finset.lt_min'_iff S hS).2
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact hd i
  have hδle (i : σ) : δ ≤ d i :=
    S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  let C := ∑ i, c i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hc i)
  have hCle (i : σ) : c i ≤ C :=
    Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro i a ha hA hjet r s hr hs
  obtain ⟨R, hR, hN⟩ := hRad i a ha hA hjet r s (hr.trans (hδle i)) (hs.trans (hδle i))
  refine ⟨R, hR, hN.trans ?_⟩
  gcongr
  exact hCle i

theorem h3CoordinateRead_repr (u : ChartVector Ω 3) (x : E) (i : Fin 2) :
    (basis).repr (h3CoordinateRead basis u x) i = Wkp.value 3 (u i) x := by
  classical
  fin_cases i <;> simp [h3CoordinateRead, map_smul]

/-- The local weighted radial flux difference after the linear displacement
map. The weight is the actual supplied matrix of pointwise multipliers. -/
theorem exists_chart_weightedFlux_difference {C₃ P G p A δ C : ℝ}
    (hC₃ : 0 ≤ C₃) (hP : 0 ≤ P) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (B : ChartMultipliers Ω 3 (Fin 2 × Fin 2) C₃)
    (transposed : ChartMultipliers Ω 3 (Fin 2 × Fin 2) P)
    (weighted : ChartMultipliers Ω 3 (Fin 2 × Fin 2) G)
    (hRad : ChartRadialBound Ω p A δ C) (a : E → E) (ha : ContDiff ℝ ∞ a)
    (hA : ∀ x ∈ Ω, (1 / 2 : ℝ) ≤ ‖a x‖ ∧ ‖a x‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 1 a x‖ ≤ A)
    (hjet : ∀ n ∈ ({2,3} : Set ℕ), MemLp (iteratedFDeriv ℝ n a) 2 ν ∧
      lpNorm (iteratedFDeriv ℝ n a) 2 ν ≤ A)
    (u v : ChartH Ω 4) :
    let S := 2 * P * (1 + 2 * C₃)
    ‖u‖ ≤ δ / (S + 1) → ‖v‖ ≤ δ / (S + 1) →
    ∃ W : ChartVector Ω 3,
      (∀ i, (Wkp.value 3 (W i) : E → ℝ) =ᵐ[ν] fun x =>
        ∑ j, weighted.coefficient (i,j) x * (basis).repr (
          nonlinearRemainder (radialPFlux p) (a x)
            (h3CoordinateRead basis (chartRelativeDisplacement B transposed u) x) -
          nonlinearRemainder (radialPFlux p) (a x)
            (h3CoordinateRead basis (chartRelativeDisplacement B transposed v) x)) j) ∧
      ‖W‖ ≤ (2 * G * C * S ^ 2) * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  intro S hu hv
  let Z := chartRelativeDisplacement B transposed
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSZ (w : ChartH Ω 4) : ‖Z w‖ ≤ S * ‖w‖ :=
    norm_chartRelativeDisplacement_le hC₃ hP B transposed w
  have hzsmall (w : ChartH Ω 4) (hw : ‖w‖ ≤ δ / (S + 1)) : ‖Z w‖ ≤ δ := by
    have hpos : 0 < S + 1 := by linarith
    have hb := (le_div_iff₀ hpos).1 hw
    exact (hSZ w).trans (by nlinarith [norm_nonneg w])
  obtain ⟨R, hR, hRN⟩ := hRad a ha hA hjet (Z u) (Z v) (hzsmall u hu) (hzsmall v hv)
  let W := chartMatrixMul weighted R
  refine ⟨W, ?_, ?_⟩
  · intro i
    filter_upwards [chartMatrixMul_value_ae weighted R i, hR] with x hx hr
    change Wkp.value 3 (chartMatrixMul weighted R i) x = _
    rw [hx]
    apply Finset.sum_congr rfl
    intro j _
    rw [← h3CoordinateRead_repr R x j, hr]
  · have hdiff : ‖Z u - Z v‖ ≤ S * ‖u - v‖ := by
      rw [← map_sub]
      exact hSZ _
    calc
      ‖W‖ ≤ 2 * G * ‖R‖ := norm_chartMatrixMul_le hG weighted R
      _ ≤ 2 * G * (C * (‖Z u‖ + ‖Z v‖) * ‖Z u - Z v‖) :=
        mul_le_mul_of_nonneg_left hRN (by positivity)
      _ ≤ 2 * G * (C * (S * ‖u‖ + S * ‖v‖) * (S * ‖u - v‖)) := by
        gcongr
        exacts [hSZ u, hSZ v]
      _ = _ := by ring

#print axioms exists_radial_bound_of_finite_models
#print axioms exists_chart_weightedFlux_difference
end PLaplaceGenus.Wolff
