module

public import WolffH3RadialEndpoint
import Mathlib.Data.Finset.Max

public section

noncomputable section
open MeasureTheory Filter Set Metric TopologicalSpace TauCeti
open scoped ENNReal ContDiff InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
local notation "D" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens D}
local notation "ν" => Measure.restrict (volume : Measure D) Ω

/-- Local vector flux remainder in the finite product of canonical scalar
graph spaces, with the product norm controlling all its coordinates. -/
@[expose] def H3RadialVectorEstimate (Ω : Opens D) (b : OrthonormalBasis ι ℝ E)
    (p A : ℝ) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ a : D → E, ContDiff ℝ ∞ a →
    (∀ x ∈ Ω, (1 / 2 : ℝ) ≤ ‖a x‖ ∧ ‖a x‖ ≤ 2 ∧ ‖iteratedFDeriv ℝ 1 a x‖ ≤ A) →
    (∀ n ∈ ({2,3} : Set ℕ), MemLp (iteratedFDeriv ℝ n a) 2 ((volume : Measure D).restrict Ω) ∧
      lpNorm (iteratedFDeriv ℝ n a) 2 ((volume : Measure D).restrict Ω) ≤ A) →
    ∀ (u v : ι → Wkp volume Ω 2 3), ‖u‖ ≤ δ → ‖v‖ ≤ δ →
      ∃ Q : ι → Wkp volume Ω 2 3, h3CoordinateRead b Q =ᵐ[((volume : Measure D).restrict Ω)] (fun x =>
        nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead b u x) -
          nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead b v x)) ∧
      ‖Q‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖

theorem H3RadialVectorEstimate.of_coordinates (b : OrthonormalBasis ι ℝ E) (p A : ℝ)
    (h : ∀ i, H3RadialLocalEstimate Ω b p (innerSL ℝ (b i)) A) :
    H3RadialVectorEstimate Ω b p A := by
  classical
  choose d c hd hc hbound using h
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
  have hδle (i : ι) : δ ≤ d i :=
    S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  let C := ∑ i, c i
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hc i)
  have hCle (i : ι) : c i ≤ C :=
    Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro a ha hann hjet u v hu hv
  have hQ (i : ι) := hbound i a ha hann hjet u v (hu.trans (hδle i)) (hv.trans (hδle i))
  choose Q hQa hQn using hQ
  refine ⟨Q, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hQa] with x hx
    simp only [h3CoordinateRead]
    simp_rw [hx, innerSL_apply_apply]
    exact b.sum_repr' _
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (hQn i).trans (by gcongr; exact hCle i)

variable [FiniteDimensional ℝ E]

theorem h3_radial_vector_estimate_ball (c : D) {r : ℝ} (hr : 0 < r)
    (b : OrthonormalBasis ι ℝ E) (p A : ℝ) (hA : 0 ≤ A) :
    let Ω : Opens D := ⟨ball c r, isOpen_ball⟩
    H3RadialVectorEstimate Ω b p A := by
  intro Ω
  exact H3RadialVectorEstimate.of_coordinates b p A fun i =>
    h3_radial_local_estimate_ball c hr b p (innerSL ℝ (b i)) A hA

theorem h3_radial_vector_estimate_halfBall (k : Fin 2) (r : ℝ)
    (b : OrthonormalBasis ι ℝ E) (p A : ℝ) (hA : 0 ≤ A) :
    let Ω : Opens D := coordinateHalfBall k r
    H3RadialVectorEstimate Ω b p A := by
  intro Ω
  exact H3RadialVectorEstimate.of_coordinates b p A fun i =>
    h3_radial_local_estimate_halfBall k r b p (innerSL ℝ (b i)) A hA

#print axioms h3_radial_vector_estimate_ball
#print axioms h3_radial_vector_estimate_halfBall
end PLaplaceGenus.Wolff
