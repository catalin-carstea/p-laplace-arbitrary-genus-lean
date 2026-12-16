module

public import WolffH3RadialApproximation
public import WolffH3SmoothDensity
import Mathlib.Tactic.Linarith

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Ω : Opens D} [IsFiniteMeasure ((volume : Measure D).restrict Ω)]
variable {ι : Type*} [Fintype ι]

local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure D) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

/-- Local radial flux remainder in the canonical H³ graph on a small ball
of perturbations. Uniform joint jet bounds are required only on smooth
representatives in the doubled ball. -/
theorem exists_H3_radial_remainder_difference_of_dense_smooth
    (hΩ : HasH3Mul Ω) (b : OrthonormalBasis ι ℝ E) (p : ℝ) (read : E →L[ℝ] ℝ)
    (B L δ : ℝ) (hB : 1 ≤ B) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hd : Dense {u : V | ∃ f : D → ℝ, ContDiff ℝ ∞ f ∧ (val u : D → ℝ) =ᵐ[ν] f})
    :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : D → E),
      (∀ (r s : ι → V) (g k : D → E),
      ‖r‖ ≤ 2 * δ → ‖s‖ ≤ 2 * δ → ContDiff ℝ ∞ g → ContDiff ℝ ∞ k →
      (∀ i, (val (r i) : D → ℝ) =ᵐ[ν] fun x => b.repr (g x) i) →
      (∀ i, (val (s i) : D → ℝ) =ᵐ[ν] fun x => b.repr (k x) i) →
      H3RadialPatchBounds Ω (fun x => (a x,g x,k x)) B L) →
      ∀ (u v : ι → V), ‖u‖ ≤ δ → ‖v‖ ≤ δ →
      ∃ Q : V, (val Q : D → ℝ) =ᵐ[ν] (fun x => read
        (nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead b u x) -
          nonlinearRemainder (radialPFlux p) (a x) (h3CoordinateRead b v x))) ∧
      ‖Q‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  obtain ⟨C, hC, hcont⟩ := exists_H3_radial_remainder_difference_of_approximations
    hΩ b p read B L hB hL
  refine ⟨C, hC, ?_⟩
  intro a htame u v hu hv
  let F (i : Bool) := if i then u else v
  have hF (i : Bool) : ‖F i‖ ≤ δ := by
    cases i
    · exact hv
    · exact hu
  have h (i : Bool) := exists_h3_smooth_coordinate_seq b hd (F i)
  choose w g hw hgs hgval hg using h
  have hb (i : Bool) : ∀ᶠ n in atTop, ‖w i n‖ ≤ 2 * δ :=
    ((hw i).norm.eventually (Iio_mem_nhds (show ‖F i‖ < 2 * δ by linarith [hF i]))).mono
      fun _ hn => le_of_lt hn
  choose N hN using fun i => eventually_atTop.1 (hb i)
  let s (i : Bool) (n : ℕ) := N i + n
  have hs (i : Bool) : Tendsto (s i) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (N i)) tendsto_id
  have hsmall (i : Bool) (n : ℕ) : ‖w i (s i n)‖ ≤ 2 * δ := hN i _ (Nat.le_add_right _ _)
  have hpatch (i j : Bool) (n m : ℕ) :=
    htame (w i (s i n)) (w j (s j m)) (g i (s i n)) (g j (s j m))
      (hsmall i n) (hsmall j m) (hgs i _) (hgs j _) (hgval i _) (hgval j _)
  have hae (i : Bool) : ∀ᵐ x ∂ν,
      Tendsto (fun n => g i (s i n) x) atTop (nhds (h3CoordinateRead b (F i) x)) :=
    (hg i).mono fun _ hx => hx.comp (hs i)
  have hlimAnn : ∀ᵐ x ∂ν, (1 / 2 : ℝ) ≤ ‖a x‖ ∧
      ∀ i, ‖h3CoordinateRead b (F i) x‖ ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, ae_all_iff.mpr hae] with x hx hlim
    refine ⟨(hpatch false false 0 0).annulus x hx |>.1, ?_⟩
    intro i
    exact le_of_tendsto (hlim i).norm <| Eventually.of_forall fun n =>
      ((hpatch i i n n).annulus x hx).2.2.1
  obtain ⟨Q, hQ, hNQ⟩ := hcont a (fun i n => g i (s i n)) (fun i n => w i (s i n))
    (fun i => h3CoordinateRead b (F i)) F hpatch (fun i n => hgval i (s i n))
    (fun i => (hw i).comp (hs i)) hae hlimAnn
  exact ⟨Q, by simpa only [F, ite_true, Bool.false_eq_true, ite_false] using hQ,
    by simpa only [F, ite_true, Bool.false_eq_true, ite_false] using hNQ⟩

#print axioms exists_H3_radial_remainder_difference_of_dense_smooth
end PLaplaceGenus.Wolff
