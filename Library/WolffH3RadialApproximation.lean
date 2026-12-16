module

public import WolffH3RadialRemainder
public import WolffH3Approximation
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

/-- The uniform jet and range bounds on a joint background/displacement pair. -/
structure H3RadialPatchBounds (Ω : Opens D) (f : D → E × E × E) (B L : ℝ) : Prop where
  smooth : ContDiffOn ℝ 3 f Ω
  annulus : ∀ x ∈ Ω, (1 / 2 : ℝ) ≤ ‖(f x).1‖ ∧ ‖(f x).1‖ ≤ 2 ∧
    ‖(f x).2.1‖ ≤ 1 / 4 ∧ ‖(f x).2.2‖ ≤ 1 / 4
  first : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B
  second : MemLp (iteratedFDeriv ℝ 2 f) 2 ((volume : Measure D).restrict Ω)
  third : MemLp (iteratedFDeriv ℝ 3 f) 2 ((volume : Measure D).restrict Ω)
  jet : lpNorm (1 : D → ℝ) 2 ((volume : Measure D).restrict Ω) +
    lpNorm (iteratedFDeriv ℝ 2 f) 2 ((volume : Measure D).restrict Ω) +
    lpNorm (iteratedFDeriv ℝ 3 f) 2 ((volume : Measure D).restrict Ω) ≤ L

omit [FiniteDimensional ℝ E] in
private theorem continuousAt_radial_remainder_in_displacement (p : ℝ) (read : E →L[ℝ] ℝ)
    (a z : E) (ha : (1 / 2 : ℝ) ≤ ‖a‖) (hz : ‖z‖ ≤ 1 / 4) :
    ContinuousAt (fun u => read (nonlinearRemainder (radialPFlux p) a u)) z := by
  have hn : (1 / 4 : ℝ) ≤ ‖a + z‖ := by
    have h := norm_sub_norm_le a (a + z)
    rw [show a - (a + z) = -z by abel, norm_neg] at h
    linarith
  have hnz : a + z ≠ 0 := by
    intro hz
    simp only [hz, norm_zero] at hn
    linarith
  have hAt : ContinuousAt (radialPFlux p) (a + z) :=
    ((contDiffOn_radialPFlux p (n := 1)).continuousOn).continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hnz))
  exact read.continuous.continuousAt.comp (f := fun u => nonlinearRemainder (radialPFlux p) a u)
    (((hAt.comp (continuousAt_const.add continuousAt_id)).sub continuousAt_const).sub
      (fderiv ℝ (radialPFlux p) a).continuous.continuousAt)

/-- Passage from the exact smooth radial remainder estimate to a local H³ graph
representative. The uniform annular jet bounds on the smooth approximating
pairs are the patch input, and the coordinate norm difference survives the limit. -/
theorem exists_H3_radial_remainder_difference_of_approximations
    (hΩ : HasH3Mul Ω) (b : OrthonormalBasis ι ℝ E) (p : ℝ) (read : E →L[ℝ] ℝ)
    (B L : ℝ) (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : D → E)
      (g : Bool → ℕ → D → E) (u : Bool → ℕ → ι → V)
      (g₀ : Bool → D → E) (u₀ : Bool → ι → V),
      (∀ i j n m, H3RadialPatchBounds Ω (fun x => (a x, g i n x, g j m x)) B L) →
      (∀ i n k, (val (u i n k) : D → ℝ) =ᵐ[ν] fun x => b.repr (g i n x) k) →
      (∀ i, Tendsto (u i) atTop (nhds (u₀ i))) →
      (∀ i, ∀ᵐ x ∂ν, Tendsto (fun n => g i n x) atTop (nhds (g₀ i x))) →
      (∀ᵐ x ∂ν, (1 / 2 : ℝ) ≤ ‖a x‖ ∧ ∀ i, ‖g₀ i x‖ ≤ 1 / 4) →
      ∃ Q : V, (val Q : D → ℝ) =ᵐ[ν] (fun x => read
        (nonlinearRemainder (radialPFlux p) (a x) (g₀ true x) -
          nonlinearRemainder (radialPFlux p) (a x) (g₀ false x))) ∧
        ‖Q‖ ≤ C * (‖u₀ true‖ + ‖u₀ false‖) * ‖u₀ true - u₀ false‖ := by
  obtain ⟨C, hC, hrem⟩ := exists_H3_radial_remainder_difference hΩ b p read B L hB hL
  refine ⟨C, hC, ?_⟩
  intro a g u g₀ u₀ htame huval hu hg hAnn
  let F (i : Bool) (n : ℕ) (x : D) :=
    read (nonlinearRemainder (radialPFlux p) (a x) (g i n x))
  let F₀ (i : Bool) (x : D) :=
    read (nonlinearRemainder (radialPFlux p) (a x) (g₀ i x))
  have hF (i : Bool) : ∀ᵐ x ∂ν, Tendsto (fun n => F i n x) atTop (nhds (F₀ i x)) := by
    filter_upwards [hg i, hAnn] with x hx hax
    exact (continuousAt_radial_remainder_in_displacement p read (a x) (g₀ i x)
      hax.1 (hax.2 i)).tendsto.comp hx
  have hpair (i j : Bool) (n m : ℕ) :=
    hrem (fun x => (a x, g i n x, g j m x)) (u i n) (u j m) ‖u i n‖ ‖u j m‖ ‖u i n - u j m‖
      (htame i j n m).smooth (htame i j n m).annulus (htame i j n m).first
      (htame i j n m).second (htame i j n m).third (htame i j n m).jet
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_le_pi_norm _) (norm_le_pi_norm _) (norm_le_pi_norm _) (huval i n) (huval j m)
  obtain ⟨Q, hQ, hN⟩ := exists_h3_nonlinear_difference_of_graph_approximations
    u u₀ F F₀ hu hF C (fun i j n m => by simpa only [F, map_sub] using hpair i j n m)
  exact ⟨Q, by simpa only [F₀, map_sub] using hQ, hN⟩

#print axioms exists_H3_radial_remainder_difference_of_approximations
end PLaplaceGenus.Wolff
