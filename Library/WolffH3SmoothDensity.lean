module

public import SobolevH3Algebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators Topology

namespace PLaplaceGenus.Wolff

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Ω : Opens D}
variable {ι : Type*} [Fintype ι]

local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure D) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

private theorem exists_h3_smooth_scalar_seq
    (hd : Dense {u : V | ∃ f : D → ℝ, ContDiff ℝ ∞ f ∧ (val u : D → ℝ) =ᵐ[ν] f})
    (u : V) :
    ∃ (w : ℕ → V) (f : ℕ → D → ℝ), Tendsto w atTop (nhds u) ∧
      (∀ n, ContDiff ℝ ∞ (f n)) ∧ (∀ n, (val (w n) : D → ℝ) =ᵐ[ν] f n) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => f n x) atTop (nhds (val u x)) := by
  obtain ⟨w, hw, hu⟩ := mem_closure_iff_seq_limit.1 (hd u)
  choose f hf hval using hw
  let L := Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 3
  have hL (v : V) : L v = val v := Wkp.valueL_apply 3 v
  have hp := (L.continuous.tendsto u).comp hu
  obtain ⟨ns, hns, hsub⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  refine ⟨w ∘ ns, f ∘ ns, hu.comp hns.tendsto_atTop, fun n => hf (ns n),
    fun n => hval (ns n), ?_⟩
  filter_upwards [hsub, ae_all_iff.mpr hval] with x hx hvalx
  simpa only [Function.comp_apply, hL, hvalx] using hx

/-- Read the finite scalar coordinates as the corresponding measurable vector. -/
@[expose] def h3CoordinateRead
    (b : OrthonormalBasis ι ℝ E) (u : ι → V) (x : D) : E :=
  ∑ i, val (u i) x • b i

private theorem repr_sum_smul (b : OrthonormalBasis ι ℝ E) (a : ι → ℝ) (k : ι) :
    b.repr (∑ i, a i • b i) k = a k := by
  classical
  simp [map_sum, map_smul, b.repr_self, Pi.single_apply]

/-- Smooth ambient coordinate approximations converge both in the canonical
H³ graph norm and almost everywhere as vector-valued representatives. -/
theorem exists_h3_smooth_coordinate_seq (b : OrthonormalBasis ι ℝ E)
    (hd : Dense {u : V | ∃ f : D → ℝ, ContDiff ℝ ∞ f ∧ (val u : D → ℝ) =ᵐ[ν] f})
    (u : ι → V) :
    ∃ (w : ℕ → ι → V) (g : ℕ → D → E), Tendsto w atTop (nhds u) ∧
      (∀ n, ContDiff ℝ ∞ (g n)) ∧
      (∀ n i, (val (w n i) : D → ℝ) =ᵐ[ν] fun x => b.repr (g n x) i) ∧
      ∀ᵐ x ∂ν, Tendsto (fun n => g n x) atTop (nhds (h3CoordinateRead b u x)) := by
  have h (i : ι) := exists_h3_smooth_scalar_seq hd (u i)
  choose w f hw hf hval hlim using h
  let g (n : ℕ) (x : D) := ∑ i, f i n x • b i
  refine ⟨fun n i => w i n, g, tendsto_pi_nhds.mpr hw, ?_, ?_, ?_⟩
  · intro n
    exact ContDiff.sum fun i _ => (hf i n).smul contDiff_const
  · intro n i
    filter_upwards [hval i n] with x hx
    exact hx.trans (repr_sum_smul b (fun k => f k n x) i).symm
  · filter_upwards [ae_all_iff.mpr hlim] with x hx
    exact tendsto_finsetSum _ (fun i _ => (hx i).smul tendsto_const_nhds)

#print axioms exists_h3_smooth_coordinate_seq
end PLaplaceGenus.Wolff
