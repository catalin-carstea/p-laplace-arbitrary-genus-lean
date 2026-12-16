module

public import WolffH3GraphLimit
import Mathlib.Order.Filter.AtTopBot.Prod

public section

noncomputable section

open MeasureTheory Filter TopologicalSpace TauCeti
open scoped ENNReal Topology

namespace PLaplaceGenus.Wolff

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
variable {Ω : Opens D}
variable {X : Type*} [NormedAddCommGroup X]

local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure D) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

private theorem value_sub_ae (r s : V) :
    (val (r - s) : D → ℝ) =ᵐ[ν] fun x => val r x - val s x := by
  rw [Wkp.value_sub 3 r s]
  exact Lp.coeFn_sub (val r) (val s)

/-- Exact graph representatives and the quadratic difference bound pass from
smooth pairs to their norm limits, given pointwise convergence of the flux
readouts. A fixed reference pair furnishes the Cauchy sequences in the graph. -/
theorem exists_h3_nonlinear_difference_of_graph_approximations
    (u : Bool → ℕ → X) (u₀ : Bool → X)
    (F : Bool → ℕ → D → ℝ) (F₀ : Bool → D → ℝ)
    (hu : ∀ i, Tendsto (u i) atTop (nhds (u₀ i)))
    (hF : ∀ i, ∀ᵐ x ∂ν, Tendsto (fun n => F i n x) atTop (nhds (F₀ i x)))
    (C : ℝ)
    (hpair : ∀ i j n m, ∃ Q : V, (val Q : D → ℝ) =ᵐ[ν] (fun x => F i n x - F j m x) ∧
      ‖Q‖ ≤ C * (‖u i n‖ + ‖u j m‖) * ‖u i n - u j m‖) :
    ∃ Q : V, (val Q : D → ℝ) =ᵐ[ν] (fun x => F₀ true x - F₀ false x) ∧
      ‖Q‖ ≤ C * (‖u₀ true‖ + ‖u₀ false‖) * ‖u₀ true - u₀ false‖ := by
  have hbase (i : Bool) (n : ℕ) := hpair i false n 0
  choose r hr _ using hbase
  have hdiff (i j : Bool) (n m : ℕ) :
      ‖r i n - r j m‖ ≤ C * (‖u i n‖ + ‖u j m‖) * ‖u i n - u j m‖ := by
    obtain ⟨q, hq, hn⟩ := hpair i j n m
    have he : r i n - r j m = q := by
      apply Wkp.ext 3
      apply Lp.ext
      filter_upwards [value_sub_ae (r i n) (r j m), hr i n, hr j m, hq] with x hx hi hj hq
      rw [hx, hi, hj, hq]
      ring
    rwa [he]
  have hc (i : Bool) : CauchySeq (r i) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have hf : Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have hs : Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have h₁ := (hu i).comp hf
    have h₂ := (hu i).comp hs
    have ht : Tendsto (fun n : ℕ × ℕ =>
        C * (‖u i n.1‖ + ‖u i n.2‖) * ‖u i n.1 - u i n.2‖) atTop (nhds 0) := by
      simpa only [Function.comp_apply, sub_self, norm_zero, mul_zero] using
        (tendsto_const_nhds.mul (h₁.norm.add h₂.norm)).mul (h₁.sub h₂).norm
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [dist_eq_norm]; exact hdiff i i n.1 n.2) ht
  have hlimit (i : Bool) :
      ∀ᵐ x ∂ν, Tendsto (fun n => val (r i n) x) atTop
        (nhds (F₀ i x - F false 0 x)) := by
    have hh : ∀ᵐ x ∂ν, ∀ n, val (r i n) x = F i n x - F false 0 x :=
      ae_all_iff.mpr (hr i)
    filter_upwards [hh, hF i] with x hx hFx
    simpa only [hx] using hFx.sub (tendsto_const_nhds (x := F false 0 x))
  obtain ⟨R, hRlim, hR⟩ := exists_h3_graph_limit (r true) (hc true) _ (hlimit true)
  obtain ⟨S, hSlim, hS⟩ := exists_h3_graph_limit (r false) (hc false) _ (hlimit false)
  refine ⟨R - S, ?_, ?_⟩
  · filter_upwards [value_sub_ae R S, hR, hS] with x hx hxR hxS
    rw [hx, hxR, hxS]
    ring
  · exact norm_h3_remainder_sub_le_of_graph_limits hRlim hSlim (hu true).norm (hu false).norm
      ((hu true).sub (hu false)).norm (Eventually.of_forall fun n => hdiff true false n n)

#print axioms exists_h3_nonlinear_difference_of_graph_approximations
end PLaplaceGenus.Wolff
