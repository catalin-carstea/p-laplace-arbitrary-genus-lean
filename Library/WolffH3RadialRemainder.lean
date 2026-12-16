module

public import WolffH3LocalRemainder
public import Proof.WolffFluxRemainder
import Proof.WolffSmoothFlux
import Mathlib.Tactic.Linarith

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace Metric TauCeti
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

omit [FiniteDimensional ℝ E] in
private theorem cutoff_scalar_remainder_eq_radial
    (p : ℝ) (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (hcut : ∀ x : E, (1 / 8 : ℝ) < ‖x‖ → J =ᶠ[𝓝 x] radialPFlux p)
    (read : E →L[ℝ] ℝ) (a z : E) (ha₁ : (1 / 2 : ℝ) ≤ ‖a‖)
    (ha₂ : ‖a‖ ≤ 2) (hz : ‖z‖ ≤ 1 / 4) :
    nonlinearRemainder (read ∘ J) a z = read (nonlinearRemainder (radialPFlux p) a z) := by
  have ha : (1 / 8 : ℝ) < ‖a‖ := by linarith
  have haz : (1 / 8 : ℝ) < ‖a + z‖ := by
    have hx : (1 / 4 : ℝ) ≤ ‖a + z‖ := by
      simpa using (radialPFlux_segment_annulus a z z ha₁ ha₂ hz hz
        (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
        (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)).1
    linarith
  have hd : fderiv ℝ (read ∘ J) a = read.comp (fderiv ℝ J a) :=
    ((read.hasFDerivAt (x := J a)).comp a
      ((hJ.differentiable (by simp) a).hasFDerivAt)).fderiv
  simp only [nonlinearRemainder, Function.comp_apply, hd, ContinuousLinearMap.comp_apply,
    (hcut (a + z) haz).eq_of_nhds, (hcut a ha).eq_of_nhds, (hcut a ha).fderiv_eq, map_sub]

/-- Local H³ estimate for every scalar readout of the radial Wolff flux remainder.
The cutoff is used only to compose smooth Hessian coefficients. The representative
is the uncut radial flux remainder on the prescribed annulus. -/
theorem exists_H3_radial_remainder_difference
    (hΩ : HasH3Mul Ω) (b : OrthonormalBasis ι ℝ E) (p : ℝ) (read : E →L[ℝ] ℝ)
    (B L : ℝ) (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : D → E × E × E) (z v : ι → V) (Z W Δ : ℝ),
      ContDiffOn ℝ 3 f Ω →
      (∀ x ∈ Ω, (1 / 2 : ℝ) ≤ ‖(f x).1‖ ∧ ‖(f x).1‖ ≤ 2 ∧
        ‖(f x).2.1‖ ≤ 1 / 4 ∧ ‖(f x).2.2‖ ≤ 1 / 4) →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B) →
      MemLp (iteratedFDeriv ℝ 2 f) 2 ν → MemLp (iteratedFDeriv ℝ 3 f) 2 ν →
      lpNorm (1 : D → ℝ) 2 ν + lpNorm (iteratedFDeriv ℝ 2 f) 2 ν +
        lpNorm (iteratedFDeriv ℝ 3 f) 2 ν ≤ L →
      0 ≤ Z → 0 ≤ W → 0 ≤ Δ →
      (∀ i, ‖z i‖ ≤ Z) → (∀ i, ‖v i‖ ≤ W) → (∀ i, ‖z i - v i‖ ≤ Δ) →
      (∀ i, (val (z i) : D → ℝ) =ᵐ[ν] fun x => b.repr (f x).2.1 i) →
      (∀ i, (val (v i) : D → ℝ) =ᵐ[ν] fun x => b.repr (f x).2.2 i) →
      ∃ R : V, (val R : D → ℝ) =ᵐ[ν] (fun x => read
        (nonlinearRemainder (radialPFlux p) (f x).1 (f x).2.1 -
          nonlinearRemainder (radialPFlux p) (f x).1 (f x).2.2)) ∧
        ‖R‖ ≤ C * (Z + W) * Δ := by
  let K : Set (E × E × E) :=
    closedBall 0 2 ×ˢ (closedBall 0 (1 / 4) ×ˢ closedBall 0 (1 / 4))
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨J, hJ, hcut⟩ := exists_smooth_radialPFlux_extension (E := E) p
    (r := 1 / 8) (by norm_num)
  obtain ⟨C, hC, hrem⟩ := exists_H3_scalar_remainder_difference hΩ b (read ∘ J)
    (read.contDiff.comp hJ) hK B L hB hL
  refine ⟨C, hC, ?_⟩
  intro f z v Z W Δ hf hann hfB hf₂ hf₃ hfL hZ hW hΔ hz hv hd hzval hvval
  have hmap : MapsTo f Ω K := by
    intro x hx
    obtain ⟨-, ha, hz, hv⟩ := hann x hx
    simpa only [K, mem_prod, mem_closedBall, dist_zero_right] using And.intro ha (And.intro hz hv)
  obtain ⟨R, hR, hN⟩ := hrem f z v Z W Δ hf hmap hfB hf₂ hf₃ hfL
    hZ hW hΔ hz hv hd hzval hvval
  refine ⟨R, ?_, hN⟩
  filter_upwards [hR, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
  obtain ⟨ha₁, ha₂, hz, hv⟩ := hann x hxΩ
  rw [hx, cutoff_scalar_remainder_eq_radial p J hJ hcut read _ _ ha₁ ha₂ hz,
    cutoff_scalar_remainder_eq_radial p J hJ hcut read _ _ ha₁ ha₂ hv, map_sub]

#print axioms exists_H3_radial_remainder_difference
end PLaplaceGenus.Wolff
