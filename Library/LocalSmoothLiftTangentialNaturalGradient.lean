import LiftedQuotientBounds
import LocalTangentialNaturalGradient

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology InnerProductSpace Gradient Distributions ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U V D Ω : Opens E}

/-- A compactly supported smooth lift and a zero-trace remainder give a
tangential weak derivative of the natural gradient on every smaller patch
with a compact ambient cutoff, including cutoffs meeting the flat face. -/
theorem exists_weakLineDerivOn_naturalGradient_of_smooth_lift_local_weakFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate (ENNReal.ofReal p)]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {v : E} (hv : ‖v‖ = 1) (hUV : U ≤ Ω)
    (hshift : ∀ t : ℝ, MapsTo (· + t • v) Ω Ω)
    (hback : ∀ (t : ℝ) x, x + t • v ∈ Ω → x ∈ Ω)
    {L : E → E →L[ℝ] E} {m M Λ : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hL : ∀ x ∈ Ω, ‖L x‖ ≤ M ∧ ∀ z : E, m * ‖z‖ ≤ ‖L x z‖)
    (hLL : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖L y - L x‖ ≤ Λ * ‖y - x‖)
    (u lift : W1p μ Ω (ENNReal.ofReal p))
    (hz : u - lift ∈ w1p0Submodule μ Ω (ENNReal.ofReal p))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηU : ∀ x ∈ U, η x = 1)
    {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖∇ η x‖ ≤ B)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (hfval : (W1p.value lift : E → ℝ) =ᵐ[μ.restrict (Ω : Set E)] f)
    (hJ : MemLp (fun x => factoredGradientFlux (p - 2) (L x) (W1p.gradient u x)) q
      (μ.restrict (Ω : Set E)))
    (hD : D ≤ Ω) (hV : V ≤ D)
    (hηV : tsupport η ∩ (Ω : Set E) ⊆ V)
    (htV : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • v) V D)
    (hweak : ∀ φ : 𝓓(D, ℝ), ∫ x in (D : Set E),
      ⟪factoredGradientFlux (p - 2) (L x) (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0) :
    let N := fun x => radialGradientPower ((p - 2) / 2) (W1p.gradient u x)
    ∃ DN : E → E, HasWeakLineDerivOn μ U N DN v ∧
      MemLp N 2 (μ.restrict (U : Set E)) ∧ MemLp DN 2 (μ.restrict (U : Set E)) := by
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg := W1p.gradient_ae_eq_of_contDiffOn lift hf₁.contDiffOn hfval
  obtain ⟨Q, hQ, hEnergy⟩ := exists_uniform_lifted_tangential_quotient_energies
    (show 1 ≤ p by linarith) hv hshift hback u lift hz hf hfc hg
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  exact exists_weakLineDerivOn_naturalGradient_of_local_lifted_weakFlux hp e hv hUV
    hshift hback hm hM hΛ hL hLL u lift hz hη hηc hη01 hηU hB hgB hQ
    (hpos.mono fun t ht => hEnergy t ht) hJ hD hV hηV htV hweak

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_weakLineDerivOn_naturalGradient_of_smooth_lift_local_weakFlux
