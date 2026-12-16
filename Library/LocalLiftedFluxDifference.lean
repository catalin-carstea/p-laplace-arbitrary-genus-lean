import LocalZeroTraceFluxDifference
import TauCeti.Analysis.Sobolev.W1p.Translation
import NonlinearDifferenceEnergy

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Distributions Gradient ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω V D : Opens E} {h : E} {J : E → E}

/-- Test the original translated flux with the cutoff times the difference
of the solution after subtracting its trace lift. -/
theorem integrable_inner_localWeakFlux_gradient_cutoff_lifted_difference
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hshift : MapsTo (· + h) Ω Ω) (hback : ∀ x, x + h ∈ Ω → x ∈ Ω)
    (u lift : W1p μ Ω p) (hz : u - lift ∈ w1p0Submodule μ Ω p)
    (hJ : MemLp J q (μ.restrict (Ω : Set E)))
    (hD : D ≤ Ω) (hV : V ≤ D) (hVD : MapsTo (· + h) V D)
    (hweak : ∀ φ : 𝓓(D, ℝ), ∫ x in (D : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψV : tsupport ψ ∩ (Ω : Set E) ⊆ V)
    {M : ℝ} (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgradM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M) :
    let a := fun x => W1p.gradient u (x + h) - W1p.gradient u x
    let b := fun x => W1p.gradient lift (x + h) - W1p.gradient lift x
    let δ := fun x => W1p.value (u - lift) (x + h) - W1p.value (u - lift) x
    let F := fun x => J (x + h) - J x
    let I := fun x => ⟪F x, ψ x • (a x - b x) + δ x • ∇ ψ x⟫_ℝ
    Integrable I (μ.restrict (Ω : Set E)) ∧ (∫ x in (Ω : Set E), I x ∂μ) = 0 := by
  intro a b δ F I
  let ν := μ.restrict (Ω : Set E)
  let z := u - lift
  have hpre : (· + h) ⁻¹' (Ω : Set E) = Ω :=
    Subset.antisymm (fun x hx => hback x hx) (fun x hx => hshift hx)
  have hmp : MeasurePreserving (· + h) ν ν := by
    have hs := (measurePreserving_add_right μ h).restrict_preimage Ω.isOpen.measurableSet
    rw [hpre] at hs
    exact hs
  have hgrad : (W1p.gradient z : E → E) =ᵐ[ν] W1p.gradient u - W1p.gradient lift := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hTest := integrable_inner_localWeakFlux_gradient_cutoff_zeroTrace_difference hshift hback
    z hz hJ hD hV hVD hweak hψ hψV hM hψM hgradM
  have hI : (fun x => ⟪F x, ψ x • (W1p.gradient z (x + h) - W1p.gradient z x) +
      δ x • ∇ ψ x⟫_ℝ) =ᵐ[ν] I := by
    filter_upwards [hgrad, hmp.quasiMeasurePreserving.ae_eq_comp hgrad] with x hx hx'
    change W1p.gradient z (x + h) = W1p.gradient u (x + h) - W1p.gradient lift (x + h) at hx'
    change ⟪F x, ψ x • (W1p.gradient z (x + h) - W1p.gradient z x) + δ x • ∇ ψ x⟫_ℝ =
      ⟪F x, ψ x • (a x - b x) + δ x • ∇ ψ x⟫_ℝ
    rw [hx', hx, Pi.sub_apply]
    congr 2
    dsimp only [a, b]
    abel_nf
  exact ⟨hTest.1.congr hI, (integral_congr_ae (hI.symm)).trans hTest.2⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_inner_localWeakFlux_gradient_cutoff_lifted_difference
