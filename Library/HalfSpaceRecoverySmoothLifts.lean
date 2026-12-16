import DirichletLowerExponent
import TauCeti.Analysis.Sobolev.W1p.Restriction

open Filter MeasureTheory TauCeti Set TopologicalSpace
open scoped ENNReal Distributions Topology

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {U H : Opens E} [IsFiniteMeasure (μ.restrict (U : Set E))]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- An ambient homogeneous Dirichlet residual has smooth recovery lifts on
a bounded subdomain. The boundary variation is a genuine test function of
the ambient domain, so every approximate lift agrees with the common trace
near any point of the ambient boundary. -/
theorem exists_recoveryLifts_of_ambient_zeroTrace (hU : U ≤ H) (hpq : p ≤ q)
    (w : W1p μ H p) (hw : w ∈ w1p0Submodule μ H p)
    (g : W1p μ H p) (gq : W1p μ U q)
    (hg : W1p.ofExponentLEL hpq gq = W1p.restrictL hU g) :
    ∃ (φ : ℕ → 𝓓(H, ℝ)) (lift : ℕ → W1p μ U q),
      (∀ n, lift n = gq + W1p.restrictL hU (W1p.ofTestFunctionₗ μ H q (φ n))) ∧
      Tendsto (fun n => W1p.ofTestFunctionₗ μ H p (φ n)) atTop (𝓝 w) ∧
      Tendsto (fun n => W1p.ofExponentLEL hpq (lift n)) atTop
        (𝓝 (W1p.restrictL hU (g + w))) := by
  change w ∈ (w1p0Submodule μ H p : Set (W1p μ H p)) at hw
  rw [coe_w1p0Submodule] at hw
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hw
  choose φ hφ using hv
  let lift n := gq + W1p.restrictL hU (W1p.ofTestFunctionₗ μ H q (φ n))
  have hPhi : (fun n => W1p.ofTestFunctionₗ μ H p (φ n)) = v := funext hφ
  refine ⟨φ, lift, fun _ => rfl, hPhi.symm ▸ hvlim, ?_⟩
  have htest (n : ℕ) :
      W1p.ofExponentLEL hpq
        (W1p.restrictL hU (W1p.ofTestFunctionₗ μ H q (φ n))) = W1p.restrictL hU (v n) := by
    rw [← hφ n]
    apply W1p.ext_value
    apply Lp.ext
    rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
    exact (W1p.value_restrictL_ofTestFunctionₗ_ae hU (φ n)).trans
      (W1p.value_restrictL_ofTestFunctionₗ_ae hU (φ n)).symm
  have hlimit := ((W1p.restrictL (mu := μ) (p := p) hU).continuous.continuousAt.tendsto.comp hvlim).const_add
    (W1p.restrictL hU g)
  have he : (fun n => W1p.ofExponentLEL hpq (lift n)) =
      fun n => W1p.restrictL hU g + W1p.restrictL hU (v n) := by
    funext n
    rw [show lift n = _ from rfl, map_add, hg, htest]
  rw [he, map_add]
  exact hlimit

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_recoveryLifts_of_ambient_zeroTrace
