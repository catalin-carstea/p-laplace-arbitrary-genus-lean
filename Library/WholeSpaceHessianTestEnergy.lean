import WholeSpaceHessianEntriesTest
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Density
import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace Laplacian
open scoped ENNReal InnerProductSpace Distributions ContDiff LineDeriv Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Vol" => (volume : Measure E)
local notation "ν" => (Measure.restrict (volume : Measure E) ((⊤ : Opens E) : Set E))
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem lp_two_whole_norm_eq (u : Lp ℝ 2 ν) (v : Lp ℝ 2 Vol)
    (h : (u : E → ℝ) =ᵐ[Vol] (v : E → ℝ)) : ‖u‖ = ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hμ : ν = Vol := by simp only [Opens.coe_top, Measure.restrict_univ]
  exact congrArg ENNReal.toReal ((congrArg (fun μ : Measure E => eLpNorm (u : E → ℝ) 2 μ) hμ).trans (eLpNorm_congr_ae h))

abbrev testSchwartz (φ : 𝓓((⊤ : Opens E), ℝ)) : SchwartzMap E ℝ :=
  φ.hasCompactSupport.toSchwartzMap φ.contDiff

abbrev testHessian (φ : 𝓓((⊤ : Opens E), ℝ)) :=
  Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := Vol) (p := 2) 2 φ)

theorem testHessian_entry_norm (v w : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖(weakHessianEntry v w).compLpL 2 ν (testHessian φ)‖ =
      ‖(∂_{v} (∂_{w} (testSchwartz φ))).toLp 2 Vol‖ := by
  apply lp_two_whole_norm_eq
  exact (weakHessianEntry_test_eq_secondSchwartz v w φ).trans
    (SchwartzMap.coeFn_toLp (∂_{v} (∂_{w} (testSchwartz φ))) 2 Vol).symm

theorem testHessian_trace_norm (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ‖(traceCLM ℝ E).compLpL 2 ν (testHessian φ)‖ = ‖(Δ (testSchwartz φ)).toLp 2 Vol‖ := by
  apply lp_two_whole_norm_eq
  have ht := (traceCLM ℝ E).coeFn_compLpL (testHessian φ)
  have hφ := Wkp.trace_iteratedGradient_ofTestFunctionₗ_ae_eq (mu := Vol) (p := 2) φ
  have hν : Vol ≤ ν := by simp only [Opens.coe_top, Measure.restrict_univ, le_rfl]
  have htr := (ht.trans hφ).filter_mono (ae_mono hν)
  have hLap : ((Δ (testSchwartz φ) : SchwartzMap E ℝ) : E → ℝ) = Δ (φ : E → ℝ) := by
    funext x
    exact SchwartzMap.laplacian_apply (testSchwartz φ) x
  exact htr.trans (((SchwartzMap.coeFn_toLp (Δ (testSchwartz φ)) 2 Vol).trans
    (EventuallyEq.of_eq hLap)).symm)

theorem schwartz_real_hessian_energy {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (s : SchwartzMap E ℝ) :
    ∑ i, ∑ j, ‖(∂_{b i} (∂_{b j} s)).toLp 2 Vol‖ ^ 2 = ‖(Δ s).toLp 2 Vol‖ ^ 2 := by
  let L := Complex.ofRealCLM
  have hNorm (f : SchwartzMap E ℝ) : ‖(f.postcompCLM L).toLp 2 Vol‖ = ‖f.toLp 2 Vol‖ := by
    rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae (f.postcompCLM L).continuous.aestronglyMeasurable
      f.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [SchwartzMap.postcompCLM_apply]
      exact Complex.norm_real _)
  have h := SchwartzMap.sum_sum_norm_toLp_lineDerivOp_lineDerivOp_sq b (s.postcompCLM L)
  simp only [SchwartzMap.lineDerivOp_postcompCLM, SchwartzMap.laplacian_postcompCLM, hNorm] at h
  exact h

set_option maxHeartbeats 570000 in
/-- The sharp Cartesian Hessian energy identity on the test-function
subspace, via the whole-space Schwartz identity. -/
theorem wholeSpace_weakHessian_test_energy_eq_trace {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    let u := Wkp.ofTestFunctionₗ (mu := Vol) (p := 2) 2 φ
    ∑ i, ∑ j, ‖(weakHessianEntry (b i) (b j)).compLpL 2 ν (Wkp.iteratedGradient 1 u)‖ ^ 2 =
      ‖(traceCLM ℝ E).compLpL 2 ν (Wkp.iteratedGradient 1 u)‖ ^ 2 := by
  intro u
  let s := testSchwartz φ
  have hA := fun i j => testHessian_entry_norm (b i) (b j) φ
  have hT := testHessian_trace_norm φ
  let q (i j : ι) : ℝ := ‖(∂_{b i} (∂_{b j} s)).toLp 2 Vol‖
  let k : ℝ := ‖(Δ s).toLp 2 Vol‖
  have hSchwartz : ∑ i, ∑ j, q i j ^ (2 : ℕ) = k ^ (2 : ℕ) :=
    schwartz_real_hessian_energy b s
  have hh (i j : ι) :
      ‖(weakHessianEntry (b i) (b j)).compLpL 2 ν (Wkp.iteratedGradient 1 u)‖ ^ (2 : ℕ) =
        q i j ^ (2 : ℕ) := congrArg (fun z : ℝ => z ^ (2 : ℕ)) (hA i j)
  have hL : (∑ i, ∑ j, ‖(weakHessianEntry (b i) (b j)).compLpL 2 ν
      (Wkp.iteratedGradient 1 u)‖ ^ (2 : ℕ)) = ∑ i, ∑ j, q i j ^ (2 : ℕ) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hh i j
  exact hL.trans (hSchwartz.trans (congrArg (fun z : ℝ => z ^ (2 : ℕ)) hT.symm))

end PLaplaceGenus

#print axioms PLaplaceGenus.wholeSpace_weakHessian_test_energy_eq_trace
