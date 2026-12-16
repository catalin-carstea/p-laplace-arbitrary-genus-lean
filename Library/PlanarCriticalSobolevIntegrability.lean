module

public import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Local.W1p
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Topology.Sets.Opens
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped NNReal ENNReal Topology

noncomputable section

namespace PLaplaceGenus

/-- The borderline planar Sobolev embedding for complex-valued
functions, with every finite target exponent and only local hypotheses. -/
theorem MemWkpLoc.memLpLoc_complex_of_two
    {Ω : Opens ℂ} {f : ℂ → ℂ} (hf : MemWkpLoc 2 Ω 1 f)
    (q : ℝ≥0) : MemLpLoc (q : ℝ≥0∞) Ω f := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  apply memLpLoc_iff.2
  intro K hKΩ hK
  obtain ⟨V, hKV, hVΩ, hVc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  have hReal (c : ℂ →L[ℝ] ℝ) : MemLp (fun z => c (f z)) q ((volume : Measure ℂ).restrict K) := by
    have hc := hf.clm_comp c
    obtain ⟨D, hD, _⟩ := hc.exists_weakFDeriv_of_isOpen
    obtain ⟨v, hv, _⟩ := hc.exists_w1p hD hVc hVΩ
    have hv₂ := W1p.memLp_value_of_isCompact_closure_of_finrank_le
      (by norm_num [Complex.finrank_real_complex] : (Module.finrank ℝ ℂ : ℝ≥0∞) ≤ 2)
      (by rwa [hK.isClosed.closure_eq])
      (by simpa only [hK.isClosed.closure_eq] using hKV) q v
    exact hv₂.ae_eq (ae_mono (Measure.restrict_mono_set _ hKV) hv)
  have hRe := Complex.ofRealCLM.comp_memLp' (hReal Complex.reCLM)
  have hIm := (Complex.I • Complex.ofRealCLM).comp_memLp' (hReal Complex.imCLM)
  refine (hRe.add hIm).ae_eq (Eventually.of_forall fun z => ?_)
  change (f z).re + Complex.I * (f z).im = f z
  rw [mul_comm Complex.I, Complex.re_add_im]

end PLaplaceGenus

#print axioms PLaplaceGenus.MemWkpLoc.memLpLoc_complex_of_two
