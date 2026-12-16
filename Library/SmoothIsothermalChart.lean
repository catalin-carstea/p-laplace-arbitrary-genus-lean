import LocalIsothermalChart
import ChartWeakWirtingerTransport
import PlanarSmoothStreamCoordinate
import StreamDensityAlgebra

/-!
# Theorem A.1, step B4a: smooth local isothermal charts

A smooth positive determinant-one conductivity is transformed to the identity
near each interior point by a coordinate that is smooth near that point. The
`C¹` chart comes from `exists_normalizedConductivityChart_of_contDiffOn`. Its two
real components are a potential and its stream for the density, so interior
elliptic regularity (`planar_contDiffOn_of_c1_stream`) makes both smooth.
-/

open Set Metric Matrix
open scoped ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

theorem chartComplexIso_single (i : Fin 2) :
    chartComplexIso (EuclideanSpace.single i (1 : ℝ)) = ![(1 : ℂ), Complex.I] i := by
  fin_cases i <;> simp [chartComplexIso]

/-- The real part of a map of the complex coordinate, read in chart
coordinates, has the first row of the real Jacobian as its covector. -/
theorem planarClassicalCovector_re_chartComplex {f : ℂ → ℂ} {q : E}
    (hf : DifferentiableAt ℝ f (chartComplexIso q)) :
    planarClassicalCovector (fun x => (f (chartComplexIso x)).re) q =
      complexRealJacobian (fderiv ℝ f (chartComplexIso q)) 0 := by
  have hD : HasFDerivAt (fun x => (f (chartComplexIso x)).re)
      (Complex.reCLM.comp ((fderiv ℝ f (chartComplexIso q)).comp
        (chartComplexIso.toContinuousLinearEquiv.toContinuousLinearMap))) q :=
    Complex.reCLM.hasFDerivAt.comp q
      (hf.hasFDerivAt.comp q chartComplexIso.toContinuousLinearEquiv.hasFDerivAt)
  funext i
  simp only [planarClassicalCovector, hD.fderiv]
  fin_cases i <;> simp [chartComplexIso_single, complexRealJacobian]

/-- The imaginary part gives the second row. -/
theorem planarClassicalCovector_im_chartComplex {f : ℂ → ℂ} {q : E}
    (hf : DifferentiableAt ℝ f (chartComplexIso q)) :
    planarClassicalCovector (fun x => (f (chartComplexIso x)).im) q =
      complexRealJacobian (fderiv ℝ f (chartComplexIso q)) 1 := by
  have hD : HasFDerivAt (fun x => (f (chartComplexIso x)).im)
      (Complex.imCLM.comp ((fderiv ℝ f (chartComplexIso q)).comp
        (chartComplexIso.toContinuousLinearEquiv.toContinuousLinearMap))) q :=
    Complex.imCLM.hasFDerivAt.comp q
      (hf.hasFDerivAt.comp q chartComplexIso.toContinuousLinearEquiv.hasFDerivAt)
  funext i
  simp only [planarClassicalCovector, hD.fderiv]
  fin_cases i <;> simp [chartComplexIso_single, complexRealJacobian]

theorem planarClassicalCovector_neg {u : E → ℝ} {q : E} :
    planarClassicalCovector (fun x => -u x) q = -planarClassicalCovector u q := by
  funext i
  simp [planarClassicalCovector]

/-- **Smooth local isothermal coordinates** for a smooth positive
determinant-one conductivity. -/
theorem exists_smooth_normalizedConductivityChart {A : ℂ → Mat₂} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) (ball c r))
    (hPos : ∀ z ∈ ball c r, (A z).PosDef)
    (hdet : ∀ z ∈ ball c r, (A z).det = 1) :
    ∃ s > 0, s ≤ r ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      ContDiffOn ℝ ∞ e (ball c s) ∧
      ∀ z ∈ ball c s, let P := complexRealJacobian (fderiv ℝ e z)
        0 < P.det ∧ P.det⁻¹ • (P * A z * Pᵀ) = 1 := by
  obtain ⟨s, hs, hsr, e, he, he', hE⟩ := exists_normalizedConductivityChart_of_contDiffOn hr
    (fun i j => (hA i j).of_le (by exact_mod_cast le_top)) hPos hdet
  refine ⟨s, hs, hsr, e, he, he', ?_, hE⟩
  let φ := chartComplexIso
  let S : Set E := φ ⁻¹' ball c s
  have hS : IsOpen S := isOpen_ball.preimage φ.continuous
  let a : E → Mat₂ := fun q => A (φ q)
  have hsub : ball c s ⊆ ball c r := ball_subset_ball hsr
  have ha : ∀ i j, ContDiffOn ℝ ∞ (fun q => a q i j) S := fun i j =>
    ((hA i j).mono hsub).comp φ.contDiff.contDiffOn (fun _ hq => hq)
  have haPos : ∀ q ∈ S, (a q).PosDef := fun q hq => hPos _ (hsub hq)
  have hadet : ∀ q ∈ S, (a q).det = 1 := fun q hq => hdet _ (hsub hq)
  let u : E → ℝ := fun q => (e (φ q)).re
  let v : E → ℝ := fun q => (e (φ q)).im
  have heφ : ContDiff ℝ 1 (fun q => e (φ q)) := he.comp φ.contDiff
  have hu : ContDiff ℝ 1 u := Complex.reCLM.contDiff.comp heφ
  have hv : ContDiff ℝ 1 v := Complex.imCLM.contDiff.comp heφ
  have hdiff (q : E) : DifferentiableAt ℝ e (φ q) :=
    (he.differentiable (by norm_num)) (φ q)
  have hstream : ∀ q ∈ S, planarClassicalCovector v q =
      streamCovector (a q) (planarClassicalCovector u q) := by
    intro q hq
    obtain ⟨hP, hP'⟩ := hE (φ q) hq
    rw [planarClassicalCovector_re_chartComplex (hdiff q),
      planarClassicalCovector_im_chartComplex (hdiff q)]
    exact streamCovector_eq_of_push_normalizedDensity hP.ne' hP'
  have hu' : ContDiffOn ℝ ∞ u S :=
    planar_contDiffOn_of_c1_stream hS ha haPos hu.contDiffOn hv.contDiffOn hstream
  have hstream' : ∀ q ∈ S, planarClassicalCovector (fun x => -u x) q =
      streamCovector (a q) (planarClassicalCovector v q) := by
    intro q hq
    rw [hstream q hq, streamCovector_streamCovector (haPos q hq) (hadet q hq),
      planarClassicalCovector_neg]
  have hv' : ContDiffOn ℝ ∞ v S :=
    planar_contDiffOn_of_c1_stream hS ha haPos hv.contDiffOn hu.neg.contDiffOn hstream'
  have heS : ContDiffOn ℝ ∞ (fun q => e (φ q)) S := by
    have h := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hu'.prodMk hv')
    refine h.congr fun q _ => ?_
    simp [u, v, Complex.equivRealProdCLM_symm_apply]
  have hcomp := heS.comp (φ.symm.contDiff.contDiffOn : ContDiffOn ℝ ∞ φ.symm (ball c s))
    (fun z hz => by simpa [S] using hz)
  refine hcomp.congr fun z _ => ?_
  simp

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_normalizedConductivityChart
