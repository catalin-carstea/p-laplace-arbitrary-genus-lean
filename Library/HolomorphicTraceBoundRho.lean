import HolomorphicTraceBoundPlanar

/-!
# The strictly subharmonic weight `ρ` of Lemma 7 in a chart

`Δ |f|² = 4 |f'|²` for holomorphic `f`; in particular `Δ |z|² = 4`.
-/

open Set Filter Function TauCeti Complex
open scoped Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

theorem htb_fderiv_holomorphic_apply {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (w : ℂ) :
    fderiv ℝ f z w = deriv f z * w := by
  rw [(hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

theorem htb_dz_holomorphic {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dz f z = deriv f z := by
  rw [htb_dz_eq_half_fderiv, htb_fderiv_holomorphic_apply hf, htb_fderiv_holomorphic_apply hf]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`Δ |f|² = 4 |f'|²`** for `f` holomorphic on an open `U`. -/
theorem laplacian_normSq_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    Δ (fun w => ‖f w‖ ^ 2) z = 4 * ‖deriv f z‖ ^ 2 := by
  have hn : U ∈ 𝓝 z := hU.mem_nhds hz
  have hfa : ∀ w ∈ U, DifferentiableAt ℂ f w := fun w hw => hf.differentiableAt (hU.mem_nhds hw)
  have hfR : ContDiffOn ℝ 2 f U := (hf.contDiffOn hU).restrict_scalars ℝ
  have hfz : ContDiffAt ℝ 2 f z := hfR.contDiffAt hn
  -- the complex function `F = f · conj f`
  set F : ℂ → ℂ := fun w => f w * conj (f w)
  have hFr : F = fun w => ((‖f w‖ ^ 2 : ℝ) : ℂ) := by
    funext w; simp only [F]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hρ : ContDiffAt ℝ 2 (fun w => ‖f w‖ ^ 2) z := by
    exact (contDiff_norm_sq ℝ).contDiffAt.comp z hfz
  have hF2 : ContDiffAt ℝ 2 F z := by
    rw [hFr]; exact Complex.ofRealCLM.contDiff.contDiffAt.comp z hρ
  -- `∂F = f' conj f` near `z`
  have hdzF : dz F =ᶠ[𝓝 z] fun w => deriv f w * conj (f w) := by
    filter_upwards [hn] with w hw
    have h1 : DifferentiableAt ℝ f w := (hfa w hw).restrictScalars ℝ
    have h2 : DifferentiableAt ℝ (fun w => conj (f w)) w :=
      (Complex.conjCLE.differentiableAt).comp w h1
    simp only [F]
    rw [dz_mul h1 h2, dz_conj_comp (hfa w hw), htb_dz_holomorphic (hfa w hw)]
    ring
  have hf' : DifferentiableAt ℂ (deriv f) z :=
    (hf.deriv hU).differentiableAt hn
  have hdd : dzbar (dz F) z = deriv f z * conj (deriv f z) := by
    have he : dzbar (dz F) z = dzbar (fun w => deriv f w * conj (f w)) z := by
      simp only [dzbar, conjWirtingerDeriv_apply, hdzF.fderiv_eq]
    have hc : DifferentiableAt ℝ (fun w => conj (f w)) z :=
      (Complex.conjCLE.differentiableAt).comp z ((hfa z hz).restrictScalars ℝ)
    rw [he, dzbar_mul (hf'.restrictScalars ℝ) hc,
      dzbar_conj_comp (hfa z hz), dzbar_eq_zero_of_differentiableAt hf']
    ring
  have h4 := htb_four_dzbar_dz_eq_laplacian hF2
  rw [hdd, hFr] at h4
  have hΔ : Δ (fun w => ((‖f w‖ ^ 2 : ℝ) : ℂ)) z = ((Δ (fun w => ‖f w‖ ^ 2) z : ℝ) : ℂ) :=
    hρ.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  rw [hΔ, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h4
  exact_mod_cast h4.symm

/-- `Δ |z|² = 4`. -/
theorem laplacian_normSq_id (z : ℂ) : Δ (fun w : ℂ => ‖w‖ ^ 2) z = 4 := by
  have := laplacian_normSq_holomorphic isOpen_univ differentiableOn_id (mem_univ z)
  simpa using this

end PLaplaceGenus

#print axioms PLaplaceGenus.laplacian_normSq_holomorphic
#print axioms PLaplaceGenus.laplacian_normSq_id
