import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PortMathlibHarmonicAnalytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Topology.Connected.Basic

open Filter Topology Set
open scoped Laplacian

namespace PLaplaceGenus

/-- The second derivative along a line equals the iterated Fréchet derivative on `(v, v)`. -/
theorem deriv_deriv_line_eq {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    deriv (deriv (fun t : ℝ => u (z + t • v))) 0 = iteratedFDeriv ℝ 2 u z ![v, v] := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hd1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w := by
    filter_upwards [hu.eventually (by norm_num)] with w hw
    exact hw.differentiableAt (by norm_num)
  have hcont : ContinuousAt (fun t : ℝ => z + t • v) 0 := (hline 0).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (fun t : ℝ => u (z + t • v)) t = fderiv ℝ u (z + t • v) v := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (z + t • v) := by
      have ht : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
        simpa using hcont.tendsto
      exact ht.eventually hd1
    filter_upwards [this] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ u (z + t • v) v)
      (fderiv ℝ (fderiv ℝ u) z v v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := hline 0
    have h3 : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) (z + (0:ℝ) • v) := by
      simpa using hdu.hasFDerivAt
    have := (h3.comp_hasDerivAt (0:ℝ) h1)
    have := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0:ℝ) this
    simpa [Function.comp_def] using this
  rw [iteratedFDeriv_two_apply]
  have := h2.congr_of_eventuallyEq (f₁ := deriv (fun t : ℝ => u (z + t • v))) hev
  exact this.deriv

/-- Second-derivative test: at a local maximum of a `C²` function, the second derivative along
every line is nonpositive. -/
theorem iteratedFDeriv_two_nonpos_of_isLocalMax {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z)
    (hmax : IsLocalMax u z) (v : ℂ) : iteratedFDeriv ℝ 2 u z ![v, v] ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  rw [← deriv_deriv_line_eq hu v] at hpos
  set g : ℝ → ℝ := fun t => u (z + t • v) with hg
  have hcont : ContinuousAt (fun t : ℝ => z + t • v) 0 := by
    fun_prop
  have hz : (fun t : ℝ => z + t • v) 0 = z := by simp
  have hgmax : IsLocalMax g 0 := by
    have := hcont.eventually (hz ▸ hmax)
    exact this
  have hd0 : deriv g 0 = 0 := hgmax.deriv_eq_zero
  have hgc : ContinuousAt g 0 := by
    apply hu.continuousAt.comp_of_eq hcont (by simp)
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos hpos hd0 hgc
  have hconst : ∀ᶠ t in 𝓝 (0 : ℝ), g t = g 0 :=
    (hgmax.and hmin).mono fun t ht => le_antisymm ht.1 ht.2
  have hconst' : ∀ᶠ t in 𝓝 (0 : ℝ), deriv g t = 0 := by
    exact (hconst.eventually_nhds).mono fun t ht => by
      have : g =ᶠ[𝓝 t] fun _ => g 0 := ht
      simpa using this.deriv_eq
  have : deriv (deriv g) 0 = 0 := by
    have : deriv g =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := hconst'
    simpa using this.deriv_eq
  linarith

/-- A `C²` function with positive Laplacian has no local maximum in an open set. -/
theorem not_isLocalMax_of_laplacian_pos {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hΔ : ∀ z ∈ U, 0 < Δ u z) :
    ∀ z ∈ U, ¬ IsLocalMax u z := by
  intro z hz hmax
  have hca : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
  have h1 := iteratedFDeriv_two_nonpos_of_isLocalMax hca hmax 1
  have h2 := iteratedFDeriv_two_nonpos_of_isLocalMax hca hmax Complex.I
  have := hΔ z hz
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at this
  simp only at this
  linarith

/-- Maximum principle on a compact set for functions locally of the form `exp ∘ u` with `u`
strictly subharmonic: the maximum is attained on the frontier. -/
theorem exists_frontier_ge_of_locally_exp_strictSubharmonic {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) {Φ : ℂ → ℝ} (hΦc : ContinuousOn Φ K) (hΦ0 : ∀ z, 0 ≤ Φ z)
    (hloc : ∀ z ∈ interior K, 0 < Φ z → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ u : ℂ → ℝ,
      ContDiffOn ℝ 2 u U ∧ (∀ w ∈ U, 0 < Δ u w) ∧ ∀ w ∈ U, Φ w = Real.exp (u w)) :
    ∀ z ∈ K, ∃ w ∈ frontier K, Φ z ≤ Φ w := by
  obtain ⟨z0, hz0K, hz0max⟩ := hK.exists_isMaxOn hKne hΦc
  have hfne : (frontier K).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨hKne, ?_⟩
    intro h
    exact (noncompact_univ ℂ) (h ▸ hK)
  have key : ∃ w ∈ frontier K, Φ z0 ≤ Φ w := by
    by_cases hint : z0 ∈ interior K
    · by_cases hpos : 0 < Φ z0
      · exfalso
        obtain ⟨U, hU, hzU, u, hu, hΔ, hΦu⟩ := hloc z0 hint hpos
        refine not_isLocalMax_of_laplacian_pos hU hu hΔ z0 hzU ?_
        have : ∀ᶠ w in 𝓝 z0, w ∈ U ∧ w ∈ K := by
          filter_upwards [hU.mem_nhds hzU, isOpen_interior.mem_nhds hint] with w h1 h2
          replace h2 := interior_subset h2
          exact ⟨h1, h2⟩
        filter_upwards [this] with w hw
        have := hz0max hw.2
        simp only [Set.mem_ofPred_eq] at this
        rw [hΦu w hw.1, hΦu z0 hzU] at this
        exact Real.exp_le_exp.mp this
      · obtain ⟨w, hw⟩ := hfne
        refine ⟨w, hw, ?_⟩
        have : Φ z0 = 0 := le_antisymm (not_lt.mp hpos) (hΦ0 z0)
        rw [this]; exact hΦ0 w
    · refine ⟨z0, ?_, le_rfl⟩
      rw [frontier, hK.isClosed.closure_eq]
      exact ⟨hz0K, hint⟩
  obtain ⟨w, hw, hle⟩ := key
  intro z hz
  exact ⟨w, hw, (hz0max hz).trans hle⟩

/-- `sSup` form: the supremum of `Φ` over a compact `K` equals the supremum over its frontier. -/
theorem sSup_image_eq_sSup_image_frontier {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) {Φ : ℂ → ℝ} (hΦc : ContinuousOn Φ K) (hΦ0 : ∀ z, 0 ≤ Φ z)
    (hloc : ∀ z ∈ interior K, 0 < Φ z → ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ u : ℂ → ℝ,
      ContDiffOn ℝ 2 u U ∧ (∀ w ∈ U, 0 < Δ u w) ∧ ∀ w ∈ U, Φ w = Real.exp (u w)) :
    sSup (Φ '' K) = sSup (Φ '' frontier K) := by
  have hfK : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hfne : (frontier K).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨hKne, ?_⟩
    intro h
    exact (noncompact_univ ℂ) (h ▸ hK)
  have hmain := exists_frontier_ge_of_locally_exp_strictSubharmonic hK hKne hΦc hΦ0 hloc
  apply le_antisymm
  · apply csSup_le (hKne.image _)
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hle⟩ := hmain z hz
    exact hle.trans (le_csSup ((hK.isClosed.frontier_subset |> fun h => (hK.image_of_continuousOn hΦc).bddAbove.mono
      (image_mono h))) ⟨w, hw, rfl⟩)
  · exact csSup_le_csSup (hK.image_of_continuousOn hΦc).bddAbove (hfne.image _) (image_mono hfK)

/-- `log ‖B‖` is harmonic (Laplacian zero) on an open set where the holomorphic `B` does not vanish. -/
theorem laplacian_log_norm_eq_zero {U : Set ℂ} (hU : IsOpen U) {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B U) (hB0 : ∀ z ∈ U, B z ≠ 0) :
    ContDiffOn ℝ 2 (fun z => Real.log ‖B z‖) U ∧ ∀ z ∈ U, Δ (fun z => Real.log ‖B z‖) z = 0 := by
  have hA : AnalyticOnNhd ℂ B U := hB.analyticOnNhd hU
  have hH : ∀ z ∈ U, InnerProductSpace.HarmonicAt (fun z => Real.log ‖B z‖) z :=
    fun z hz => (hA z hz).harmonicAt_log_norm (hB0 z hz)
  refine ⟨fun z hz => (hH z hz).1.contDiffWithinAt, fun z hz => (hH z hz).2.self_of_nhds⟩

#print axioms not_isLocalMax_of_laplacian_pos
#print axioms exists_frontier_ge_of_locally_exp_strictSubharmonic
#print axioms sSup_image_eq_sSup_image_frontier
#print axioms laplacian_log_norm_eq_zero

end PLaplaceGenus
