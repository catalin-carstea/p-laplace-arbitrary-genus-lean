import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FunProp

open Filter Set
open scoped Topology

namespace PLaplaceGenus.Wolff

/-- A common positive wavelength budget satisfies the disc, contraction
and noncriticality inequalities. -/
theorem exists_uniform_wolffWavelength
    {ε δ radius floor : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hRadius : 0 < radius) (hFloor : 0 < floor) (C_R C_E C_N K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ h ∈ Ioc (0 : ℝ) η,
      h ≤ ε ∧ h ≤ 1 ∧ 2*h ≤ δ/4 ∧ 3*h ≤ δ/2 ∧ h^2 ≤ radius ∧
      C_R * (C_E + C_N) * h ≤ 1 ∧ 2 * C_R * C_N * h < 1 ∧ K * h^3 < floor := by
  have hNear (f : ℝ → ℝ) (hf : Continuous f) {L : ℝ} (hL : 0 < L) (h₀ : f 0 = 0) :
      ∀ᶠ h in 𝓝 (0 : ℝ), f h < L :=
    (hf.continuousAt.eventually_lt continuousAt_const) (h₀.symm ▸ hL)
  have he := hNear id continuous_id hε rfl
  have hOne := hNear id continuous_id (zero_lt_one : (0 : ℝ) < 1) rfl
  have hTwo := hNear (fun h => 2*h) (by fun_prop) (div_pos hδ (by norm_num : (0 : ℝ) < 4)) (by simp)
  have hThree := hNear (fun h => 3*h) (by fun_prop) (half_pos hδ) (by simp)
  have hRad := hNear (fun h => h^2) (by fun_prop) hRadius (by simp)
  have hSelf := hNear (fun h => C_R * (C_E + C_N) * h) (by fun_prop)
    (zero_lt_one : (0 : ℝ) < 1) (by simp)
  have hContr := hNear (fun h => 2 * C_R * C_N * h) (by fun_prop)
    (zero_lt_one : (0 : ℝ) < 1) (by simp)
  have hGap := hNear (fun h => K * h^3) (by fun_prop) hFloor (by simp)
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] 0,
      h ≤ ε ∧ h ≤ 1 ∧ 2*h ≤ δ/4 ∧ 3*h ≤ δ/2 ∧ h^2 ≤ radius ∧
      C_R * (C_E + C_N) * h ≤ 1 ∧ 2 * C_R * C_N * h < 1 ∧ K * h^3 < floor := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [he,hOne,hTwo,hThree,hRad,hSelf,hContr,hGap] with h hε h1 h2 h3 hr hs hc hg
    exact ⟨hε.le,h1.le,h2.le,h3.le,hr.le,hs.le,hc,hg⟩
  obtain ⟨η,hη,hData⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hAll
  exact ⟨η,hη,fun _ hh => hData hh⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_wolffWavelength
