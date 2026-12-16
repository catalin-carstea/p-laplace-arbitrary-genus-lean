import GNSpineTransport

/-!
# Spines, IX: smooth concatenation of smooth pieces

A path with a smooth constant extension is *flat* at its end points (its extension is constant
outside `[0,1]`). Hence the concatenation `p.trans q` of two such paths again has a smooth
extension (`contMDiff_trans_extend`): near the junction, in the chart at the junction point, the
extension of `p.trans q` is `φ ∘ u + φ ∘ v - φ b` with `u = p.extend (2 ·)` and
`v = q.extend (2 · - 1)`, each constant on one side of `1/2`. Reversal keeps smoothness too
(`contMDiff_symm_extend`).

This lets a tree path of a spine be a *single* smooth piece, so that the fundamental cycle of a
cotree edge is a loop of three smooth pieces `τ(src e) ⬝ e ⬝ τ(tgt e)⁻¹`.
-/

noncomputable section
open Set Function Topology TauCeti
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

/-- **Smooth pieces concatenate to a smooth piece.** -/
theorem contMDiff_trans_extend {a b c : X} (p : Path a b) (q : Path b c)
    (hp : ContMDiff 𝓘(ℝ) I₂ ∞ p.extend) (hq : ContMDiff 𝓘(ℝ) I₂ ∞ q.extend) :
    ContMDiff 𝓘(ℝ) I₂ ∞ (p.trans q).extend := by
  set h : ℝ → X := ⇑(p.trans q).extend with hh
  let u : ℝ → X := fun t => p.extend (2 * t)
  let v : ℝ → X := fun t => q.extend (2 * t - 1)
  have hu : ContMDiff 𝓘(ℝ) I₂ ∞ u :=
    hp.comp (contDiff_const.mul contDiff_id).contMDiff
  have hv : ContMDiff 𝓘(ℝ) I₂ ∞ v :=
    hq.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
  have hu1 : ∀ t, 1 / 2 ≤ t → u t = b := fun t ht =>
    p.extend_of_one_le (by linarith)
  have hv0 : ∀ t, t ≤ 1 / 2 → v t = b := fun t ht =>
    q.extend_of_le_zero (by linarith)
  have hle : ∀ t, t ≤ 1 / 2 → h t = u t := fun t ht => p.extend_trans_of_le_half q ht
  have hge : ∀ t, 1 / 2 ≤ t → h t = v t := fun t ht => p.extend_trans_of_half_le q ht
  intro t₀
  rcases lt_trichotomy t₀ (1 / 2) with hlt | heq | hgt
  · refine (hu t₀).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    exact hle t (le_of_lt ht)
  · subst heq
    rw [contMDiffAt_iff_target]
    refine ⟨(p.trans q).continuous_extend.continuousAt, ?_⟩
    have hb : h (1 / 2) = b := (hle _ le_rfl).trans (hu1 _ le_rfl)
    rw [hb]
    have hbs : b ∈ (chartAt EM b).source := mem_chart_source EM b
    have hcu : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EM) ∞ (extChartAt I₂ b ∘ u) (1 / 2) := by
      refine (contMDiffAt_extChartAt' (I := I₂) ?_).comp (1 / 2) (hu (1 / 2))
      rw [hu1 _ le_rfl]; exact hbs
    have hcv : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, EM) ∞ (extChartAt I₂ b ∘ v) (1 / 2) := by
      refine (contMDiffAt_extChartAt' (I := I₂) ?_).comp (1 / 2) (hv (1 / 2))
      rw [hv0 _ le_rfl]; exact hbs
    have hsum := (hcu.add hcv).sub (contMDiffAt_const (c := extChartAt I₂ b b))
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [comp_apply, Pi.add_apply]
    rcases le_total t (1 / 2) with ht | ht
    · rw [hle t ht, hv0 t ht]; abel
    · rw [hge t ht, hu1 t ht]; abel
  · refine (hv t₀).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    exact hge t (le_of_lt ht)

omit [IsManifold I₂ ∞ X] in
/-- Reversal keeps a smooth piece smooth. -/
theorem contMDiff_symm_extend {a b : X} (p : Path a b) (hp : ContMDiff 𝓘(ℝ) I₂ ∞ p.extend) :
    ContMDiff 𝓘(ℝ) I₂ ∞ p.symm.extend := by
  have : (p.symm.extend : ℝ → X) = p.extend ∘ fun t => 1 - t := funext p.extend_symm_apply
  rw [this]
  exact hp.comp (contDiff_const.sub contDiff_id).contMDiff

omit [ChartedSpace EM X] [IsManifold I₂ ∞ X] in
/-- The range of a concatenation. -/
theorem range_trans {a b c : X} (p : Path a b) (q : Path b c) :
    range (p.trans q) = range p ∪ range q := Path.trans_range p q

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.contMDiff_trans_extend
#print axioms PLaplaceGenus.GNIntegrate.contMDiff_symm_extend
#print axioms PLaplaceGenus.GNIntegrate.range_trans
