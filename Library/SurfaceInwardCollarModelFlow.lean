import SurfaceInwardCollarEntry
import TauCeti.Analysis.ODE.LocalFlow

/-!
# The forward local flow of an inward field on the model half-plane

For a smooth field `v` on a neighbourhood of a point `p` of the plane that points strictly inward
along the line `{q | q 0 = 0}`, the Tau Ceti local flow `Φ` is jointly smooth at `(p, 0)`, is a
flow (`Φ x 0 = x`, `Φ x (t + u) = Φ (Φ x t) u`), solves the equation near `(p, 0)`, and carries
every nearby point of the closed half-plane into the open half-plane at all small positive times.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace PLaplaceGenus.SurfaceInwardCollar

/-- **Forward half-plane local flow.** -/
theorem exists_forward_halfPlane_localFlow (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    {p : EuclideanSpace ℝ (Fin 2)} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hv : ContDiffOn ℝ ∞ v s) (hs : s ∈ 𝓝 p) (hin : ∀ q ∈ s, q 0 = 0 → 0 < v q 0) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2),
      ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Φ z.1 z.2) (p, 0) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∃ U ∈ 𝓝 p, ∃ T > 0, ∀ q ∈ U,
        (∀ t ∈ Ioo (-T) T, HasDerivAt (Φ q) (v (Φ q t)) t ∧ Φ q t ∈ s) ∧
        (0 ≤ q 0 → ∀ t ∈ Ioc 0 (T / 2), 0 < Φ q t 0) := by
  have hv' : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) v s := by simpa using hv
  -- 66dd4d8 replaces A.1 `ODE.exists_contDiffAt_localFlow` by `ODE.exists_contDiffOn_localFlow`.
  obtain ⟨Φ, U₀, hU₀, hpU₀, hΦU₀, hΦ0, hΦadd, hΦderiv⟩ :=
    ODE.exists_contDiffOn_localFlow (n := (⊤ : ℕ∞)) v hv' hs
  have hΦ := hΦU₀.contDiffAt (hU₀.mem_nhds hpU₀)
  have hΦ' : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Φ z.1 z.2) (p, 0) := by
    simpa using hΦ
  have hmem : ∀ᶠ z in 𝓝 ((p, 0) : EuclideanSpace ℝ (Fin 2) × ℝ), Φ z.1 z.2 ∈ s := by
    have hc := hΦ.continuousAt.eventually_mem (s := s) (by simpa only [hΦ0] using hs)
    exact hc
  have hboth := hΦderiv.and hmem
  rw [nhds_prod_eq, eventually_prod_iff] at hboth
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := hboth
  obtain ⟨T, hT, hTb⟩ := Metric.eventually_nhds_iff.1 hpb
  refine ⟨Φ, hΦ', hΦ0, hΦadd, {x | pa x}, hpa, T, hT, fun q hq => ?_⟩
  have hloc : ∀ t ∈ Ioo (-T) T, HasDerivAt (Φ q) (v (Φ q t)) t ∧ Φ q t ∈ s := by
    intro t ht
    have htb : pb t := hTb (by
      rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨ht.1, ht.2⟩)
    exact hP hq htb
  refine ⟨hloc, fun hq0 => ?_⟩
  have hsub : Icc 0 (T / 2) ⊆ Ioo (-T) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine halfPlane_forward_entry (γ := Φ q) (W := v) (T := T / 2)
    (fun t ht => (hloc t (hsub ht)).1) (by rw [hΦ0]; exact hq0)
    (fun t ht h => hin _ (hloc t (hsub ht)).2 h)

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_forward_halfPlane_localFlow
