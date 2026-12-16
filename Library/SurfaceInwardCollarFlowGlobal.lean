import SurfaceInwardCollarEntry
import TauCeti.Analysis.ODE.InitialCondition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A globally smooth forward flow for an inward field on the model half-plane

A field smooth on an open set `s` of the plane is cut off to a globally smooth, compactly
supported, hence globally Lipschitz field agreeing with it near a point `p`. Its global flow is
jointly smooth in initial point and time, satisfies the flow law for all times, solves the
original equation near `p` for small times, and pushes the closed half-plane near `p` into the
open half-plane at small positive times if the field is inward along the boundary line.
-/

open Set Filter Topology Metric
open scoped ContDiff NNReal

namespace PLaplaceGenus.SurfaceInwardCollar

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Cut a locally smooth field off to a globally smooth Lipschitz field near a point. -/
theorem exists_global_cutoff_field {W : E2 → E2} {s : Set E2} (hso : IsOpen s)
    (hW : ContDiffOn ℝ ∞ W s) {p : E2} (hp : p ∈ s) :
    ∃ r > 0, ball p r ⊆ s ∧ ∃ g : E2 → E2, ContDiff ℝ ∞ g ∧ (∃ K, LipschitzWith K g) ∧
      EqOn g W (ball p r) := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hso p hp
  let χ : ContDiffBump p :=
    { rIn := ε / 4, rOut := ε / 2, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  let g : E2 → E2 := fun z => χ z • W z
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ ball p ε
    · exact χ.contDiffAt.smul (hW.contDiffAt (hso.mem_nhds (hεs hz)))
    · have hzt : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro h
        exact hz (lt_of_le_of_lt (mem_closedBall.1 h) (by change ε / 2 < ε; linarith))
      have h0 : (χ : E2 → ℝ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hzt
      refine (contDiffAt_const (c := (0 : E2))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [g, hy]
  have hcs : HasCompactSupport g := χ.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hg.lipschitzWith_of_hasCompactSupport hcs (by simp)
  refine ⟨ε / 4, by positivity, (ball_subset_ball (by linarith)).trans hεs, g, hg, ⟨K, hK⟩,
    fun z hz => ?_⟩
  have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
  simp [g, this]

/-- **Globally smooth forward half-plane flow.** -/
theorem exists_global_forward_flow {W : E2 → E2} {s : Set E2} (hso : IsOpen s)
    (hW : ContDiffOn ℝ ∞ W s) {p : E2} (hp : p ∈ s) (hin : ∀ q ∈ s, q 0 = 0 → 0 < W q 0) :
    ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∃ U : Set E2, IsOpen U ∧ p ∈ U ∧ ∃ T > 0, ∀ q ∈ U,
        (∀ t ∈ Ioo (-T) T, HasDerivAt (Φ q) (W (Φ q t)) t ∧ Φ q t ∈ s) ∧
        (0 ≤ q 0 → ∀ t ∈ Ioc 0 (T / 2), 0 < Φ q t 0) := by
  obtain ⟨r, hr, hrs, g, hg, ⟨K, hK⟩, hgW⟩ := exists_global_cutoff_field hso hW hp
  have hΦ : ContDiff ℝ ∞ (fun z : E2 × ℝ => ODE.globalSolution g hK z.1 z.2) := by
    have hg' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) g := by simpa using hg
    simpa using ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) g hK hg'
  have hΦ0 : ∀ x, ODE.globalSolution g hK x 0 = x := ODE.globalSolution_zero g hK
  have hΦadd := ODE.globalSolution_add g hK
  have hΦd := ODE.hasDerivAt_globalSolution g hK
  generalize ODE.globalSolution g hK = Φ at hΦ hΦ0 hΦadd hΦd
  -- small times from points near `p` stay in `ball p r`, where `g = W`
  have hopen : IsOpen ((fun z : E2 × ℝ => Φ z.1 z.2) ⁻¹' ball p r) :=
    isOpen_ball.preimage hΦ.continuous
  have hmem : ((p, (0 : ℝ)) : E2 × ℝ) ∈ (fun z : E2 × ℝ => Φ z.1 z.2) ⁻¹' ball p r := by
    simp only [mem_preimage, hΦ0]
    exact mem_ball_self hr
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds hmem)
  obtain ⟨T, hT, hTv⟩ := Metric.mem_nhds_iff.1 hv
  have hball : ∀ q ∈ interior u, ∀ t ∈ Ioo (-T) T, Φ q t ∈ ball p r := by
    intro q hq t ht
    have htv : t ∈ v := hTv (by rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht)
    have h := huv (show (q, t) ∈ u ×ˢ v from ⟨interior_subset hq, htv⟩)
    rw [mem_preimage] at h
    exact h
  refine ⟨Φ, hΦ, hΦ0, hΦadd, interior u, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hu, T, hT, fun q hq => ?_⟩
  have hloc : ∀ t ∈ Ioo (-T) T, HasDerivAt (Φ q) (W (Φ q t)) t ∧ Φ q t ∈ s := by
    intro t ht
    have hb := hball q hq t ht
    refine ⟨?_, hrs hb⟩
    rw [← hgW hb]
    exact hΦd q t
  refine ⟨hloc, fun hq0 => ?_⟩
  have hsub : Icc 0 (T / 2) ⊆ Ioo (-T) T := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact halfPlane_forward_entry (γ := Φ q) (W := W) (T := T / 2)
    (fun t ht => (hloc t (hsub ht)).1) (by rw [hΦ0]; exact hq0)
    (fun t ht h => hin _ (hloc t (hsub ht)).2 h)

end PLaplaceGenus.SurfaceInwardCollar

#print axioms PLaplaceGenus.SurfaceInwardCollar.exists_global_forward_flow
