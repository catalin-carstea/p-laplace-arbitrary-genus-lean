import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [HasContDiffBump (ℝ × E)]

/-- A finite-order ambient flow representative solves the original inward
field for short nonnegative times, uniformly for initial points near the
base point in the upper half-space. -/
theorem exists_halfSpaceInwardLocalFlow_finite (k : ℕ) (v : ℝ × E → ℝ × E)
    {U : Set (ℝ × E)} (hU : IsOpen U) {p : E} (hp : (0, p) ∈ U)
    (hv : ContDiffOn ℝ (k + 1 : ℕ) v (TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U))
    (hin : 0 < (v (0, p)).1) :
    ∃ Φ : (ℝ × E) → ℝ → ℝ × E,
      ContDiffAt ℝ (k + 1 : ℕ) (fun q : (ℝ × E) × ℝ ↦ Φ q.1 q.2) ((0, p), 0) ∧
      (∀ z, Φ z 0 = z) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ ball (0, p) δ, 0 ≤ z.1 →
          ∀ t ∈ Ico 0 δ, Φ z t ∈ TauCeti.HalfSpaceExtension.upperHalfSpace E ∩ U ∧
            HasDerivAt (Φ z) (v (Φ z t)) t := by
  let a : ℝ × E := (0, p)
  obtain ⟨w, hw, hwv⟩ := TauCeti.HalfSpaceExtension.exists_local_contDiff_extension_halfSpace (k + 1) v hU hv p hp
  have hwa : w a = v a := (hwv.self_of_nhds) le_rfl
  have hw' : ContDiff ℝ ((k : ℕ∞) + 1) w := by exact_mod_cast hw
  obtain ⟨Φ, U', hU', haU', hΦ', hΦ0, -, hΦderiv⟩ :=
    ODE.exists_contDiffOn_localFlow (a := a) (n := k) w hw'.contDiffOn univ_mem
  have hΦ := hΦ'.contDiffAt (hU'.mem_nhds haU')
  have hgood : ∀ᶠ z in 𝓝 a, (0 ≤ z.1 → w z = v z) ∧ z ∈ U ∧ 0 < (w z).1 := by
    have hpos : ∀ᶠ z in 𝓝 a, 0 < (w z).1 := by
      have hcont : ContinuousAt (fun z : ℝ × E ↦ (w z).1) a :=
        continuous_fst.continuousAt.comp hw.continuous.continuousAt
      exact hcont.eventually (lt_mem_nhds (show 0 < (w a).1 by rwa [hwa]))
    filter_upwards [hwv, hU.mem_nhds hp, hpos] with z hz hzU hzPos
    exact ⟨hz, hzU, hzPos⟩
  have hΦcont : Tendsto (fun q : (ℝ × E) × ℝ ↦ Φ q.1 q.2) (𝓝 (a, 0)) (𝓝 a) :=
    by simpa only [ContinuousAt, hΦ0] using hΦ.continuousAt
  have hfull : ∀ᶠ q in 𝓝 (a, 0),
      HasDerivAt (Φ q.1) (w (Φ q.1 q.2)) q.2 ∧
      (0 ≤ (Φ q.1 q.2).1 → w (Φ q.1 q.2) = v (Φ q.1 q.2)) ∧
      Φ q.1 q.2 ∈ U ∧ 0 < (w (Φ q.1 q.2)).1 :=
    hΦderiv.and (hΦcont.eventually hgood)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hfull
  have hrect (z : ℝ × E) (hz : z ∈ ball a δ) (t : ℝ) (ht : t ∈ Ico 0 δ) :=
    hball (show (z, t) ∈ ball (a, (0 : ℝ)) δ by
      simp only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] at hz ⊢
      exact ⟨hz, by simpa [abs_of_nonneg ht.1] using ht.2⟩)
  refine ⟨Φ, ?_, hΦ0, δ, hδ, ?_⟩
  · exact_mod_cast hΦ
  intro z hz hz0 t ht
  have hcurve (s : ℝ) (hs : s ∈ Icc 0 t) :=
    (hrect z hz s ⟨hs.1, hs.2.trans_lt ht.2⟩)
  have hnorm (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u ↦ (Φ z u).1) (w (Φ z s)).1 s :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hcurve s hs).1
  have hmono : MonotoneOn (fun u ↦ (Φ z u).1) (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun s hs ↦ (hnorm s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hnorm s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hnorm s (interior_subset hs)).deriv]
      exact (hcurve s (interior_subset hs)).2.2.2.le
  have hztime : 0 ≤ (Φ z t).1 := by
    calc
      0 ≤ z.1 := hz0
      _ = (Φ z 0).1 := congrArg Prod.fst (hΦ0 z).symm
      _ ≤ (Φ z t).1 := hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
  obtain ⟨hd, heq, hmem, -⟩ := hrect z hz t ht
  exact ⟨⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr hztime, hmem⟩, heq hztime ▸ hd⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpaceInwardLocalFlow_finite
