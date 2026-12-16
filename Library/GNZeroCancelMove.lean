import GNZeroCancelPoint
import GNZeroCancelDipole

/-!
# Gunning–Narasimhan E3, input T: moving the zero of a divisor function

`HasSimpleZeroDivisor Jf b`: a smooth function with a simple zero at `b` (in some
Cauchy–Riemann coordinate), zero-free elsewhere and holomorphic outside a compact set;
`PointDivisorPremise Jf` is `∀ z, HasSimpleZeroDivisor Jf z`.

* `HasSimpleZeroDivisor.exists_local`: the local form holds in every Cauchy–Riemann
  coordinate at `b`;
* `hasSimpleZeroDivisor_of_link` (**moving the zero**): if `a, b` lie in one coordinate `e`
  with `‖e b - e a‖ < R/2` and `B(e a, R) ⊆ e.target`, then a divisor function for `b` times
  the planar dipole `Φ ∘ e` (`(e - e a)/(e - e b)` near the segment, `1` far away) is one
  for `a`;
* `pointDivisorPremise_of_exists`: on a connected surface with Cauchy–Riemann coordinates,
  one divisor function (for one point) gives divisor functions for all points;
* `zeroCancellationPremise_of_exists_simpleZeroDivisor`: hence **T** from a single one-point
  divisor function.
-/

noncomputable section
open Set Function Filter Topology TauCeti Metric
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNZeroCancel

open GNNonvanishing

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
variable {Jf : X → EM →L[ℝ] EM}

variable (Jf) in
/-- A smooth function with a simple zero at `b`, zero-free elsewhere and holomorphic outside a
compact set. -/
def HasSimpleZeroDivisor (b : X) : Prop :=
  ∃ G : X → ℂ, ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ G ∧ (∀ q, q ≠ b → G q ≠ 0) ∧
    (∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, ∀ v,
      cDeriv (I := I₂) G q (Jf q v) = Complex.I * cDeriv (I := I₂) G q v) ∧
    ∃ e : OpenPartialHomeomorph X ℂ, IsCRCoord Jf e ∧ b ∈ e.source ∧
      ∃ u : X → ℂ, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ u b ∧ u b ≠ 0 ∧
        ∀ᶠ y in 𝓝 b, G y = (e y - e b) * u y

theorem pointDivisorPremise_iff : PointDivisorPremise Jf ↔ ∀ z, HasSimpleZeroDivisor Jf z :=
  Iff.rfl

/-- The simple zero, read in an arbitrary Cauchy–Riemann coordinate. -/
theorem exists_local_of_coord {G : X → ℂ} {b : X} {e₀ : OpenPartialHomeomorph X ℂ}
    (he₀ : IsCRCoord Jf e₀) (hb₀ : b ∈ e₀.source) {u : X → ℂ}
    (hu : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ u b) (hu0 : u b ≠ 0)
    (hGu : ∀ᶠ y in 𝓝 b, G y = (e₀ y - e₀ b) * u y)
    {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) (hb : b ∈ e.source) :
    ∃ u' : X → ℂ, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ u' b ∧ u' b ≠ 0 ∧
      ∀ᶠ y in 𝓝 b, G y = (e y - e b) * u' y := by
  obtain ⟨r, hr, hr0, hrr⟩ := exists_coord_ratio he he₀ hb hb₀
  refine ⟨r * u, contMDiffAt_mul' hr hu, mul_ne_zero hr0 hu0, ?_⟩
  filter_upwards [hGu, hrr] with y h1 h2
  rw [h1, h2, Pi.mul_apply]
  ring

variable [IsManifold I₂ ∞ X] [T2Space X]

omit [IsManifold I₂ ∞ X] in
/-- **Moving the zero inside one coordinate disk.** -/
theorem hasSimpleZeroDivisor_of_link {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e)
    {a b : X} (ha : a ∈ e.source) (hb : b ∈ e.source) {R : ℝ}
    (hball : ball (e a) R ⊆ e.target) (hab : ‖e b - e a‖ < R / 2)
    (hM : HasSimpleZeroDivisor Jf b) : HasSimpleZeroDivisor Jf a := by
  classical
  by_cases hab' : a = b
  · exact hab' ▸ hM
  obtain ⟨G, hG, hGne, ⟨K, hK, hKG⟩, e₀, he₀, hb₀, u₀, hu₀, hu₀0, hGu₀⟩ := hM
  obtain ⟨u, hu, hu0, hGu⟩ := exists_local_of_coord he₀ hb₀ hu₀ hu₀0 hGu₀ he hb
  have hR : 0 < R := by linarith [norm_nonneg (e b - e a)]
  have heab : e a ≠ e b := fun h => hab' (e.injOn ha hb h)
  obtain ⟨Φ, hΦs, hΦr, hΦ1, hΦ0⟩ :=
    exists_planar_dipole (e a) (e b) (r₁ := R / 2) (r₂ := 3 * R / 4) hab (by linarith)
  have hcb : closedBall (e a) (3 * R / 4) ⊆ e.target :=
    (closedBall_subset_ball (by linarith)).trans hball
  set C : Set X := e.symm '' closedBall (e a) (3 * R / 4)
  have hCc : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hcb)
  have hCs : C ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hcb hw)
  have hCo : IsOpen Cᶜ := hCc.isClosed.isOpen_compl
  set F : X → ℂ := fun y => if y ∈ e.source then Φ (e y) else 1
  have hF1 : ∀ y ∉ C, F y = 1 := by
    intro y hy
    by_cases hys : y ∈ e.source
    · simp only [F, hys, ↓reduceIte]
      apply hΦ1
      by_contra hlt
      push Not at hlt
      exact hy ⟨e y, by rw [mem_closedBall, dist_eq_norm]; exact hlt.le, e.left_inv hys⟩
    · simp only [F, hys, ↓reduceIte]
  have hFs : ∀ y, y ≠ b → ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ F y := by
    intro y hyb
    by_cases hys : y ∈ e.source
    · have hey : e y ≠ e b := fun h => hyb (e.injOn hys hb h)
      have h1 : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (Φ ∘ e) y :=
        (hΦs (e y) hey).comp_contMDiffAt (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hys))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hys] with y' hy'
      simp only [F, hy', ↓reduceIte, comp_apply]
    · have hyC : y ∉ C := fun h => hys (hCs h)
      refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hCo.mem_nhds hyC] with y' hy'
      exact hF1 y' hy'
  have hFne : ∀ y, y ≠ a → y ≠ b → F y ≠ 0 := by
    intro y hya hyb
    by_cases hys : y ∈ e.source
    · simp only [F, hys, ↓reduceIte]
      exact hΦ0 _ (fun h => hya (e.injOn hys ha h)) (fun h => hyb (e.injOn hys hb h))
    · simp only [F, hys, ↓reduceIte]; exact one_ne_zero
  set Ga : X → ℂ := fun y => if y = b then (e b - e a) * u b else F y * G y
  have hbo : IsOpen ({b}ᶜ : Set X) := isOpen_compl_singleton
  have hGaF : ∀ y, y ≠ b → Ga =ᶠ[𝓝 y] fun y => F y * G y := by
    intro y hyb
    filter_upwards [hbo.mem_nhds hyb] with y' hy'
    simp only [Ga, show y' ≠ b from hy', ↓reduceIte]
  -- the neighborhood of the segment where `F = (e - e a)/(e - e b)`
  have hU : ∀ c ∈ e.source, e c ∈ ball (e a) (R / 2) →
      ∀ᶠ y in 𝓝 c, y ∈ e.source ∧ F y = (e y - e a) / (e y - e b) := by
    intro c hc hcb'
    filter_upwards [e.open_source.mem_nhds hc,
      (e.continuousAt hc).preimage_mem_nhds (isOpen_ball.mem_nhds hcb')] with y hy hy'
    exact ⟨hy, by simp only [F, hy, ↓reduceIte]; exact hΦr _ hy'⟩
  have hbB : e b ∈ ball (e a) (R / 2) := by rw [mem_ball, dist_eq_norm]; exact hab
  have haB : e a ∈ ball (e a) (R / 2) := mem_ball_self (by linarith)
  refine ⟨Ga, fun y => ?_, fun q hq => ?_, ⟨K ∪ C ∪ {b}, (hK.union hCc).union isCompact_singleton,
    fun q hq v => ?_⟩, e, he, ha, fun y => G y * (e y - e b)⁻¹, ?_, ?_, ?_⟩
  · -- smoothness
    by_cases hyb : y = b
    · subst hyb
      have hlin : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y' => e y' - e a) y :=
        (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hb)).sub contMDiffAt_const
      refine (contMDiffAt_mul' hlin hu).congr_of_eventuallyEq ?_
      filter_upwards [hU y hb hbB, hGu] with y' ⟨hy's, hy'F⟩ hy'G
      by_cases hy'b : y' = y
      · subst hy'b; simp only [Ga, ↓reduceIte, Pi.mul_apply]
      · simp only [Ga, hy'b, ↓reduceIte, Pi.mul_apply]
        have hne : e y' - e y ≠ 0 := sub_ne_zero.mpr fun h => hy'b (e.injOn hy's hb h)
        rw [hy'F, hy'G]
        field_simp
    · exact (contMDiffAt_mul' (hFs y hyb) (hG y)).congr_of_eventuallyEq (hGaF y hyb)
  · -- zero-free off `a`
    by_cases hqb : q = b
    · subst hqb
      simp only [Ga, ↓reduceIte]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm heab)) hu0
    · simp only [Ga, hqb, ↓reduceIte]
      exact mul_ne_zero (hFne q hq hqb) (hGne q hqb)
  · -- holomorphic outside a compact set
    have hqK : q ∉ K := fun h => hq (Or.inl (Or.inl h))
    have hqC : q ∉ C := fun h => hq (Or.inl (Or.inr h))
    have hqb : q ≠ b := fun h => hq (Or.inr h)
    have heq : Ga =ᶠ[𝓝 q] G := by
      filter_upwards [hGaF q hqb, hCo.mem_nhds hqC] with y h1 h2
      rw [h1, hF1 y h2, one_mul]
    have hD : cDeriv (I := I₂) Ga q = cDeriv (I := I₂) G q := heq.mfderiv_eq
    rw [hD]
    exact hKG q hqK v
  · -- the unit at `a`
    have hea : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => e y - e b) a :=
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds ha)).sub contMDiffAt_const
    have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (e a - e b) :=
      contDiffAt_inv ℝ (sub_ne_zero.mpr heab)
    have hinv : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ ((fun z : ℂ => z⁻¹) ∘ fun y => e y - e b) a :=
      ContDiffAt.comp_contMDiffAt (f := fun y => e y - e b) hi hea
    exact contMDiffAt_mul' (hG a) hinv
  · exact mul_ne_zero (hGne a hab') (inv_ne_zero (sub_ne_zero.mpr heab))
  · filter_upwards [hU a ha haB, hGaF a hab'] with y ⟨hys, hyF⟩ hyG
    rw [hyG, hyF, div_eq_mul_inv]
    ring

omit [IsManifold I₂ ∞ X] in
/-- **All points from one.** On a connected surface with Cauchy–Riemann coordinates, a single
one-point divisor function gives one for every point. -/
theorem pointDivisorPremise_of_exists [ConnectedSpace X] (hC : HasCRCoords Jf)
    (h0 : ∃ p, HasSimpleZeroDivisor Jf p) : PointDivisorPremise Jf := by
  -- a neighborhood of each point any two of whose points are linked
  have hV : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ a ∈ V, ∀ b ∈ V, HasSimpleZeroDivisor Jf b → HasSimpleZeroDivisor Jf a := by
    intro x
    obtain ⟨e, hx, he⟩ := hC x
    obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    refine ⟨e.source ∩ e ⁻¹' ball (e x) (R / 8), e.isOpen_inter_preimage isOpen_ball,
      ⟨hx, by simp only [mem_preimage]; exact mem_ball_self (by linarith)⟩, fun a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ hM => ?_⟩
    rw [mem_preimage, mem_ball, dist_eq_norm] at ha' hb'
    refine hasSimpleZeroDivisor_of_link he ha hb (R := R / 2) ?_ ?_ hM
    · intro w hw
      apply hRt
      rw [mem_ball, dist_eq_norm] at hw ⊢
      calc ‖w - e x‖ = ‖(w - e a) + (e a - e x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖w - e a‖ + ‖e a - e x‖ := norm_add_le _ _
        _ < R := by linarith
    · calc ‖e b - e a‖ = ‖(e b - e x) - (e a - e x)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖e b - e x‖ + ‖e a - e x‖ := norm_sub_le _ _
        _ < R / 2 / 2 := by linarith
  choose V hVo hxV hVl using hV
  set S : Set X := {a | HasSimpleZeroDivisor Jf a}
  have hSo : IsOpen S := isOpen_iff_mem_nhds.mpr fun a ha =>
    Filter.mem_of_superset ((hVo a).mem_nhds (hxV a)) fun y hy => hVl a y hy a (hxV a) ha
  have hSc : IsClosed S := by
    refine isClosed_iff_clusterPt.mpr fun x hx => ?_
    obtain ⟨b, hbS, hbV⟩ :=
      ((clusterPt_principal_iff_frequently.mp hx).and_eventually
        ((hVo x).mem_nhds (hxV x))).exists
    exact hVl x x (hxV x) b hbV hbS
  obtain ⟨p, hp⟩ := h0
  rcases isClopen_iff.mp ⟨hSc, hSo⟩ with h | h
  · exact absurd (show p ∈ S from hp) (h ▸ notMem_empty p)
  · intro z
    exact (show z ∈ S from h ▸ mem_univ z)

/-- **T from a single one-point divisor function.** -/
theorem zeroCancellationPremise_of_exists_simpleZeroDivisor [ConnectedSpace X]
    (hC : HasCRCoords Jf) (h0 : ∃ p, HasSimpleZeroDivisor Jf p) :
    ZeroCancellationPremise Jf :=
  zeroCancellationPremise_of_pointDivisor hC (pointDivisorPremise_of_exists hC h0)

end PLaplaceGenus.GNIntegrate.GNZeroCancel

#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.exists_local_of_coord
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.hasSimpleZeroDivisor_of_link
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.pointDivisorPremise_of_exists
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.zeroCancellationPremise_of_exists_simpleZeroDivisor
