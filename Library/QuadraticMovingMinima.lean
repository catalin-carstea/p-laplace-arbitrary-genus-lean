module

public import QuadraticCosetProjection
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith

open Filter Set
open scoped InnerProductSpace Topology

namespace PLaplaceGenus

/-- Affine support estimates with coefficients converging in the Hilbert norm
give the lower bound for moving competitors of bounded weighted norm.
The test directions need only approximate the minimizing covector. -/
public theorem eventually_lt_of_quadratic_affine_support
    {I H : Type*} {l : Filter I} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : I → ℝ} {y : I → H} {v : H} {D : Set H} (hv : v ∈ closure D)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᶠ t in l, ‖y t‖ ≤ B)
    (hpair : ∀ᶠ t in l, ⟪v, y t⟫_ℝ = ‖v‖ ^ 2)
    (hdual : ∀ c ∈ D, ∃ (A : I → H) (b : I → ℝ),
      Tendsto A l (𝓝 c) ∧ Tendsto b l (𝓝 (‖c‖ ^ 2)) ∧
      ∀ᶠ t in l, 2 * ⟪A t, y t⟫_ℝ - b t ≤ q t) :
    ∀ d < ‖v‖ ^ 2, ∀ᶠ t in l, d < q t := by
  intro d hd
  let e := (‖v‖ ^ 2 - d) / 4
  have he : 0 < e := by dsimp [e]; linarith
  have hnear : ∃ c ∈ D, ‖c - v‖ < e / (B + 1) ∧ ‖c‖ ^ 2 < ‖v‖ ^ 2 + e := by
    have h₁ : {c : H | ‖c - v‖ < e / (B + 1)} ∈ 𝓝 v :=
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (by
        dsimp
        rw [sub_self, norm_zero]
        exact div_pos he (by linarith))
    have h₂ : {c : H | ‖c‖ ^ 2 < ‖v‖ ^ 2 + e} ∈ 𝓝 v :=
      (isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds (by
        dsimp
        linarith)
    obtain ⟨c, ⟨h₁', h₂'⟩, hc⟩ := mem_closure_iff_nhds.mp hv _ (inter_mem h₁ h₂)
    exact ⟨c, hc, h₁', h₂'⟩
  obtain ⟨c, hc, hcv, hcq⟩ := hnear
  obtain ⟨A, b, hAc, hbc, hlow⟩ := hdual c hc
  have hA : ∀ᶠ t in l, ‖A t - v‖ < e / (B + 1) :=
    ((hAc.sub tendsto_const_nhds).norm).eventually (Iio_mem_nhds hcv)
  have hb : ∀ᶠ t in l, b t < ‖v‖ ^ 2 + e :=
    hbc.eventually (Iio_mem_nhds hcq)
  filter_upwards [hbound, hpair, hlow, hA, hb] with t htbound htinner htlow htA htb
  have hmul : ‖A t - v‖ * ‖y t‖ ≤ e := by
    calc
      _ ≤ ‖A t - v‖ * (B + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [htbound]) (norm_nonneg _)
      _ ≤ e := (lt_of_lt_of_eq
        (mul_lt_mul_of_pos_right htA (by linarith only [hB]))
        (div_mul_cancel₀ _ (by linarith only [hB]))).le
  have habs : |⟪A t, y t⟫_ℝ - ‖v‖ ^ 2| ≤ e := by
    rw [← htinner, ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans hmul
  have hge := (abs_le.mp habs).1
  dsimp [e] at hge htb
  linarith only [hge, htb, htlow, hd]

/-- Fixed competitors give an upper bound when their limiting energy has the
desired infimum. The affine support estimate supplies the matching lower bound. -/
public theorem tendsto_quadratic_of_moving_minima
    {I W H : Type*} {l : Filter I} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {q : I → ℝ} {y : I → H} {v : H} {D : Set H} (hv : v ∈ closure D)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ᶠ t in l, ‖y t‖ ≤ B)
    (hpair : ∀ᶠ t in l, ⟪v, y t⟫_ℝ = ‖v‖ ^ 2)
    (hdual : ∀ c ∈ D, ∃ (A : I → H) (b : I → ℝ),
      Tendsto A l (𝓝 c) ∧ Tendsto b l (𝓝 (‖c‖ ^ 2)) ∧
      ∀ᶠ t in l, 2 * ⟪A t, y t⟫_ℝ - b t ≤ q t)
    {E : I → W → ℝ} {F : W → H} {U : Set W}
    (hfixed : ∀ w ∈ U, Tendsto (fun t => E t w) l (𝓝 (‖F w‖ ^ 2)))
    (hmin : ∀ w ∈ U, ∀ᶠ t in l, q t ≤ E t w)
    (hrelax : ‖v‖ ^ 2 ∈ closure ((fun w => ‖F w‖ ^ 2) '' U)) :
    Tendsto q l (𝓝 (‖v‖ ^ 2)) := by
  refine tendsto_order.mpr ⟨eventually_lt_of_quadratic_affine_support hv hB hbound hpair hdual, ?_⟩
  intro d hd
  obtain ⟨_, hwd, ⟨w, hw, rfl⟩⟩ :=
    mem_closure_iff_nhds.mp hrelax (Iio d) (Iio_mem_nhds hd)
  filter_upwards [hmin w hw, (hfixed w hw).eventually (Iio_mem_nhds hwd)] with t ht hlt
  exact ht.trans_lt hlt

end PLaplaceGenus

#print axioms PLaplaceGenus.eventually_lt_of_quadratic_affine_support
#print axioms PLaplaceGenus.tendsto_quadratic_of_moving_minima
