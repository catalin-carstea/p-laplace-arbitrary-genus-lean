import TauCeti.Geometry.Manifold.Boundary.Charts
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Uniqueness of the current density: the sign lemma

A continuous periodic `D` on the boundary curves whose pairings with all smooth boundary tests
vanish is `≤ 0`: if `D k₀ t₀ > 0`, a smooth bump at `γ k₀ t₀` supported away from the (compact)
image of the curves outside a small window around `t₀ + ℤ` gives a positive pairing.
-/

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

set_option autoImplicit false

namespace PLaplaceGenus.EndpointClauses17

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

set_option maxHeartbeats 4000000 in
theorem nonpos_of_pairing {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold HS ∞ M] {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγc : ∀ k, Continuous (γ k)) (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγboundary : ∀ k t, γ k t ∈ (HS).boundary M)
    (dens : κ → ℝ → ℝ) (hdc : ∀ k, Continuous (dens k)) (hdenspos : ∀ k t, 0 < dens k t)
    (D : κ → ℝ → ℝ) (hD : ∀ k, Continuous (D k)) (hDp : ∀ k t, D k (t + 1) = D k t)
    (h : letI : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
      ∀ φ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯,
        ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * D k t * dens k t = 0) :
    ∀ k t, D k t ≤ 0 := by
  classical
  let _ : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M
  by_contra hcon
  push Not at hcon
  obtain ⟨k₀, t₁, ht₁⟩ := hcon
  -- move the point into `[0, 1)`
  set t₀ := Int.fract t₁ with ht₀def
  have hDper : ∀ k, Function.Periodic (D k) 1 := fun k t => hDp k t
  have hγper : ∀ k, Function.Periodic (γ k) 1 := fun k t => hγperiodic k t
  have hshift : ∀ k (s : ℝ) (n : ℤ), γ k (s + n) = γ k s := fun k s n => by
    have := (hγper k).int_mul n s
    simpa using this
  have hDt₀ : 0 < D k₀ t₀ := by
    have : D k₀ (t₁ - (⌊t₁⌋ : ℤ) * 1) = D k₀ t₁ := (hDper k₀).sub_int_mul_eq _
    rw [mul_one] at this
    rw [ht₀def, Int.fract, this]
    exact ht₁
  have ht₀0 : 0 ≤ t₀ := Int.fract_nonneg t₁
  have ht₀1 : t₀ < 1 := Int.fract_lt_one t₁
  -- a window of positivity
  obtain ⟨ε, hε, hεD⟩ := Metric.eventually_nhds_iff.mp
    ((hD k₀).continuousAt.eventually (lt_mem_nhds hDt₀))
  set δ := min ε (1 / 4) with hδ
  have hδpos : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδq : δ ≤ 1 / 4 := min_le_right _ _
  let γb : κ → ℝ → ↥((HS).boundary M) := fun k t => ⟨γ k t, hγboundary k t⟩
  have hγbc : ∀ k, Continuous (γb k) := fun k => (hγc k).subtype_mk _
  let C : κ → Set ℝ := fun k => if k = k₀ then Icc (t₀ + δ / 2) (t₀ + 1 - δ / 2) else Icc 0 1
  let K : Set ↥((HS).boundary M) := ⋃ k, γb k '' C k
  have hK : IsCompact K := isCompact_iUnion fun k => by
    refine IsCompact.image ?_ (hγbc k)
    simp only [C]
    split_ifs <;> exact isCompact_Icc
  set y₀ := γb k₀ t₀
  have hy₀ : y₀ ∉ K := by
    intro hy
    obtain ⟨k, hk⟩ := mem_iUnion.mp hy
    obtain ⟨t, ht, hteq⟩ := hk
    have hval : γ k t = γ k₀ t₀ := congrArg Subtype.val hteq
    obtain ⟨rfl, n, hn⟩ := hγinj k k₀ t t₀ hval
    simp only [C, eq_self, ↓reduceIte] at ht
    obtain ⟨h1, h2⟩ := ht
    rcases le_or_gt n (-1) with hn1 | hn1
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
      linarith
    · have : (0 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) ≤ n by omega)
      linarith
  have hKn : Kᶜ ∈ 𝓝 y₀ := hK.isClosed.isOpen_compl.mem_nhds hy₀
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IB) y₀).mem_iff.mp hKn
  let φ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ := ⟨f, f.contMDiff⟩
  have hφ0 : ∀ y ∈ K, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hf h hy)
  have hφnn : ∀ y, 0 ≤ φ y := fun y => f.nonneg
  have hφc : Continuous fun t => φ (γb k₀ t) := φ.contMDiff.continuous.comp (hγbc k₀)
  -- the integrand of `k₀`
  let g : ℝ → ℝ := fun t => φ (γb k₀ t) * D k₀ t * dens k₀ t
  have hgc : Continuous g := (hφc.mul (hD k₀)).mul (hdc k₀)
  have hgnn : ∀ t, 0 ≤ g t := by
    intro t
    by_cases h0 : φ (γb k₀ t) = 0
    · simp [g, h0]
    · set n := ⌊t - (t₀ - δ / 2)⌋ with hn
      set s := t - n with hs
      have hs1 : t₀ - δ / 2 ≤ s := by
        have := Int.floor_le (t - (t₀ - δ / 2))
        linarith
      have hs2 : s < t₀ - δ / 2 + 1 := by
        have := Int.lt_floor_add_one (t - (t₀ - δ / 2))
        linarith
      have hγs : γb k₀ s = γb k₀ t := by
        apply Subtype.ext
        change γ k₀ s = γ k₀ t
        have := hshift k₀ s n
        rw [hs, sub_add_cancel] at this
        exact this.symm
      have hs3 : s < t₀ + δ / 2 := by
        by_contra hge
        push Not at hge
        apply h0
        apply hφ0
        rw [← hγs]
        refine mem_iUnion.mpr ⟨k₀, s, ?_, rfl⟩
        simp only [C, eq_self, ↓reduceIte]
        exact ⟨hge, by linarith⟩
      have hDs : 0 < D k₀ s := hεD (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith)
      have hDt : D k₀ t = D k₀ s := by
        have := (hDper k₀).sub_int_mul_eq (x := t) n
        rw [mul_one] at this
        rw [hs, this]
      exact mul_nonneg (mul_nonneg (hφnn _) (by rw [hDt]; exact hDs.le)) (hdenspos k₀ t).le
  have hgt₀ : 0 < g t₀ := by
    have h1 : φ (γb k₀ t₀) = 1 := f.eq_one
    simp only [g, h1, one_mul]
    exact mul_pos hDt₀ (hdenspos k₀ t₀)
  -- positivity of the `k₀` integral
  obtain ⟨η, hη, hηg⟩ := Metric.eventually_nhds_iff.mp
    (hgc.continuousAt.eventually (lt_mem_nhds hgt₀))
  set b := min (t₀ + η) 1 with hb
  have htb : t₀ < b := lt_min (by linarith) ht₀1
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbη : b ≤ t₀ + η := min_le_left _ _
  have hint : ∀ a a', IntervalIntegrable g volume a a' := fun a a' => hgc.intervalIntegrable a a'
  have hpos : 0 < ∫ t in (0 : ℝ)..1, g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t₀) (hint t₀ 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint t₀ b) (hint b 1)]
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..t₀, g t := intervalIntegral.integral_nonneg ht₀0 fun t _ => hgnn t
    have h3 : 0 ≤ ∫ t in b..1, g t := intervalIntegral.integral_nonneg hb1 fun t _ => hgnn t
    have h2 : 0 < ∫ t in t₀..b, g t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint t₀ b) (fun t ht => ?_) htb
      have : 0 < g t := hηg (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2])
      exact this
    linarith
  -- the other curves do not meet the support
  have hzero : ∀ k ≠ k₀, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * D k t * dens k t = 0 := by
    intro k hk
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at ht
    have : φ (γb k t) = 0 :=
      hφ0 _ (mem_iUnion.mpr ⟨k, t, by simp only [C, hk, ↓reduceIte]; exact ht, rfl⟩)
    change φ (γb k t) * D k t * dens k t = 0
    rw [this, zero_mul, zero_mul]
  have hsum := h φ
  rw [Finset.sum_eq_single k₀ (fun k _ hk => hzero k hk) (fun h => absurd (Finset.mem_univ k₀) h)]
    at hsum
  change ∫ t in (0 : ℝ)..1, g t = 0 at hsum
  linarith

end PLaplaceGenus.EndpointClauses17
