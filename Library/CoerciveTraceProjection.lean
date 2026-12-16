import QuadraticTraceProjection
import WeightedGradientGraph
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set
open scoped InnerProductSpace NNReal

noncomputable section

namespace PLaplaceGenus

/-- Coercivity on zero-trace variations upgrades the quadratic trace projection
to a unique minimizing lift in the domain, continuously linear in the trace. -/
theorem exists_coercive_quadraticTraceProjection
    {V X H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : V →L[ℝ] X) (R : X →L[ℝ] V) (hR : ∀ k, T (R k) = k) (G : V →L[ℝ] H)
    (C : ℝ≥0) (hC : ∀ v, T v = 0 → ‖v‖ ≤ (C : ℝ) * ‖G v‖) :
    ∃ (q : QuadraticForm ℝ X) (M : X →L[ℝ] V),
      (∀ k, T (M k) = k ∧ q k = ‖G (M k)‖ ^ 2) ∧
      (∀ w, q (T w) ≤ ‖G w‖ ^ 2) ∧
      (∀ w, ⟪G (M (T w)), G w⟫_ℝ = q (T w)) ∧
      (∀ w, ‖G w‖ ^ 2 = q (T w) ↔ w = M (T w)) := by
  obtain ⟨q, P, hq, hP, hglb, hinner⟩ := exists_quadraticTraceProjection T R hR G
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  let J : T.ker →L[ℝ] H := G.comp T.ker.subtypeL
  let N := J.toLinearMap.range
  have hJ (v : T.ker) : ‖v‖ ≤ (C : ℝ) * ‖J v‖ := hC v v.property
  have hanti := J.antilipschitz_of_bound hJ
  have hN : IsClosed (N : Set H) := hanti.isClosed_range J.uniformContinuous
  let : CompleteSpace N := hN.completeSpace_coe
  have hinj : Function.Injective J.rangeRestrict := fun a b h =>
    hanti.injective (congrArg (fun x : N => (x : H)) h)
  have hsurj : Function.Surjective J.rangeRestrict := by
    intro v
    obtain ⟨u, hu⟩ := v.property
    exact ⟨u, Subtype.ext hu⟩
  let e : T.ker ≃L[ℝ] N := ContinuousLinearEquiv.ofBijective J.rangeRestrict
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  let L := G.comp R
  have hk (k : X) : G '' {w | T w = k} = (Homeomorph.addRight (L k)) '' (N : Set H) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw₀ : w - R k ∈ T.ker := by
        change T (w - R k) = 0
        rw [map_sub, show T w = k from hw, hR, sub_self]
      refine ⟨G (w - R k), ⟨⟨w - R k, hw₀⟩, rfl⟩, ?_⟩
      change G (w - R k) + G (R k) = G w
      rw [map_sub, sub_add_cancel]
    · rintro ⟨y, ⟨w, rfl⟩, rfl⟩
      refine ⟨(w : V) + R k, ?_, ?_⟩
      · change T ((w : V) + R k) = k
        rw [map_add, show T w = 0 from w.property, hR, zero_add]
      · change G ((w : V) + R k) = G w + G (R k)
        rw [map_add]
  have hPN (k : X) : P k - L k ∈ N := by
    have hkClosed : IsClosed (G '' {w | T w = k}) := by
      rw [hk]
      exact (Homeomorph.isClosed_image _).mpr hN
    have hp' := hP k
    rw [hkClosed.closure_eq, hk] at hp'
    obtain ⟨y, hy, heq⟩ := hp'
    change y + L k = P k at heq
    rw [← heq, add_sub_cancel_right]
    exact hy
  let Z : X →L[ℝ] N := (P - L).codRestrict N hPN
  let W : X →L[ℝ] T.ker := e.symm.toContinuousLinearMap.comp Z
  let M : X →L[ℝ] V := T.ker.subtypeL.comp W + R
  have hTM (k : X) : T (M k) = k := by
    change T ((W k : V) + R k) = k
    rw [map_add, show T (W k) = 0 from (W k).property, hR, zero_add]
  have hGM (k : X) : G (M k) = P k := by
    have hc' : e (W k) = Z k := e.apply_symm_apply (Z k)
    have hc : J.rangeRestrict (W k) = Z k := by
      simpa only [e, ContinuousLinearEquiv.coeFn_ofBijective] using hc'
    have hW : G (W k) = P k - L k := congrArg (fun x : N => (x : H)) hc
    change G ((W k : V) + R k) = P k
    rw [map_add, hW, show G (R k) = L k from rfl, sub_add_cancel]
  refine ⟨q, M, fun k => ⟨hTM k, (hq k).trans (congrArg (fun x : H => ‖x‖ ^ 2) (hGM k)).symm⟩,
    ?_, ?_, ?_⟩
  · intro w
    exact (hglb (T w)).1 ⟨w, rfl, rfl⟩
  · intro w
    rw [hGM]
    exact hinner w
  · intro w
    constructor
    · intro hw
      let k := T w
      have hh : ‖G w - P k‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_comm (P k) (G w), hinner w, hw, ← hq k]
        ring
      have h₁ : G w = P k := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
      have hsub : T (w - M k) = 0 := by rw [map_sub, hTM, sub_self]
      have hGsub : G (w - M k) = 0 := by rw [map_sub, hGM, h₁, sub_self]
      have hn := hC (w - M k) hsub
      rw [hGsub, norm_zero, mul_zero] at hn
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
    · intro hw
      exact (congrArg (fun z : V => ‖G z‖ ^ 2) hw).trans
        ((congrArg (fun z : H => ‖z‖ ^ 2) (hGM (T w))).trans (hq (T w)).symm)

/-- The graph-norm form of coercive trace minimization. Surjectivity suffices
for the trace lift when the trace space is finite dimensional. -/
theorem exists_closedGraph_quadraticTraceProjection
    {V X H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Γ : Submodule ℝ (V × H)) (hΓ : IsClosed (Γ : Set (V × H)))
    (T : V →L[ℝ] X) (hT : Function.Surjective (fun z : Γ => T z.val.1))
    (C : ℝ≥0) (hC : ∀ z : Γ, T z.val.1 = 0 → ‖z.val.1‖ ≤ (C : ℝ) * ‖z.val.2‖) :
    ∃ (q : QuadraticForm ℝ X) (M : X →L[ℝ] Γ),
      (∀ k, T (M k).val.1 = k ∧ q k = ‖(M k).val.2‖ ^ 2) ∧
      (∀ z : Γ, q (T z.val.1) ≤ ‖z.val.2‖ ^ 2) ∧
      (∀ z : Γ, ⟪(M (T z.val.1)).val.2, z.val.2⟫_ℝ = q (T z.val.1)) ∧
      (∀ z : Γ, ‖z.val.2‖ ^ 2 = q (T z.val.1) ↔ z = M (T z.val.1)) := by
  let : CompleteSpace Γ := hΓ.completeSpace_coe
  let TΓ := T.comp ((ContinuousLinearMap.fst ℝ V H).comp Γ.subtypeL)
  let G := (ContinuousLinearMap.snd ℝ V H).comp Γ.subtypeL
  obtain ⟨L, hL⟩ := TΓ.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hT)
  let R : X →L[ℝ] Γ := ⟨L, L.continuous_of_finiteDimensional⟩
  have hR (k : X) : TΓ (R k) = k := LinearMap.congr_fun hL k
  have hcoercive (z : Γ) (hz : TΓ z = 0) :
      ‖z‖ ≤ (max C 1 : ℝ≥0) * ‖G z‖ := by
    change ‖z.val‖ ≤ (max C 1 : ℝ≥0) * ‖z.val.2‖
    rw [Prod.norm_def]
    apply max_le
    · exact (hC z hz).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_left C 1) (norm_nonneg _))
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ (max C 1 : ℝ≥0) by exact_mod_cast le_max_right C 1) (norm_nonneg z.val.2)
  exact exists_coercive_quadraticTraceProjection TΓ R hR G (max C 1) hcoercive

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_coercive_quadraticTraceProjection
#print axioms PLaplaceGenus.exists_closedGraph_quadraticTraceProjection
