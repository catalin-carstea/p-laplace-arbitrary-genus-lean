import ReconstructionBootstrapClassical

/-!
# Reconstruction, G1: reduction to zero Dirichlet data

`ReconstructionFlatDivergenceSchauderPremise` (G1) asks for the interior and flat-boundary
`C^{1,β}` estimate of a weak solution `w` of `∂ᵢ(aⁱʲ ∂ⱼ w + fⁱ) = 0` with `w = φ` on the face.
This module records the hypotheses with zero face data as a structure `RSZeroData`, states the
zero-data form `ReconstructionFlatDivergenceSchauderZeroPremise`, and proves G1 from it
(`reconstructionFlatDivergenceSchauderPremise_of_zero`): subtract the datum,
`w' = w - φ`, `g' = g - φg`, `f' = f + a φg`. Then `a g' + f' = a g + f` pointwise, so the weak
equation is unchanged, and all bounds hold with `M' = (2 + 2 Λ⁺) M`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- The hypotheses of G1 with zero face data, on the patch of radius `r` at `q₀`. -/
structure RSZeroData (β : ℝ≥0) (lam Lam r : ℝ) (q₀ : ChartPlane)
    (a : ChartPlane → Covector →L[ℝ] Covector) (f g : ChartPlane → Covector)
    (w : ChartPlane → ℝ) (M Kg : ℝ≥0) : Prop where
  ell : ∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ a q η ⬝ᵥ η
  abd : ∀ q ∈ rrClosedPatch q₀ r, ‖a q‖ ≤ Lam
  ahol : HolderOnWith Lam.toNNReal β a (rrClosedPatch q₀ r)
  fbd : ∀ q ∈ rrClosedPatch q₀ r, ‖f q‖ ≤ M
  fhol : HolderOnWith M β f (rrClosedPatch q₀ r)
  wcont : ContinuousOn w (rrClosedPatch q₀ r)
  wbd : ∀ q ∈ rrClosedPatch q₀ r, |w q| ≤ M
  wdiff : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q
  ghol : HolderOnWith Kg β g (rrClosedPatch q₀ r)
  face : ∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → w q = 0
  weak : ∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ rrPatch q₀ r →
    (∫ q in rrPatch q₀ r, fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q))) = 0

/-- The conclusion of G1 on the half-size patch. -/
def RSConclusion (β : ℝ≥0) (C : ℝ) (q₀ : ChartPlane) (r : ℝ) (g : ChartPlane → Covector)
    (M : ℝ≥0) : Prop :=
  (∀ q ∈ rrClosedPatch q₀ (r / 2), ‖g q‖ ≤ C * M) ∧
    HolderOnWith (C * M).toNNReal β g (rrClosedPatch q₀ (r / 2))

/-- **G1 with zero face data** (same statement as `ReconstructionFlatDivergenceSchauderPremise`
with `φ = 0`). -/
def ReconstructionFlatDivergenceSchauderZeroPremise : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (lam Lam r : ℝ), 0 < lam → 0 < r → ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
    0 ≤ q₀ 0 → RSZeroData β lam Lam r q₀ a f g w M Kg → RSConclusion β C q₀ r g M

/-- Weakening the constants of a conclusion. -/
theorem RSConclusion.mono {β : ℝ≥0} {C C' : ℝ} {q₀ : ChartPlane} {r : ℝ}
    {g : ChartPlane → Covector} {M : ℝ≥0} (h : RSConclusion β C q₀ r g M) (hC : C ≤ C') :
    RSConclusion β C' q₀ r g M := by
  refine ⟨fun q hq => (h.1 q hq).trans
    (mul_le_mul_of_nonneg_right hC M.coe_nonneg), h.2.mono_const ?_⟩
  exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hC M.coe_nonneg)

private theorem rs_holder_add {β K L : ℝ≥0} {s : Set ChartPlane} {u v : ChartPlane → Covector}
    (hu : HolderOnWith K β u s) (hv : HolderOnWith L β v s) :
    HolderOnWith (K + L) β (fun q => u q + v q) s :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    calc dist (u x + v x) (u y + v y) ≤ dist (u x) (u y) + dist (v x) (v y) :=
          dist_add_add_le _ _ _ _
      _ ≤ K * dist x y ^ (β : ℝ) + L * dist x y ^ (β : ℝ) :=
          add_le_add (hu.dist_le hx hy) (hv.dist_le hx hy)
      _ = _ := by push_cast; ring

private theorem rs_holder_sub {β K L : ℝ≥0} {s : Set ChartPlane} {u v : ChartPlane → Covector}
    (hu : HolderOnWith K β u s) (hv : HolderOnWith L β v s) :
    HolderOnWith (K + L) β (fun q => u q - v q) s :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    calc dist (u x - v x) (u y - v y) ≤ dist (u x) (u y) + dist (v x) (v y) :=
          dist_sub_sub_le _ _ _ _
      _ ≤ K * dist x y ^ (β : ℝ) + L * dist x y ^ (β : ℝ) :=
          add_le_add (hu.dist_le hx hy) (hv.dist_le hx hy)
      _ = _ := by push_cast; ring

/-- The product `a φg` of a bounded Hölder operator field and a bounded Hölder covector field. -/
private theorem rs_holder_apply {β A B MA MB : ℝ≥0} {s : Set ChartPlane}
    {a : ChartPlane → Covector →L[ℝ] Covector} {v : ChartPlane → Covector}
    (ha : HolderOnWith A β a s) (hv : HolderOnWith B β v s)
    (hab : ∀ q ∈ s, ‖a q‖ ≤ MA) (hvb : ∀ q ∈ s, ‖v q‖ ≤ MB) :
    HolderOnWith (A * MB + MA * B) β (fun q => a q (v q)) s :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    have hd : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
    rw [dist_eq_norm]
    have hsplit : a x (v x) - a y (v y) = (a x - a y) (v x) + a y (v x - v y) := by
      simp [map_sub]
    rw [hsplit]
    calc ‖(a x - a y) (v x) + a y (v x - v y)‖
        ≤ ‖a x - a y‖ * ‖v x‖ + ‖a y‖ * ‖v x - v y‖ :=
          (norm_add_le _ _).trans (add_le_add ((a x - a y).le_opNorm _) ((a y).le_opNorm _))
      _ ≤ (A * dist x y ^ (β : ℝ)) * MB + MA * (B * dist x y ^ (β : ℝ)) := by
          have h1 : ‖a x - a y‖ ≤ A * dist x y ^ (β : ℝ) := by
            rw [← dist_eq_norm]; exact ha.dist_le hx hy
          have h2 : ‖v x - v y‖ ≤ B * dist x y ^ (β : ℝ) := by
            rw [← dist_eq_norm]; exact hv.dist_le hx hy
          have h3 := hvb x hx
          have h4 := hab y hy
          exact add_le_add (mul_le_mul h1 h3 (norm_nonneg _) (by positivity))
            (mul_le_mul h4 h2 (norm_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

/-- **Reduction to zero face data.** -/
theorem reconstructionFlatDivergenceSchauderPremise_of_zero
    (h : ReconstructionFlatDivergenceSchauderZeroPremise) :
    ReconstructionFlatDivergenceSchauderPremise := by
  intro β hβ hβ1 lam Lam r hlam hr
  obtain ⟨C₀, hC₀⟩ := h β hβ hβ1 lam Lam r hlam hr
  set L : ℝ≥0 := Lam.toNNReal
  set C₁ : ℝ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  refine ⟨C₁ * (2 + 2 * L) + 1, ?_⟩
  intro q₀ a f g φg w φ M Kg hq₀ hell habd hahol hfbd hfhol hφc hφd hφbd hφghol hwc hwbd hwd
    hghol hface hweak
  set K := rrClosedPatch q₀ r
  have hLam : Lam ≤ (L : ℝ) := Real.le_coe_toNNReal Lam
  have hab : ∀ q ∈ K, ‖a q‖ ≤ (L : ℝ) := fun q hq => (habd q hq).trans hLam
  set M' : ℝ≥0 := (2 + 2 * L) * M
  have hM' : (M' : ℝ) = (2 + 2 * (L : ℝ)) * M := by simp [M']
  have hMM' : (M : ℝ) ≤ M' := by rw [hM']; nlinarith [L.coe_nonneg, M.coe_nonneg]
  have hφgbd : ∀ q ∈ K, ‖φg q‖ ≤ (M : ℝ) := fun q hq => (hφbd q hq).2
  have hD : RSZeroData β lam Lam r q₀ a (fun q => f q + a q (φg q)) (fun q => g q - φg q)
      (fun q => w q - φ q) M' (Kg + M) := by
    refine ⟨hell, habd, hahol, fun q hq => ?_, ?_, hwc.sub hφc, fun q hq => ?_,
      fun q hq => ?_, rs_holder_sub hghol hφghol, fun q hq h0 => ?_, fun χ hχ hχs => ?_⟩
    · calc ‖f q + a q (φg q)‖ ≤ ‖f q‖ + ‖a q‖ * ‖φg q‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl ((a q).le_opNorm _))
        _ ≤ M + L * M := add_le_add (hfbd q hq)
            (mul_le_mul (hab q hq) (hφgbd q hq) (norm_nonneg _) L.coe_nonneg)
        _ ≤ M' := by rw [hM']; nlinarith [L.coe_nonneg, M.coe_nonneg]
    · refine (rs_holder_add hfhol (rs_holder_apply hahol hφghol hab hφgbd)).mono_const ?_
      rw [← NNReal.coe_le_coe]; push_cast; rw [hM']
      nlinarith [L.coe_nonneg, M.coe_nonneg]
    · calc |w q - φ q| ≤ |w q| + |φ q| := abs_sub _ _
        _ ≤ M + M := add_le_add (hwbd q hq) (hφbd q hq).1
        _ ≤ M' := by rw [hM']; nlinarith [L.coe_nonneg, M.coe_nonneg]
    · have hq' := rrPatch_subset_rrClosedPatch q₀ r hq
      obtain ⟨hw1, hw2⟩ := hwd q hq
      obtain ⟨hp1, hp2⟩ := hφd q hq
      refine ⟨hw1.sub hp1, ?_⟩
      rw [← hw2, ← hp2]
      funext i
      have hfd : fderiv ℝ (fun q => w q - φ q) q = fderiv ℝ w q - fderiv ℝ φ q :=
        fderiv_sub hw1 hp1
      simp only [chartDifferential, hfd, sub_apply, Pi.sub_apply]
    · simp only [hface q hq h0, sub_self]
    · rw [← hweak χ hχ hχs]
      congr 1
      funext q
      congr 2
      simp only [map_sub]
      abel
  obtain ⟨h1, h2⟩ := hC₀ q₀ a _ _ _ M' (Kg + M) hq₀ hD
  have hC₀M : C₀ * (M' : ℝ) ≤ C₁ * M' := mul_le_mul_of_nonneg_right (le_max_left _ _) M'.coe_nonneg
  have hfin : C₁ * (M' : ℝ) + M = (C₁ * (2 + 2 * L) + 1) * M := by rw [hM']; ring
  have hsub : rrClosedPatch q₀ (r / 2) ⊆ K := rrClosedPatch_mono q₀ (by linarith)
  refine ⟨fun q hq => ?_, ?_⟩
  · have hgq : g q = (g q - φg q) + φg q := by abel
    rw [hgq]
    calc ‖(g q - φg q) + φg q‖ ≤ ‖g q - φg q‖ + ‖φg q‖ := norm_add_le _ _
      _ ≤ C₁ * M' + M := add_le_add ((h1 q hq).trans hC₀M) (hφgbd q (hsub hq))
      _ = _ := hfin
  · have hH := rs_holder_add h2 (hφghol.mono hsub)
    have heq : (fun q => (g q - φg q) + φg q) = g := by funext q; abel
    rw [heq] at hH
    refine hH.mono_const ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_add, Real.coe_toNNReal', Real.coe_toNNReal']
    have h0 : 0 ≤ (C₁ * (2 + 2 * L) + 1) * (M : ℝ) := by positivity
    rw [max_eq_left h0, ← hfin]
    exact add_le_add (max_le (hC₀M) (by positivity)) le_rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.RSConclusion.mono
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderPremise_of_zero
