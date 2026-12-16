import ReconstructionGradientHolderTangential
import ReconstructionSchauderG1Cover
import ReconstructionBootstrapHolder

/-!
# The flat divergence `C^α` premise: reduction to zero face data

`ReconstructionFlatDivergenceHolderPremise` asks for the `C^α` estimate up to a flat face of a
weak solution `w` of `∂ᵢ(aⁱʲ ∂ⱼ w + fⁱ) = 0` with `w = φ` on the face. This module records the
hypotheses with zero face data as a structure `RDHZeroData`, states the zero-data form
`ReconstructionFlatDivergenceHolderZeroPremise` (with the harmless extra normalisation `α ≤ 1`),
and proves the premise from it (`reconstructionFlatDivergenceHolderPremise_of_zero`): subtract
the datum, `w' = w - φ`, `g' = g - φg`, `f' = f + a φg`. Then `a g' + f' = a g + f` pointwise,
so the weak equation is unchanged, and the bounds hold with `M' = (2 + Λ⁺) M`. The datum `φ` is
`‖rbLin‖ M`-Lipschitz on the convex closed patch, hence `α`-Hölder on the half-size patch.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- The hypotheses of `ReconstructionFlatDivergenceHolderPremise` with zero face data, on the
patch of radius `r` at `q₀`. -/
structure RDHZeroData (lam Lam r : ℝ) (δ : ℝ → ℝ) (q₀ : ChartPlane)
    (a : ChartPlane → Covector →L[ℝ] Covector) (f g : ChartPlane → Covector)
    (w : ChartPlane → ℝ) (M : ℝ≥0) : Prop where
  ell : ∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ a q η ⬝ᵥ η
  abd : ∀ q ∈ rrClosedPatch q₀ r, ‖a q‖ ≤ Lam
  amod : ∀ ε : ℝ, 0 < ε → ∀ x ∈ rrClosedPatch q₀ r, ∀ y ∈ rrClosedPatch q₀ r,
    dist x y < δ ε → dist (a x) (a y) ≤ ε
  fcont : ContinuousOn f (rrClosedPatch q₀ r)
  fbd : ∀ q ∈ rrClosedPatch q₀ r, ‖f q‖ ≤ M
  wcont : ContinuousOn w (rrClosedPatch q₀ r)
  wbd : ∀ q ∈ rrClosedPatch q₀ r, |w q| ≤ M
  wdiff : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ w q ∧ chartDifferential w q = g q
  gcont : ContinuousOn g (rrClosedPatch q₀ r)
  face : ∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → w q = 0
  weak : ∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ rrPatch q₀ r →
    (∫ q in rrPatch q₀ r, fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q))) = 0

/-- **The flat divergence `C^α` premise with zero face data** (the special case `φ = 0` of
`ReconstructionFlatDivergenceHolderPremise`, with the exponent normalised to `α ≤ 1`). -/
def ReconstructionFlatDivergenceHolderZeroPremise : Prop :=
  ∀ (lam Lam r : ℝ) (δ : ℝ → ℝ), 0 < lam → 0 < r → (∀ ε : ℝ, 0 < ε → 0 < δ ε) →
  ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M : ℝ≥0),
    0 ≤ q₀ 0 → RDHZeroData lam Lam r δ q₀ a f g w M →
    HolderOnWith (C * M).toNNReal α w (rrClosedPatch q₀ (r / 2))

/-- A function continuous on the closed patch, differentiable on the open patch with a gradient
bounded by `M` that extends continuously, is `‖rbLin‖ M`-Lipschitz on the closed patch. -/
theorem rdh_dist_le_of_gradient {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    {u : ChartPlane → ℝ} {v : ChartPlane → Covector} {M : ℝ}
    (hu : ContinuousOn u (rrClosedPatch q₀ r))
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : ContinuousOn v (rrClosedPatch q₀ r)) (hvb : ∀ q ∈ rrClosedPatch q₀ r, ‖v q‖ ≤ M)
    {x y : ChartPlane} (hx : x ∈ rrClosedPatch q₀ r) (hy : y ∈ rrClosedPatch q₀ r) :
    dist (u x) (u y) ≤ ‖rbLin‖ * M * dist x y := by
  have hder := rb_hasFDerivWithinAt_of_chartDifferential hq₀ hr hu hdu hv
  have h := (rb_convex_rrClosedPatch q₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun z => rbLin (v z)) (C := ‖rbLin‖ * M) (fun z hz => hder z hz)
    (fun z hz => (rbLin.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hvb z hz) (norm_nonneg _))) hy hx
  rw [dist_eq_norm, dist_eq_norm]
  exact h

/-- **Reduction to zero face data.** -/
theorem reconstructionFlatDivergenceHolderPremise_of_zero
    (h : ReconstructionFlatDivergenceHolderZeroPremise) :
    ReconstructionFlatDivergenceHolderPremise := by
  intro lam Lam r δ hlam hr hδ
  obtain ⟨α, hα, hα1, C₀, hC₀⟩ := h lam Lam r δ hlam hr hδ
  set L : ℝ≥0 := Lam.toNNReal
  set C₁ : ℝ := max C₀ 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set B : ℝ := ‖rbLin‖ * r ^ ((1 : ℝ) - α)
  have hB : 0 ≤ B := by positivity
  refine ⟨α, hα, C₁ * (2 + L) + B, ?_⟩
  intro q₀ a f g φg w φ M hq₀ hell habd hamod hfc hfbd hφc hφd hφbd hφgL hwc hwbd hwd hgc
    hface hweak
  set K := rrClosedPatch q₀ r
  have hLam : Lam ≤ (L : ℝ) := Real.le_coe_toNNReal Lam
  have hab : ∀ q ∈ K, ‖a q‖ ≤ (L : ℝ) := fun q hq => (habd q hq).trans hLam
  set M' : ℝ≥0 := (2 + L) * M
  have hM' : (M' : ℝ) = (2 + (L : ℝ)) * M := by simp [M']
  have hφgbd : ∀ q ∈ K, ‖φg q‖ ≤ (M : ℝ) := fun q hq => (hφbd q hq).2
  have hφgc : ContinuousOn φg K := hφgL.continuousOn
  have hac : ContinuousOn a K := by
    refine rgh_continuousOn_of_modulus fun ε hε => ⟨δ ε, hδ ε hε, fun x hx y hy hxy => ?_⟩
    exact hamod ε hε x hx y hy hxy
  have hD : RDHZeroData lam Lam r δ q₀ a (fun q => f q + a q (φg q)) (fun q => g q - φg q)
      (fun q => w q - φ q) M' := by
    refine ⟨hell, habd, hamod, hfc.add (hac.clm_apply hφgc), fun q hq => ?_, hwc.sub hφc,
      fun q hq => ?_, fun q hq => ?_, hgc.sub hφgc, fun q hq h0 => ?_, fun χ hχ hχs => ?_⟩
    · calc ‖f q + a q (φg q)‖ ≤ ‖f q‖ + ‖a q‖ * ‖φg q‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl ((a q).le_opNorm _))
        _ ≤ M + L * M := add_le_add (hfbd q hq)
            (mul_le_mul (hab q hq) (hφgbd q hq) (norm_nonneg _) L.coe_nonneg)
        _ ≤ M' := by rw [hM']; nlinarith [L.coe_nonneg, M.coe_nonneg]
    · calc |w q - φ q| ≤ |w q| + |φ q| := abs_sub _ _
        _ ≤ M + M := add_le_add (hwbd q hq) (hφbd q hq).1
        _ ≤ M' := by rw [hM']; nlinarith [L.coe_nonneg, M.coe_nonneg]
    · obtain ⟨hw1, hw2⟩ := hwd q hq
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
  have h2 := hC₀ q₀ a _ _ _ M' hq₀ hD
  have hsub : rrClosedPatch q₀ (r / 2) ⊆ K := rrClosedPatch_mono q₀ (by linarith)
  -- The datum is Lipschitz, hence Hölder on the half-size patch.
  have hφH : ∀ x ∈ rrClosedPatch q₀ (r / 2), ∀ y ∈ rrClosedPatch q₀ (r / 2),
      dist (φ x) (φ y) ≤ B * M * dist x y ^ (α : ℝ) := by
    intro x hx y hy
    have hl := rdh_dist_le_of_gradient hq₀ hr hφc (fun q hq => hφd q hq) hφgc hφgbd
      (hsub hx) (hsub hy)
    have hd : dist x y ≤ r := by
      have h1 : dist x q₀ ≤ r / 2 := hx.1
      have h2 : dist y q₀ ≤ r / 2 := hy.1
      have := dist_triangle_right x y q₀
      linarith
    have hdd : dist x y = dist x y ^ (α : ℝ) * dist x y ^ ((1 : ℝ) - α) := by
      rw [← Real.rpow_add_of_nonneg dist_nonneg α.coe_nonneg (by simpa using hα1)]
      simp
    have hp : dist x y ^ ((1 : ℝ) - α) ≤ r ^ ((1 : ℝ) - α) :=
      Real.rpow_le_rpow dist_nonneg hd (by simpa using hα1)
    have hp0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc dist (φ x) (φ y) ≤ ‖rbLin‖ * M * dist x y := hl
      _ = ‖rbLin‖ * M * (dist x y ^ (α : ℝ) * dist x y ^ ((1 : ℝ) - α)) := by rw [← hdd]
      _ ≤ ‖rbLin‖ * M * (dist x y ^ (α : ℝ) * r ^ ((1 : ℝ) - α)) := by gcongr
      _ = B * M * dist x y ^ (α : ℝ) := by simp only [B]; ring
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have hw' := h2.dist_le hx hy
  have hwxy : w x - w y = ((w x - φ x) - (w y - φ y)) + (φ x - φ y) := by ring
  have hdβ : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hC : ((C₀ * M').toNNReal : ℝ) ≤ C₁ * (2 + L) * M := by
    rw [Real.coe_toNNReal', hM']
    refine max_le ?_ (by positivity)
    have : C₀ * ((2 + (L : ℝ)) * M) ≤ C₁ * ((2 + (L : ℝ)) * M) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  rw [Real.coe_toNNReal _ (by positivity)]
  calc dist (w x) (w y) ≤ dist (w x - φ x) (w y - φ y) + dist (φ x) (φ y) := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hwxy]; exact norm_add_le _ _
    _ ≤ ((C₀ * M').toNNReal : ℝ) * dist x y ^ (α : ℝ) + B * M * dist x y ^ (α : ℝ) :=
        add_le_add hw' (hφH x hx y hy)
    _ ≤ C₁ * (2 + L) * M * dist x y ^ (α : ℝ) + B * M * dist x y ^ (α : ℝ) := by gcongr
    _ = (C₁ * (2 + L) + B) * M * dist x y ^ (α : ℝ) := by ring

end PLaplaceGenus

#print axioms PLaplaceGenus.rdh_dist_le_of_gradient
#print axioms PLaplaceGenus.reconstructionFlatDivergenceHolderPremise_of_zero
