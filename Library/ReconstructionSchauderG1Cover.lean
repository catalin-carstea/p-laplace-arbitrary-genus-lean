import ReconstructionSchauderG1Data

/-!
# Reconstruction, G1: reduction to face centres and interior balls

The zero-data form of G1 (`ReconstructionFlatDivergenceSchauderZeroPremise`) is proved from the
**core premise** `ReconstructionFlatDivergenceSchauderCorePremise`, the same estimate for centres
either on the face (`q₀ 0 = 0`, the flat half ball) or at distance more than the radius from it
(`r < q₀ 0`, an interior ball, where the face condition is vacuous).

The covering argument (`reconstructionFlatDivergenceSchauderZeroPremise_of_core`): for a point
`x` of the half-size patch `K(q₀, r/2)`, either `x 0 ≤ r/32`, and the face estimate at the
projection `x*` of `x` with radius `r/8` covers `K(x, r/128)`, or `x 0 > r/32`, and the interior
estimate at `x` with radius `r/64` covers `K(x, r/128)`. Both patches lie in `K(q₀, r)`, so the
data restrict (`RSZeroData.restrict`). This bounds `g` and its Hölder quotient for pairs at
distance `≤ r/128`; pairs farther apart are handled by the sup bound. The constants depend only
on `β, λ, Λ, r`, which gives the uniformity in `q₀`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **G1 core premise**: the zero-data estimate at face centres and interior balls. -/
def ReconstructionFlatDivergenceSchauderCorePremise : Prop :=
  ∀ (β : ℝ≥0), 0 < β → β < 1 → ∀ (lam Lam r : ℝ), 0 < lam → 0 < r → ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M Kg : ℝ≥0),
    (q₀ 0 = 0 ∨ r < q₀ 0) → RSZeroData β lam Lam r q₀ a f g w M Kg → RSConclusion β C q₀ r g M

/-- The hypotheses restrict to a patch whose closed ball lies in the open ball. -/
theorem RSZeroData.restrict {β : ℝ≥0} {lam Lam r : ℝ} {q₀ : ChartPlane}
    {a : ChartPlane → Covector →L[ℝ] Covector} {f g : ChartPlane → Covector}
    {w : ChartPlane → ℝ} {M Kg : ℝ≥0} (d : RSZeroData β lam Lam r q₀ a f g w M Kg)
    {q₁ : ChartPlane} {ρ : ℝ} (hsub : dist q₁ q₀ + ρ < r) :
    RSZeroData β lam Lam ρ q₁ a f g w M Kg := by
  have hb : closedBall q₁ ρ ⊆ ball q₀ r := closedBall_subset_ball' (by linarith)
  have hK : rrClosedPatch q₁ ρ ⊆ rrClosedPatch q₀ r :=
    fun q hq => ⟨ball_subset_closedBall (hb hq.1), hq.2⟩
  have hO : rrPatch q₁ ρ ⊆ rrPatch q₀ r :=
    fun q hq => ⟨hb (ball_subset_closedBall hq.1), hq.2⟩
  refine ⟨fun q hq => d.ell q (hK hq), fun q hq => d.abd q (hK hq), d.ahol.mono hK,
    fun q hq => d.fbd q (hK hq), d.fhol.mono hK, d.wcont.mono hK, fun q hq => d.wbd q (hK hq),
    fun q hq => d.wdiff q (hO hq), d.ghol.mono hK, fun q hq => d.face q (hK hq), ?_⟩
  intro χ hχ hχs
  have hzero : ∀ q, q ∉ rrPatch q₁ ρ →
      fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q)) = 0 :=
    fun q hq => by simp [fderiv_of_notMem_tsupport ℝ fun h' => hq (hχs h')]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := rrPatch q₀ r) fun q hq =>
      hzero q fun h' => hq (hO h')]
  exact d.weak χ hχ (hχs.trans hO)

/-- The projection of a point to the face. -/
def rsFaceProj (x : ChartPlane) : ChartPlane := x - (x 0) • EuclideanSpace.single 0 1

theorem rsFaceProj_zero (x : ChartPlane) : rsFaceProj x 0 = 0 := by
  simp [rsFaceProj]

theorem dist_rsFaceProj (x : ChartPlane) : dist x (rsFaceProj x) = |x 0| := by
  rw [dist_eq_norm, rsFaceProj, sub_sub_cancel, norm_smul, PiLp.norm_single, norm_one,
    mul_one, Real.norm_eq_abs]

/-- Every point of the half-size patch has a neighbourhood patch of radius `r/128` on which the
core estimate applies. -/
private theorem rs_local {β : ℝ≥0} {lam Lam r : ℝ} (hr : 0 < r) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {q₀ : ChartPlane} {a : ChartPlane → Covector →L[ℝ] Covector} {f g : ChartPlane → Covector}
    {w : ChartPlane → ℝ} {M Kg : ℝ≥0} (d : RSZeroData β lam Lam r q₀ a f g w M Kg)
    (hF : ∀ c, c 0 = 0 → RSZeroData β lam Lam (r / 8) c a f g w M Kg →
      RSConclusion β C₀ c (r / 8) g M)
    (hI : ∀ c, r / 64 < c 0 → RSZeroData β lam Lam (r / 64) c a f g w M Kg →
      RSConclusion β C₀ c (r / 64) g M)
    {x : ChartPlane} (hx : x ∈ rrClosedPatch q₀ (r / 2)) :
    (∀ q ∈ rrClosedPatch x (r / 128), ‖g q‖ ≤ C₀ * M) ∧
      ∀ y ∈ rrClosedPatch x (r / 128), dist (g x) (g y) ≤ C₀ * M * dist x y ^ (β : ℝ) := by
  have hxq : dist x q₀ ≤ r / 2 := hx.1
  have hx0 : 0 ≤ x 0 := hx.2
  -- From a conclusion on a patch containing `K(x, r/128)`.
  have key : ∀ (c : ChartPlane) (ρ : ℝ), RSConclusion β C₀ c ρ g M →
      rrClosedPatch x (r / 128) ⊆ rrClosedPatch c (ρ / 2) →
      (∀ q ∈ rrClosedPatch x (r / 128), ‖g q‖ ≤ C₀ * M) ∧
      ∀ y ∈ rrClosedPatch x (r / 128), dist (g x) (g y) ≤ C₀ * M * dist x y ^ (β : ℝ) := by
    intro c ρ hc hsub
    have hxx : x ∈ rrClosedPatch x (r / 128) :=
      ⟨mem_closedBall_self (by positivity), hx0⟩
    refine ⟨fun q hq => hc.1 q (hsub hq), fun y hy => ?_⟩
    have h := hc.2.dist_le (hsub hxx) (hsub hy)
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  rcases le_or_gt (x 0) (r / 32) with hA | hB
  · set c := rsFaceProj x
    have hdc : dist x c = x 0 := by rw [dist_rsFaceProj, abs_of_nonneg hx0]
    have hcq : dist c q₀ + r / 8 < r := by
      have := dist_triangle c x q₀
      rw [dist_comm] at hdc
      linarith
    refine key c (r / 8) (hF c (rsFaceProj_zero x) (d.restrict hcq)) fun q hq => ⟨?_, hq.2⟩
    have hq1 : dist q x ≤ r / 128 := hq.1
    have := dist_triangle q x c
    rw [mem_closedBall]
    linarith
  · have hcq : dist x q₀ + r / 64 < r := by linarith
    refine key x (r / 64) (hI x (by linarith) (d.restrict hcq)) fun q hq => ⟨?_, hq.2⟩
    have hq1 : dist q x ≤ r / 128 := hq.1
    rw [mem_closedBall]
    linarith

/-- **Covering reduction**: the core premise gives G1 with zero face data. -/
theorem reconstructionFlatDivergenceSchauderZeroPremise_of_core
    (h : ReconstructionFlatDivergenceSchauderCorePremise) :
    ReconstructionFlatDivergenceSchauderZeroPremise := by
  intro β hβ hβ1 lam Lam r hlam hr
  obtain ⟨CF, hCF⟩ := h β hβ hβ1 lam Lam (r / 8) hlam (by positivity)
  obtain ⟨CI, hCI⟩ := h β hβ hβ1 lam Lam (r / 64) hlam (by positivity)
  set C₀ : ℝ := max (max CF CI) 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  set δ : ℝ := r / 128
  have hδ : 0 < δ := by positivity
  set D : ℝ := δ ^ (-(β : ℝ))
  have hD : 0 ≤ D := Real.rpow_nonneg hδ.le _
  refine ⟨C₀ * (1 + 2 * D), ?_⟩
  intro q₀ a f g w M Kg hq₀ d
  have hF : ∀ c, c 0 = 0 → RSZeroData β lam Lam (r / 8) c a f g w M Kg →
      RSConclusion β C₀ c (r / 8) g M := fun c hc dc =>
    (hCF c a f g w M Kg (Or.inl hc) dc).mono ((le_max_left _ _).trans (le_max_left _ _))
  have hI : ∀ c, r / 64 < c 0 → RSZeroData β lam Lam (r / 64) c a f g w M Kg →
      RSConclusion β C₀ c (r / 64) g M := fun c hc dc =>
    (hCI c a f g w M Kg (Or.inr hc) dc).mono ((le_max_right _ _).trans (le_max_left _ _))
  have hloc := fun x (hx : x ∈ rrClosedPatch q₀ (r / 2)) => rs_local hr hC₀ d hF hI hx
  have hM0 : (0 : ℝ) ≤ C₀ * M := by positivity
  have hle : C₀ * (M : ℝ) ≤ C₀ * (1 + 2 * D) * M := by nlinarith
  have hsup : ∀ x ∈ rrClosedPatch q₀ (r / 2), ‖g x‖ ≤ C₀ * M := fun x hx =>
    (hloc x hx).1 x ⟨mem_closedBall_self hδ.le, hx.2⟩
  refine ⟨fun x hx => (hsup x hx).trans hle, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hdβ : 0 ≤ dist x y ^ (β : ℝ) := Real.rpow_nonneg dist_nonneg _
  rcases le_or_gt (dist x y) δ with hnear | hfar
  · have hy' : y ∈ rrClosedPatch x δ := ⟨by rw [mem_closedBall, dist_comm]; exact hnear, hy.2⟩
    exact ((hloc x hx).2 y hy').trans (mul_le_mul_of_nonneg_right hle hdβ)
  · have h1 : 1 ≤ D * dist x y ^ (β : ℝ) := by
      have hpow : δ ^ (β : ℝ) ≤ dist x y ^ (β : ℝ) :=
        Real.rpow_le_rpow hδ.le hfar.le β.coe_nonneg
      have hpos : 0 < δ ^ (β : ℝ) := Real.rpow_pos_of_pos hδ _
      have hinv : D * δ ^ (β : ℝ) = 1 := by
        simp only [D]
        rw [Real.rpow_neg hδ.le, inv_mul_cancel₀ hpos.ne']
      calc (1 : ℝ) = D * δ ^ (β : ℝ) := hinv.symm
        _ ≤ D * dist x y ^ (β : ℝ) := mul_le_mul_of_nonneg_left hpow hD
    calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := by
          rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ C₀ * M + C₀ * M := add_le_add (hsup x hx) (hsup y hy)
      _ ≤ 2 * (C₀ * M) * (D * dist x y ^ (β : ℝ)) := by nlinarith
      _ ≤ C₀ * (1 + 2 * D) * M * dist x y ^ (β : ℝ) := by nlinarith

/-- **G1 from the core premise.** -/
theorem reconstructionFlatDivergenceSchauderPremise_of_core
    (h : ReconstructionFlatDivergenceSchauderCorePremise) :
    ReconstructionFlatDivergenceSchauderPremise :=
  reconstructionFlatDivergenceSchauderPremise_of_zero
    (reconstructionFlatDivergenceSchauderZeroPremise_of_core h)

end PLaplaceGenus

#print axioms PLaplaceGenus.RSZeroData.restrict
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderZeroPremise_of_core
#print axioms PLaplaceGenus.reconstructionFlatDivergenceSchauderPremise_of_core
