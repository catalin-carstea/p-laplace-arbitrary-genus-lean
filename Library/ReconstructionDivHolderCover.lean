import ReconstructionDivHolderData

/-!
# The flat divergence `C^α` premise: reduction to face centres and interior balls

The zero-data premise `ReconstructionFlatDivergenceHolderZeroPremise` is proved from the
**core premise** `ReconstructionFlatDivergenceHolderCorePremise`, the same estimate for centres
either on the face (`q₀ 0 = 0`, the flat half ball) or at distance more than the radius from it
(`r < q₀ 0`, an interior ball, where the face condition is vacuous).

The covering argument (`reconstructionFlatDivergenceHolderZeroPremise_of_core`) is that of
`ReconstructionSchauderG1Cover`: for `x` in the half-size patch `K(q₀, r/2)`, either
`x 0 ≤ r/32`, and the face estimate at the projection of `x` with radius `r/8` covers
`K(x, r/128)`, or `x 0 > r/32`, and the interior estimate at `x` with radius `r/64` covers
`K(x, r/128)`. Pairs at distance at most `δ₀ = min (r/128) 1` are handled locally (the smaller
exponent `α = min α_F α_I` is admissible since `δ₀ ≤ 1`), pairs farther apart by `|w| ≤ M`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

/-- **The core premise**: the zero-data `C^α` estimate at face centres and interior balls. -/
def ReconstructionFlatDivergenceHolderCorePremise : Prop :=
  ∀ (lam Lam r : ℝ) (δ : ℝ → ℝ), 0 < lam → 0 < r → (∀ ε : ℝ, 0 < ε → 0 < δ ε) →
  ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ,
  ∀ (q₀ : ChartPlane) (a : ChartPlane → Covector →L[ℝ] Covector)
    (f g : ChartPlane → Covector) (w : ChartPlane → ℝ) (M : ℝ≥0),
    (q₀ 0 = 0 ∨ r < q₀ 0) → RDHZeroData lam Lam r δ q₀ a f g w M →
    HolderOnWith (C * M).toNNReal α w (rrClosedPatch q₀ (r / 2))

/-- The hypotheses restrict to a patch whose closed ball lies in the open ball. -/
theorem RDHZeroData.restrict {lam Lam r : ℝ} {δ : ℝ → ℝ} {q₀ : ChartPlane}
    {a : ChartPlane → Covector →L[ℝ] Covector} {f g : ChartPlane → Covector}
    {w : ChartPlane → ℝ} {M : ℝ≥0} (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    {q₁ : ChartPlane} {ρ : ℝ} (hsub : dist q₁ q₀ + ρ < r) :
    RDHZeroData lam Lam ρ δ q₁ a f g w M := by
  have hb : closedBall q₁ ρ ⊆ ball q₀ r := closedBall_subset_ball' (by linarith)
  have hK : rrClosedPatch q₁ ρ ⊆ rrClosedPatch q₀ r :=
    fun q hq => ⟨ball_subset_closedBall (hb hq.1), hq.2⟩
  have hO : rrPatch q₁ ρ ⊆ rrPatch q₀ r :=
    fun q hq => ⟨hb (ball_subset_closedBall hq.1), hq.2⟩
  refine ⟨fun q hq => d.ell q (hK hq), fun q hq => d.abd q (hK hq),
    fun ε hε x hx y hy hxy => d.amod ε hε x (hK hx) y (hK hy) hxy, d.fcont.mono hK,
    fun q hq => d.fbd q (hK hq), d.wcont.mono hK, fun q hq => d.wbd q (hK hq),
    fun q hq => d.wdiff q (hO hq), d.gcont.mono hK, fun q hq => d.face q (hK hq), ?_⟩
  intro χ hχ hχs
  have hzero : ∀ q, q ∉ rrPatch q₁ ρ →
      fderiv ℝ χ q (WithLp.toLp 2 (a q (g q) + f q)) = 0 :=
    fun q hq => by simp [fderiv_of_notMem_tsupport ℝ fun h' => hq (hχs h')]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := rrPatch q₀ r) fun q hq =>
      hzero q fun h' => hq (hO h')]
  exact d.weak χ hχ (hχs.trans hO)

/-- On `[0, 1]`, a larger exponent gives a smaller power. -/
theorem rdh_rpow_le_of_le_one {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) {α β : ℝ≥0} (hα : 0 < α)
    (hαβ : α ≤ β) : d ^ (β : ℝ) ≤ d ^ (α : ℝ) := by
  rcases hd0.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow (NNReal.coe_ne_zero.2 (hα.trans_le hαβ).ne'),
      Real.zero_rpow (NNReal.coe_ne_zero.2 hα.ne')]
  · exact Real.rpow_le_rpow_of_exponent_ge h hd1 (by exact_mod_cast hαβ)

/-- Every point of the half-size patch has a neighbourhood patch of radius `r/128` on which a
core estimate applies. -/
private theorem rdh_local {lam Lam r : ℝ} {δ : ℝ → ℝ} (hr : 0 < r) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    {αF αI : ℝ≥0} {q₀ : ChartPlane} {a : ChartPlane → Covector →L[ℝ] Covector}
    {f g : ChartPlane → Covector} {w : ChartPlane → ℝ} {M : ℝ≥0}
    (d : RDHZeroData lam Lam r δ q₀ a f g w M)
    (hF : ∀ c, c 0 = 0 → RDHZeroData lam Lam (r / 8) δ c a f g w M →
      HolderOnWith (C₀ * M).toNNReal αF w (rrClosedPatch c (r / 8 / 2)))
    (hI : ∀ c, r / 64 < c 0 → RDHZeroData lam Lam (r / 64) δ c a f g w M →
      HolderOnWith (C₀ * M).toNNReal αI w (rrClosedPatch c (r / 64 / 2)))
    {x : ChartPlane} (hx : x ∈ rrClosedPatch q₀ (r / 2)) :
    ∃ β : ℝ≥0, (β = αF ∨ β = αI) ∧
      ∀ y ∈ rrClosedPatch x (r / 128), dist (w x) (w y) ≤ C₀ * M * dist x y ^ (β : ℝ) := by
  have hxq : dist x q₀ ≤ r / 2 := hx.1
  have hx0 : 0 ≤ x 0 := hx.2
  have hxx : x ∈ rrClosedPatch x (r / 128) := ⟨mem_closedBall_self (by positivity), hx0⟩
  have key : ∀ (β : ℝ≥0) (S : Set ChartPlane), HolderOnWith (C₀ * M).toNNReal β w S →
      rrClosedPatch x (r / 128) ⊆ S →
      ∀ y ∈ rrClosedPatch x (r / 128), dist (w x) (w y) ≤ C₀ * M * dist x y ^ (β : ℝ) := by
    intro β S hc hsub y hy
    have h := hc.dist_le (hsub hxx) (hsub hy)
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  rcases le_or_gt (x 0) (r / 32) with hA | hB
  · set c := rsFaceProj x
    have hdc : dist x c = x 0 := by rw [dist_rsFaceProj, abs_of_nonneg hx0]
    have hcq : dist c q₀ + r / 8 < r := by
      have := dist_triangle c x q₀
      rw [dist_comm] at hdc
      linarith
    refine ⟨αF, Or.inl rfl, key αF _ (hF c (rsFaceProj_zero x) (d.restrict hcq))
      fun q hq => ⟨?_, hq.2⟩⟩
    have hq1 : dist q x ≤ r / 128 := hq.1
    have := dist_triangle q x c
    rw [mem_closedBall]
    linarith
  · have hcq : dist x q₀ + r / 64 < r := by linarith
    refine ⟨αI, Or.inr rfl, key αI _ (hI x (by linarith) (d.restrict hcq))
      fun q hq => ⟨?_, hq.2⟩⟩
    have hq1 : dist q x ≤ r / 128 := hq.1
    rw [mem_closedBall]
    linarith

/-- **Covering reduction**: the core premise gives the zero-data premise. -/
theorem reconstructionFlatDivergenceHolderZeroPremise_of_core
    (h : ReconstructionFlatDivergenceHolderCorePremise) :
    ReconstructionFlatDivergenceHolderZeroPremise := by
  intro lam Lam r δ hlam hr hδ
  obtain ⟨αF, hαF, hαF1, CF, hCF⟩ := h lam Lam (r / 8) δ hlam (by positivity) hδ
  obtain ⟨αI, hαI, hαI1, CI, hCI⟩ := h lam Lam (r / 64) δ hlam (by positivity) hδ
  set α : ℝ≥0 := min αF αI
  have hα : 0 < α := lt_min hαF hαI
  have hα1 : α ≤ 1 := (min_le_left _ _).trans hαF1
  set C₀ : ℝ := max (max CF CI) 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  set δ₀ : ℝ := min (r / 128) 1
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) one_pos
  set D : ℝ := δ₀ ^ (-(α : ℝ))
  have hD : 0 ≤ D := Real.rpow_nonneg hδ₀.le _
  refine ⟨α, hα, hα1, C₀ + 2 * D, ?_⟩
  intro q₀ a f g w M hq₀ d
  have hmono : ∀ (Cx : ℝ) (β : ℝ≥0) (S : Set ChartPlane), Cx ≤ C₀ →
      HolderOnWith (Cx * M).toNNReal β w S → HolderOnWith (C₀ * M).toNNReal β w S :=
    fun Cx β S hle hH => hH.mono_const
      (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hle M.coe_nonneg))
  have hF : ∀ c, c 0 = 0 → RDHZeroData lam Lam (r / 8) δ c a f g w M →
      HolderOnWith (C₀ * M).toNNReal αF w (rrClosedPatch c (r / 8 / 2)) := fun c hc dc =>
    hmono _ _ _ ((le_max_left _ _).trans (le_max_left _ _)) (hCF c a f g w M (Or.inl hc) dc)
  have hI : ∀ c, r / 64 < c 0 → RDHZeroData lam Lam (r / 64) δ c a f g w M →
      HolderOnWith (C₀ * M).toNNReal αI w (rrClosedPatch c (r / 64 / 2)) := fun c hc dc =>
    hmono _ _ _ ((le_max_right _ _).trans (le_max_left _ _)) (hCI c a f g w M (Or.inr hc) dc)
  have hM0 : (0 : ℝ) ≤ C₀ * M := by positivity
  have hsub : rrClosedPatch q₀ (r / 2) ⊆ rrClosedPatch q₀ r := rrClosedPatch_mono q₀ (by linarith)
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  have hdα : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  rcases le_or_gt (dist x y) δ₀ with hnear | hfar
  · obtain ⟨β, hβ, hloc⟩ := rdh_local hr hC₀ d hF hI hx
    have hy' : y ∈ rrClosedPatch x (r / 128) :=
      ⟨by rw [mem_closedBall, dist_comm]; exact hnear.trans (min_le_left _ _), hy.2⟩
    have hαβ : α ≤ β := by
      rcases hβ with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hp : dist x y ^ (β : ℝ) ≤ dist x y ^ (α : ℝ) :=
      rdh_rpow_le_of_le_one dist_nonneg (hnear.trans (min_le_right _ _)) hα hαβ
    calc dist (w x) (w y) ≤ C₀ * M * dist x y ^ (β : ℝ) := hloc y hy'
      _ ≤ C₀ * M * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hp hM0
      _ ≤ (C₀ + 2 * D) * M * dist x y ^ (α : ℝ) := by
          have : 0 ≤ 2 * D * M * dist x y ^ (α : ℝ) := by positivity
          nlinarith
  · have h1 : 1 ≤ D * dist x y ^ (α : ℝ) := by
      have hpow : δ₀ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow hδ₀.le hfar.le α.coe_nonneg
      have hpos : 0 < δ₀ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ₀ _
      have hinv : D * δ₀ ^ (α : ℝ) = 1 := by
        simp only [D]
        rw [Real.rpow_neg hδ₀.le, inv_mul_cancel₀ hpos.ne']
      calc (1 : ℝ) = D * δ₀ ^ (α : ℝ) := hinv.symm
        _ ≤ D * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow hD
    have hMx := d.wbd x (hsub hx)
    have hMy := d.wbd y (hsub hy)
    calc dist (w x) (w y) ≤ |w x| + |w y| := by
          rw [Real.dist_eq]; exact abs_sub _ _
      _ ≤ M + M := add_le_add hMx hMy
      _ ≤ 2 * M * (D * dist x y ^ (α : ℝ)) := by nlinarith [M.coe_nonneg]
      _ ≤ (C₀ + 2 * D) * M * dist x y ^ (α : ℝ) := by
          have : 0 ≤ C₀ * M * dist x y ^ (α : ℝ) := by positivity
          nlinarith

/-- **The flat divergence `C^α` premise from the core premise.** -/
theorem reconstructionFlatDivergenceHolderPremise_of_core
    (h : ReconstructionFlatDivergenceHolderCorePremise) :
    ReconstructionFlatDivergenceHolderPremise :=
  reconstructionFlatDivergenceHolderPremise_of_zero
    (reconstructionFlatDivergenceHolderZeroPremise_of_core h)

end PLaplaceGenus

#print axioms PLaplaceGenus.RDHZeroData.restrict
#print axioms PLaplaceGenus.rdh_rpow_le_of_le_one
#print axioms PLaplaceGenus.reconstructionFlatDivergenceHolderZeroPremise_of_core
#print axioms PLaplaceGenus.reconstructionFlatDivergenceHolderPremise_of_core
