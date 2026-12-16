import StrictSubharmonicMax
import HolChartForms

/-!
# Lemma 7 (weighted gradient bound): the maximum principle conclusion

* `exists_frontier_ge_of_chart_exp_strictSubharmonic` : maximum principle on a compact subset `K`
  of a space with complex charts, for a function which near every interior point where it is
  positive reads, in some chart, as `exp ∘ u` with `Δu > 0`.
* `laplacian_weightedLogNorm_pos` : in a chart, `u = log‖B‖ + m - τ h + L ρ` has `Δu > 0` where
  the holomorphic `B` does not vanish, if `Δh = 0`, `Δm ≥ -K` (`m = log |dz|_g`), `Δρ ≥ δ > 0`
  `L ≥ 0` and `L δ > K`. The constant `L` is independent of `τ` and `h`.
* `weighted_gradient_bound_of_local` : **Lemma 7, assembly.** If `Ψ = Φ · e^{-Re b + L ρ}` is
  locally `‖B‖ e^{m - τ h + L ρ}` with `B` holomorphic (this is `|B|_g e^{-τh+Lρ}` for
  `B = e^{-b} A`, `Φ = e^{-τh} |A|_g`), `|Re b| ≤ β` and `0 ≤ ρ ≤ P` on `M`, then
  `sup_M Φ ≤ e^{2β + L P} sup_{∂M} Φ`.
* `weighted_gradient_bound_complex` : the complex case from the real and imaginary parts.
-/

open Set Filter Topology
open scoped Laplacian

noncomputable section

namespace PLaplaceGenus

/-- **Maximum principle on a surface (chart form).** Let `K` be compact with nonempty frontier and
`Φ ≥ 0` continuous on `K`. Suppose that near every interior point `p` of `K` with `Φ p > 0`,
some chart `e` reads `Φ ∘ e.symm = exp ∘ u` on an open `U ∋ e p` with `u` of class `C²` and
`Δu > 0`. Then every value of `Φ` on `K` is dominated by a value on the frontier. -/
theorem exists_frontier_ge_of_chart_exp_strictSubharmonic {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) (hKne : K.Nonempty) (hfr : (frontier K).Nonempty)
    {Φ : Y → ℝ} (hΦc : ContinuousOn Φ K) (hΦ0 : ∀ p, 0 ≤ Φ p)
    (hloc : ∀ p ∈ interior K, 0 < Φ p → ∃ e : OpenPartialHomeomorph Y ℂ, p ∈ e.source ∧
      ∃ U : Set ℂ, IsOpen U ∧ e p ∈ U ∧ U ⊆ e.target ∧ ∃ u : ℂ → ℝ, ContDiffOn ℝ 2 u U ∧
        (∀ w ∈ U, 0 < Δ u w) ∧ ∀ w ∈ U, Φ (e.symm w) = Real.exp (u w)) :
    ∀ p ∈ K, ∃ q ∈ frontier K, Φ p ≤ Φ q := by
  obtain ⟨p0, hp0K, hp0max⟩ := hK.exists_isMaxOn hKne hΦc
  have key : ∃ q ∈ frontier K, Φ p0 ≤ Φ q := by
    by_cases hint : p0 ∈ interior K
    · by_cases hpos : 0 < Φ p0
      · exfalso
        obtain ⟨e, hpe, U, hU, hpU, hUt, u, hu, hΔ, hΦu⟩ := hloc p0 hint hpos
        refine not_isLocalMax_of_laplacian_pos hU hu hΔ (e p0) hpU ?_
        have hsymm : e.symm (e p0) = p0 := e.left_inv hpe
        have hcont : ContinuousAt e.symm (e p0) := e.continuousAt_symm (e.map_source hpe)
        have hev : ∀ᶠ w in 𝓝 (e p0), e.symm w ∈ interior K := by
          refine hcont.preimage_mem_nhds ?_
          rw [hsymm]; exact isOpen_interior.mem_nhds hint
        filter_upwards [hU.mem_nhds hpU, hev] with w hwU hwK
        have h1 := hp0max (interior_subset hwK)
        simp only [Set.mem_ofPred_eq] at h1
        have h2 := hΦu (e p0) hpU
        rw [hsymm] at h2
        rw [hΦu w hwU, h2] at h1
        exact Real.exp_le_exp.mp h1
      · obtain ⟨w, hw⟩ := hfr
        refine ⟨w, hw, ?_⟩
        have : Φ p0 = 0 := le_antisymm (not_lt.mp hpos) (hΦ0 p0)
        rw [this]; exact hΦ0 w
    · exact ⟨p0, ⟨subset_closure hp0K, hint⟩, le_rfl⟩
  obtain ⟨q, hq, hle⟩ := key
  intro p hp
  exact ⟨q, hq, (hp0max hp).trans hle⟩

/-- **The weighted logarithm is strictly subharmonic.** On an open `U` where `B` is holomorphic
and nonvanishing, `u = log‖B‖ + m - τ h + L ρ` is `C²` with `Δu > 0`, provided `h` is harmonic,
`Δm ≥ -K`, `Δρ ≥ δ`, `0 ≤ L` and `K < L δ`. -/
theorem laplacian_weightedLogNorm_pos {U : Set ℂ} (hU : IsOpen U) {B : ℂ → ℂ}
    (hB : DifferentiableOn ℂ B U) (hB0 : ∀ z ∈ U, B z ≠ 0) {m h ρ : ℂ → ℝ}
    (hm : ContDiffOn ℝ 2 m U) (hh : ContDiffOn ℝ 2 h U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hΔh : ∀ z ∈ U, Δ h z = 0) {K δ L τ : ℝ} (hΔm : ∀ z ∈ U, -K ≤ Δ m z)
    (hΔρ : ∀ z ∈ U, δ ≤ Δ ρ z) (hL0 : 0 ≤ L) (hL : K < L * δ) :
    ContDiffOn ℝ 2 ((fun z => Real.log ‖B z‖) + m - τ • h + L • ρ) U ∧
      ∀ z ∈ U, 0 < Δ ((fun z => Real.log ‖B z‖) + m - τ • h + L • ρ) z := by
  obtain ⟨hlog, hΔlog⟩ := laplacian_log_norm_eq_zero hU hB hB0
  refine ⟨((hlog.add hm).sub (hh.const_smul τ)).add (hρ.const_smul L), fun z hz => ?_⟩
  have hn := hU.mem_nhds hz
  have a1 := hlog.contDiffAt hn
  have a2 := hm.contDiffAt hn
  have a3 := hh.contDiffAt hn
  have a4 := hρ.contDiffAt hn
  have b12 : ContDiffAt ℝ 2 ((fun z => Real.log ‖B z‖) + m) z := a1.add a2
  have b3 : ContDiffAt ℝ 2 (τ • h) z := a3.const_smul τ
  have b4 : ContDiffAt ℝ 2 (L • ρ) z := a4.const_smul L
  have b123 : ContDiffAt ℝ 2 ((fun z => Real.log ‖B z‖) + m - τ • h) z := b12.sub b3
  rw [b123.laplacian_add b4, b12.laplacian_sub b3, a1.laplacian_add a2,
    InnerProductSpace.laplacian_smul τ a3, InnerProductSpace.laplacian_smul L a4, hΔlog z hz,
    hΔh z hz]
  have h1 := hΔm z hz
  have h2 := hΔρ z hz
  have h3 : L * δ ≤ L * Δ ρ z := mul_le_mul_of_nonneg_left h2 hL0
  simp only [smul_eq_mul, mul_zero, sub_zero, zero_add]
  linarith

/-- **Lemma 7, assembly (real solutions).** Let `M` be compact with nonempty frontier, `Φ ≥ 0`
continuous on `M` (in Lemma 7, `Φ = e^{-τh} |s dv|_g`), `b, ρ` with `|Re b| ≤ β` and
`0 ≤ ρ ≤ P` on `M`, continuous there. Suppose that near every interior point of `M` there is a
chart `e` in which `Φ · e^{-Re b + L ρ}` reads `‖B‖ e^{m - τ h + L ρ'}` on an open `U ∋ e p`
with `B` holomorphic, `h` harmonic, `Δm ≥ -K`, `Δρ' ≥ δ`, `K < L δ` (`m`, `ρ'` are the chart
readings of `log |dz|_g` and of `ρ`). Then `Φ ≤ e^{2β + L P} S` on `M` for every bound `S` of `Φ`
on the frontier. -/
theorem weighted_gradient_bound_of_local {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {M : Set Y}
    (hM : IsCompact M) (hMne : M.Nonempty) (hfr : (frontier M).Nonempty)
    {Φ : Y → ℝ} (hΦc : ContinuousOn Φ M) (hΦ0 : ∀ p, 0 ≤ Φ p)
    {b : Y → ℂ} (hbc : ContinuousOn b M) {ρ : Y → ℝ} (hρc : ContinuousOn ρ M)
    {β P L K δ τ : ℝ} (hβ : ∀ p ∈ M, |(b p).re| ≤ β) (hρ0 : ∀ p ∈ M, 0 ≤ ρ p)
    (hρP : ∀ p ∈ M, ρ p ≤ P) (hL0 : 0 ≤ L) (hL : K < L * δ)
    (hloc : ∀ p ∈ interior M, ∃ e : OpenPartialHomeomorph Y ℂ, p ∈ e.source ∧
      ∃ U : Set ℂ, IsOpen U ∧ e p ∈ U ∧ U ⊆ e.target ∧ ∃ B : ℂ → ℂ, DifferentiableOn ℂ B U ∧
        ∃ m h ρ' : ℂ → ℝ, ContDiffOn ℝ 2 m U ∧ ContDiffOn ℝ 2 h U ∧ ContDiffOn ℝ 2 ρ' U ∧
          (∀ z ∈ U, Δ h z = 0) ∧ (∀ z ∈ U, -K ≤ Δ m z) ∧ (∀ z ∈ U, δ ≤ Δ ρ' z) ∧
          ∀ z ∈ U, Φ (e.symm z) * Real.exp (-(b (e.symm z)).re + L * ρ (e.symm z)) =
            ‖B z‖ * Real.exp (m z - τ * h z + L * ρ' z))
    {S : ℝ} (hS : ∀ q ∈ frontier M, Φ q ≤ S) :
    ∀ p ∈ M, Φ p ≤ Real.exp (2 * β + L * P) * S := by
  set Ψ : Y → ℝ := fun p => Φ p * Real.exp (-(b p).re + L * ρ p)
  have hΨc : ContinuousOn Ψ M :=
    hΦc.mul (((Complex.continuous_re.comp_continuousOn hbc).neg.add
      (continuousOn_const.mul hρc)).rexp)
  have hΨ0 : ∀ p, 0 ≤ Ψ p := fun p => mul_nonneg (hΦ0 p) (Real.exp_pos _).le
  have hmax := exists_frontier_ge_of_chart_exp_strictSubharmonic hM hMne hfr hΨc hΨ0
    (by
      intro p hp hpos
      obtain ⟨e, hpe, U, hU, hpU, hUt, B, hB, m, h, ρ', hm, hh, hρ', hΔh, hΔm, hΔρ, hΨ⟩ :=
        hloc p hp
      have hBp : B (e p) ≠ 0 := by
        intro h0
        have := hΨ (e p) hpU
        rw [e.left_inv hpe, h0, norm_zero, zero_mul] at this
        exact hpos.ne' this
      set U' := U ∩ {z | B z ≠ 0}
      have hU' : IsOpen U' :=
        hB.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
      have hBU' : DifferentiableOn ℂ B U' := hB.mono inter_subset_left
      obtain ⟨hu2, hΔu⟩ := laplacian_weightedLogNorm_pos (τ := τ) hU' hBU' (fun z hz => hz.2)
        (hm.mono inter_subset_left) (hh.mono inter_subset_left) (hρ'.mono inter_subset_left)
        (fun z hz => hΔh z hz.1) (fun z hz => hΔm z hz.1) (fun z hz => hΔρ z hz.1) hL0 hL
      refine ⟨e, hpe, U', hU', ⟨hpU, hBp⟩, inter_subset_left.trans hUt, _, hu2, hΔu,
        fun z hz => ?_⟩
      simp only [Ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hΨ z hz.1]
      conv_lhs => rw [← Real.exp_log (norm_pos_iff.2 hz.2)]
      rw [← Real.exp_add]
      congr 1
      ring)
  intro p hp
  obtain ⟨q, hq, hpq⟩ := hmax p hp
  have hqM : q ∈ M := hM.isClosed.frontier_subset hq
  have hlow : Real.exp (-β) ≤ Real.exp (-(b p).re + L * ρ p) := by
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hβ p hp)).2
    have : 0 ≤ L * ρ p := mul_nonneg hL0 (hρ0 p hp)
    linarith
  have hup : Real.exp (-(b q).re + L * ρ q) ≤ Real.exp (β + L * P) := by
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 (hβ q hqM)).1
    have : L * ρ q ≤ L * P := mul_le_mul_of_nonneg_left (hρP q hqM) hL0
    linarith
  have hS0 : Φ q ≤ S := hS q hq
  have h1 : Φ p * Real.exp (-β) ≤ Φ q * Real.exp (β + L * P) :=
    calc Φ p * Real.exp (-β) ≤ Ψ p := mul_le_mul_of_nonneg_left hlow (hΦ0 p)
      _ ≤ Ψ q := hpq
      _ ≤ Φ q * Real.exp (β + L * P) := mul_le_mul_of_nonneg_left hup (hΦ0 q)
  have h2 : Φ p ≤ Φ q * Real.exp (β + L * P) * Real.exp β := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos β).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  calc Φ p ≤ Φ q * Real.exp (β + L * P) * Real.exp β := h2
    _ = Φ q * Real.exp (2 * β + L * P) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ S * Real.exp (2 * β + L * P) :=
      mul_le_mul_of_nonneg_right hS0 (Real.exp_pos _).le
    _ = Real.exp (2 * β + L * P) * S := mul_comm _ _

/-- **Lemma 7, complex solutions.** If the bound holds with constant `C` for the real and the
imaginary part (`Φ₁, Φ₂`, e.g. `e^{-τh}|s d(Re v)|_g` and `e^{-τh}|s d(Im v)|_g`), and
`Φ ≤ Φ₁ + Φ₂`, `Φ₁, Φ₂ ≤ Φ` pointwise, then it holds for `Φ` with constant `2 C`. -/
theorem weighted_gradient_bound_complex {Y : Type*} [TopologicalSpace Y] {M : Set Y}
    {Φ Φ₁ Φ₂ : Y → ℝ} {C : ℝ}
    (h₁ : ∀ S, (∀ q ∈ frontier M, Φ₁ q ≤ S) → ∀ p ∈ M, Φ₁ p ≤ C * S)
    (h₂ : ∀ S, (∀ q ∈ frontier M, Φ₂ q ≤ S) → ∀ p ∈ M, Φ₂ p ≤ C * S)
    (hsum : ∀ p, Φ p ≤ Φ₁ p + Φ₂ p) (hle₁ : ∀ p, Φ₁ p ≤ Φ p) (hle₂ : ∀ p, Φ₂ p ≤ Φ p)
    {S : ℝ} (hS : ∀ q ∈ frontier M, Φ q ≤ S) :
    ∀ p ∈ M, Φ p ≤ (2 * C) * S := by
  intro p hp
  have a := h₁ S (fun q hq => (hle₁ q).trans (hS q hq)) p hp
  have b := h₂ S (fun q hq => (hle₂ q).trans (hS q hq)) p hp
  linarith [hsum p]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_frontier_ge_of_chart_exp_strictSubharmonic
#print axioms PLaplaceGenus.laplacian_weightedLogNorm_pos
#print axioms PLaplaceGenus.weighted_gradient_bound_of_local
#print axioms PLaplaceGenus.weighted_gradient_bound_complex
