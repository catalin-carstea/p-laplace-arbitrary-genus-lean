import HolomorphicInterpolationDipole
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic functions with a single simple zero; separation and local coordinates

On a connected Riemann surface `Y`, let `K` be compact with `Kᶜ` nonempty, covered by the chart
family `F`, and let `Ω ⊆ interior K` be open and preconnected.

* `HolChartFamily.principal_trans` : principal divisors `p - q` and `q - q'` give `p - q'`
  (the pole at `q` cancels the zero; removable singularity through `dslope`).
* `HolChartFamily.principal_of_isPreconnected` : every divisor `p - q`, `p ≠ q` in `Ω`, is
  principal on `Ω` (dipoles in small chart balls, and an open-closed argument).
* `HolChartFamily.exists_holomorphic_simpleZero` : **for `X ⊆ Ω` with `Ω \ X` nonempty and
  `p ∈ X`, there is a function holomorphic on an open `V` with `X ⊆ V ⊆ Ω`, with a simple zero
  at `p` and no other zero on `V`.**
* `HolChartFamily.exists_holomorphic_separating` (Lemma 4 (a), separation) and
  `HolChartFamily.exists_holomorphic_localCoordinate` (Lemma 4 (b), local coordinates).
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

/-! ### Calculus of `HolAt` and `SimpleZero` -/

theorem HolAt.inv {f : Y → ℂ} {y : Y} (hf : F.HolAt f y) (hy : f y ≠ 0) :
    F.HolAt (fun x => (f x)⁻¹) y := fun j hj => by
  have h := (hf j hj).inv (by simpa [(F.chart j).left_inv hj] using hy)
  exact h

theorem SimpleZero.congr {f g : Y → ℂ} {y : Y} (hf : F.SimpleZero f y) (h : f =ᶠ[𝓝 y] g) :
    F.SimpleZero g y := by
  refine ⟨h.eq_of_nhds ▸ hf.1, fun j hj => ?_⟩
  have hc : ContinuousAt (F.chart j).symm (F.chart j y) :=
    (F.chart j).continuousAt_symm ((F.chart j).map_source hj)
  have h' : f =ᶠ[𝓝 ((F.chart j).symm (F.chart j y))] g := by
    rw [(F.chart j).left_inv hj]; exact h
  have hev : f ∘ (F.chart j).symm =ᶠ[𝓝 (F.chart j y)] g ∘ (F.chart j).symm := hc.eventually h'
  rw [← hev.deriv_eq]
  exact hf.2 j hj

theorem SimpleZero.mul {f g : Y → ℂ} {y : Y} (hf : F.SimpleZero f y) (hfh : F.HolAt f y)
    (hg : F.HolAt g y) (hgy : g y ≠ 0) : F.SimpleZero (fun x => f x * g x) y := by
  refine ⟨by simp [hf.1], fun j hj => ?_⟩
  have h := ((hfh j hj).hasDerivAt.mul (hg j hj).hasDerivAt).deriv
  have hfy : (f ∘ (F.chart j).symm) (F.chart j y) = 0 := by
    simp [(F.chart j).left_inv hj, hf.1]
  have hgy' : (g ∘ (F.chart j).symm) (F.chart j y) ≠ 0 := by
    simpa [(F.chart j).left_inv hj] using hgy
  change deriv ((f ∘ (F.chart j).symm) * (g ∘ (F.chart j).symm)) _ ≠ 0
  rw [h, hfy, zero_mul, add_zero]
  exact mul_ne_zero (hf.2 j hj) hgy'

/-- Holomorphy of `f` at points of an open set `O ⊆ Y` gives complex differentiability of the
chart reading on the corresponding open subset of the chart target. -/
theorem differentiableOn_comp_symm {f : Y → ℂ} {O : Set Y} (hf : ∀ y ∈ O, F.HolAt f y) (k : ι) :
    DifferentiableOn ℂ (f ∘ (F.chart k).symm) ((F.chart k).target ∩ (F.chart k).symm ⁻¹' O) := by
  intro w hw
  have hs : (F.chart k).symm w ∈ (F.chart k).source := (F.chart k).map_target hw.1
  have h := hf _ hw.2 k hs
  rw [(F.chart k).right_inv hw.1] at h
  exact h.differentiableWithinAt

/-! ### Transitivity -/

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [T2Space Y]

/-- **Transitivity of principal divisors**: `p - q` and `q - q'` principal give `p - q'`. -/
theorem principal_trans {Ω : Set Y} (hΩ : IsOpen Ω)
    (hcov : ∀ y ∈ Ω, ∃ j, y ∈ (F.chart j).source) {p q q' : Y} (hp : p ∈ Ω) (hq : q ∈ Ω)
    (hpq' : p ≠ q') (h1 : F.Principal Ω p q) (h2 : F.Principal Ω q q') :
    F.Principal Ω p q' := by
  classical
  obtain ⟨G, Ginv, N, hN, hqN, hNΩ, hpN, hG, hG0, hGp, hGi, hGiq, hGG⟩ := h1
  obtain ⟨D, Dinv, N', hN', hq'N', hN'Ω, hqN', hD, hD0, hDq, hDi, hDiq', hDD⟩ := h2
  have hpq : p ≠ q := fun h => hpN (h ▸ hqN)
  have hqq' : q ≠ q' := fun h => hqN' (h ▸ hq'N')
  have hq' : q' ∈ Ω := hN'Ω hq'N'
  obtain ⟨k, hk⟩ := hcov q hq
  set z0 := F.chart k q with hz0
  have hz0T : z0 ∈ (F.chart k).target := (F.chart k).map_source hk
  have hsz0 : (F.chart k).symm z0 = q := (F.chart k).left_inv hk
  set f1 := D ∘ (F.chart k).symm with hf1
  set f2 := Ginv ∘ (F.chart k).symm with hf2
  -- neighbourhoods in the chart
  set s : Set ℂ := (F.chart k).target ∩ (F.chart k).symm ⁻¹' ((Ω \ {q'}) ∩ N) with hs
  have hsO : IsOpen s :=
    (F.chart k).continuousOn_symm.isOpen_inter_preimage (F.chart k).open_target
      ((hΩ.sdiff isClosed_singleton).inter hN)
  have hz0s : z0 ∈ s := ⟨hz0T, by rw [mem_preimage, hsz0]; exact ⟨⟨hq, hqq'⟩, hqN⟩⟩
  have hsn : s ∈ 𝓝 z0 := hsO.mem_nhds hz0s
  have hf1d : DifferentiableOn ℂ f1 s :=
    (differentiableOn_comp_symm (O := (Ω \ {q'}) ∩ N)
      (fun y hy => hD y hy.1.1 hy.1.2) k)
  have hf2d : DifferentiableOn ℂ f2 s :=
    (differentiableOn_comp_symm (O := (Ω \ {q'}) ∩ N) (fun y hy => hGi y hy.2) k)
  have hd1 : DifferentiableOn ℂ (dslope f1 z0) s := (Complex.differentiableOn_dslope hsn).2 hf1d
  have hd2 : DifferentiableOn ℂ (dslope f2 z0) s := (Complex.differentiableOn_dslope hsn).2 hf2d
  have hf10 : f1 z0 = 0 := by simp [hf1, hsz0, hDq.1]
  have hf20 : f2 z0 = 0 := by simp [hf2, hsz0, hGiq.1]
  have hd1z : dslope f1 z0 z0 ≠ 0 := by
    rw [dslope_same]; have := hDq.2 k hk; rwa [← hz0] at this
  have hd2z : dslope f2 z0 z0 ≠ 0 := by
    rw [dslope_same]; have := hGiq.2 k hk; rwa [← hz0] at this
  set c : ℂ := dslope f1 z0 z0 / dslope f2 z0 z0 with hc
  set G' : Y → ℂ := Function.update (fun y => G y * D y) q c with hG'
  set Ginv' : Y → ℂ := fun y => Dinv y * (G y)⁻¹ with hGinv'
  set N'' : Set Y := N' ∩ {p}ᶜ with hN''
  have hG'ne : ∀ y, y ≠ q → G' y = G y * D y := fun y hy => by
    simp [hG', Function.update_of_ne hy]
  have hG'ev : ∀ y, y ≠ q → G' =ᶠ[𝓝 y] fun y => G y * D y := fun y hy =>
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hy) fun x hx => hG'ne x hx
  have hGnz : ∀ y ∈ Ω, y ≠ p → y ≠ q → G y ≠ 0 := hG0
  refine ⟨G', Ginv', N'', hN'.inter isOpen_compl_singleton, ⟨hq'N', hpq'.symm⟩,
    fun y hy => hN'Ω hy.1, fun h => h.2 rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- holomorphy off `q'`
    intro y hy hyq'
    by_cases hyq : y = q
    · subst hyq
      refine F.holAt_of_chart hk ?_
      rw [← hz0]
      have hev : G' ∘ (F.chart k).symm =ᶠ[𝓝 z0] fun w => dslope f1 z0 w / dslope f2 z0 w := by
        filter_upwards [hsn] with w hw
        by_cases hw0 : w = z0
        · subst hw0
          simp [hsz0, hG', hc]
        · have hsw : (F.chart k).symm w ≠ y := by
            intro h
            apply hw0
            rw [← (F.chart k).right_inv hw.1, h]
          have hwN : (F.chart k).symm w ∈ N := hw.2.2
          have hGG' := hGG _ hwN hsw
          have e1 := sub_smul_dslope f1 z0 w
          have e2 := sub_smul_dslope f2 z0 w
          rw [hf10, sub_zero, smul_eq_mul] at e1
          rw [hf20, sub_zero, smul_eq_mul] at e2
          have hw0' : w - z0 ≠ 0 := sub_ne_zero.2 hw0
          simp only [Function.comp_apply, hG'ne _ hsw]
          have hf2w : f2 w ≠ 0 := by
            intro h0
            rw [hf2, Function.comp_apply] at h0
            rw [h0, mul_zero] at hGG'
            exact zero_ne_one hGG'
          have hds2 : dslope f2 z0 w ≠ 0 := by
            intro h0; rw [h0, mul_zero] at e2; exact hf2w e2.symm
          rw [eq_div_iff hds2]
          have : G ((F.chart k).symm w) = (f2 w)⁻¹ := by
            exact eq_inv_of_mul_eq_one_left hGG'
          rw [this, show D ((F.chart k).symm w) = f1 w from rfl, ← e1, ← e2]
          field_simp
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      exact ((hd1.differentiableAt hsn).div (hd2.differentiableAt hsn) hd2z)
    · exact HolAt.congr F (HolAt.mul F (hG y hy hyq) (hD y hy hyq')) (hG'ev y hyq).symm
  · -- nonvanishing
    intro y hy hyp hyq'
    by_cases hyq : y = q
    · subst hyq
      simp only [hG', Function.update_self]
      exact div_ne_zero hd1z hd2z
    · rw [hG'ne y hyq]
      exact mul_ne_zero (hG0 y hy hyp hyq) (hD0 y hy hyq hyq')
  · -- the simple zero at `p`
    refine SimpleZero.congr ?_ (hG'ev p hpq).symm
    exact hGp.mul (hG p hp hpq) (hD p hp hpq') (hD0 p hp hpq hpq')
  · -- holomorphy of the new local inverse
    intro y hy
    have hyq : y ≠ q := fun h => hqN' (h ▸ hy.1)
    have hyΩ : y ∈ Ω := hN'Ω hy.1
    exact HolAt.mul F (hDi y hy.1) ((hG y hyΩ hyq).inv (hG0 y hyΩ hy.2 hyq))
  · -- its simple zero at `q'`
    have hGq' : G q' ≠ 0 := hG0 q' hq' (Ne.symm hpq') (Ne.symm hqq')
    exact hDiq'.mul (hDi q' hq'N') ((hG q' hq' (Ne.symm hqq')).inv hGq') (inv_ne_zero hGq')
  · intro y hy hyq'
    have hyq : y ≠ q := fun h => hqN' (h ▸ hy.1)
    have hyΩ : y ∈ Ω := hN'Ω hy.1
    have hGy := hG0 y hyΩ hy.2 hyq
    rw [hG'ne y hyq]
    simp only [hGinv']
    have := hDD y hy.1 hyq'
    field_simp
    linear_combination this

/-! ### Principal divisors on a connected open set -/

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι]

omit [IsManifold 𝓘(ℂ, ℂ) 1 Y] in
/-- Points of a small chart ball are pairwise linked by dipoles. -/
theorem exists_nhds_principal {K Ω : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) {O : Set Y} (hO : IsOpen O)
    (hOΩ : O ⊆ Ω) {y : Y} (hy : y ∈ O) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ O ∧
      ∀ y₁ ∈ V, ∀ y₂ ∈ V, y₁ ≠ y₂ → F.Principal Ω y₁ y₂ := by
  obtain ⟨k, hk⟩ := F.exists_source_of_mem hF (interior_subset (hΩK (hOΩ hy)))
  set W : Set ℂ := (F.chart k).target ∩ (F.chart k).symm ⁻¹' O with hW
  have hWo : IsOpen W :=
    (F.chart k).continuousOn_symm.isOpen_inter_preimage (F.chart k).open_target hO
  have hzW : F.chart k y ∈ W :=
    ⟨(F.chart k).map_source hk, by rw [mem_preimage, (F.chart k).left_inv hk]; exact hy⟩
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hWo _ hzW
  set B := Metric.ball (F.chart k y) r
  have hBT : B ⊆ (F.chart k).target := fun z hz => (hrW hz).1
  refine ⟨(F.chart k).symm '' B, ?_, ⟨F.chart k y, Metric.mem_ball_self hr,
    (F.chart k).left_inv hk⟩, ?_, ?_⟩
  · have h := (F.chart k).symm.isOpen_image_source_inter (Metric.isOpen_ball (x := F.chart k y)
      (ε := r))
    have he : (F.chart k).symm.source ∩ B = B := inter_eq_right.2 hBT
    rwa [he] at h
  · rintro _ ⟨z, hz, rfl⟩; exact (hrW hz).2
  · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne
    have hz : z₁ ≠ z₂ := fun h => hne (h ▸ rfl)
    exact principal_dipole hK hKc hF hΩ hΩK hz
      (((convex_ball _ _).segment_subset hz₁ hz₂).trans hBT) (hOΩ (hrW hz₁).2)
      (hOΩ (hrW hz₂).2)

/-- **Every divisor `p - q` with `p ≠ q` in a preconnected open `Ω ⊆ interior K` is principal
on `Ω`.** -/
theorem principal_of_isPreconnected {K Ω : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    {p : Y} (hp : p ∈ Ω) : ∀ q ∈ Ω, q ≠ p → F.Principal Ω p q := by
  have hcov : ∀ y ∈ Ω, ∃ j, y ∈ (F.chart j).source := fun y hy =>
    F.exists_source_of_mem hF (interior_subset (hΩK hy))
  set A : Set Y := {q | q ∈ Ω ∧ (q = p ∨ F.Principal Ω p q)} with hA
  have hOp : IsOpen (Ω \ {p}) := hΩ.sdiff isClosed_singleton
  have hin : ∀ y ∈ A, y ∈ interior A := by
    rintro y ⟨hyΩ, hy⟩
    rcases hy with rfl | hy
    · obtain ⟨V, hV, hyV, hVO, hVp⟩ :=
        exists_nhds_principal hK hKc hF hΩ hΩK hΩ subset_rfl hyΩ
      refine mem_interior.2 ⟨V, fun y' hy' => ⟨hVO hy', ?_⟩, hV, hyV⟩
      by_cases h : y' = y
      · exact Or.inl h
      · exact Or.inr (hVp y hyV y' hy' (Ne.symm h))
    · have hyp : y ≠ p := fun h => by
        obtain ⟨-, -, N, -, hqN, -, hpN, -⟩ := hy
        exact hpN (h ▸ hqN)
      obtain ⟨V, hV, hyV, hVO, hVp⟩ :=
        exists_nhds_principal hK hKc hF hΩ hΩK hOp sdiff_subset ⟨hyΩ, hyp⟩
      refine mem_interior.2 ⟨V, fun y' hy' => ⟨(hVO hy').1, ?_⟩, hV, hyV⟩
      by_cases h : y' = y
      · exact Or.inr (h ▸ hy)
      · exact Or.inr (principal_trans hΩ hcov hp hyΩ (fun e => (hVO hy').2 e.symm) hy
          (hVp y hyV y' hy' (Ne.symm h)))
  have hout : ∀ y ∈ Ω, y ∉ A → y ∈ interior (Ω \ A) := by
    intro y hyΩ hyA
    have hyp : y ≠ p := fun h => hyA ⟨hyΩ, Or.inl h⟩
    obtain ⟨V, hV, hyV, hVO, hVp⟩ :=
      exists_nhds_principal hK hKc hF hΩ hΩK hOp sdiff_subset ⟨hyΩ, hyp⟩
    refine mem_interior.2 ⟨V, fun y' hy' => ⟨(hVO hy').1, fun hy'A => hyA ⟨hyΩ, ?_⟩⟩, hV, hyV⟩
    rcases hy'A.2 with h | h
    · exact absurd h (hVO hy').2
    · have hne : y' ≠ y := fun e => hyA (e ▸ hy'A)
      exact Or.inr (principal_trans hΩ hcov hp hy'A.1 (Ne.symm hyp) h
        (hVp y' hy' y hyV hne))
  have hsub : Ω ⊆ interior A := by
    refine hΩc.subset_left_of_subset_union (v := interior (Ω \ A)) isOpen_interior
      isOpen_interior ?_ ?_ ?_
    · refine Set.disjoint_left.2 fun y h1 h2 => ?_
      exact (interior_subset h2).2 (interior_subset h1)
    · intro y hy
      by_cases hyA : y ∈ A
      · exact Or.inl (hin y hyA)
      · exact Or.inr (hout y hy hyA)
    · exact ⟨p, hp, hin p ⟨hp, Or.inl rfl⟩⟩
  intro q hq hqp
  rcases (interior_subset (hsub hq)).2 with h | h
  · exact absurd h hqp
  · exact h

/-- **A holomorphic function with a single simple zero.** For `X ⊆ Ω` with `Ω \ X` nonempty
and `p ∈ X`, there is `G` holomorphic on an open `V` with `X ⊆ V ⊆ Ω`, with a simple zero at
`p` and no other zero on `V`. -/
theorem exists_holomorphic_simpleZero {K Ω X : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    (hXΩ : X ⊆ Ω) (hX : (Ω \ X).Nonempty) {p : Y} (hp : p ∈ X) :
    ∃ (G : Y → ℂ) (V : Set Y), IsOpen V ∧ X ⊆ V ∧ V ⊆ Ω ∧ (∀ y ∈ V, F.HolAt G y) ∧
      F.SimpleZero G p ∧ ∀ y ∈ V, y ≠ p → G y ≠ 0 := by
  obtain ⟨q, hqΩ, hqX⟩ := hX
  have hqp : q ≠ p := fun h => hqX (h ▸ hp)
  obtain ⟨G, -, -, -, -, -, -, hG, hG0, hGp, -⟩ :=
    principal_of_isPreconnected hK hKc hF hΩ hΩK hΩc (hXΩ hp) q hqΩ hqp
  refine ⟨G, Ω \ {q}, hΩ.sdiff isClosed_singleton, fun y hy => ⟨hXΩ hy, fun h => hqX (h ▸ hy)⟩,
    sdiff_subset, fun y hy => hG y hy.1 hy.2, hGp, fun y hy hyp => hG0 y hy.1 hyp hy.2⟩

/-- **Lemma 4 (a), separation of points.** -/
theorem exists_holomorphic_separating {K Ω X : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    (hXΩ : X ⊆ Ω) (hX : (Ω \ X).Nonempty) {p p' : Y} (hp : p ∈ X) (hp' : p' ∈ X)
    (hpp' : p ≠ p') :
    ∃ (G : Y → ℂ) (V : Set Y), IsOpen V ∧ X ⊆ V ∧ V ⊆ Ω ∧ (∀ y ∈ V, F.HolAt G y) ∧
      G p ≠ G p' := by
  obtain ⟨G, V, hV, hXV, hVΩ, hG, hGp, hG0⟩ :=
    exists_holomorphic_simpleZero hK hKc hF hΩ hΩK hΩc hXΩ hX hp
  refine ⟨G, V, hV, hXV, hVΩ, hG, ?_⟩
  rw [hGp.1]
  exact (hG0 p' (hXV hp') (Ne.symm hpp')).symm

/-- **Lemma 4 (b), local coordinates**: at every `p ∈ X` some function holomorphic near `X`
has nonzero derivative at `p` in every chart of the family containing `p` (and vanishes
there). -/
theorem exists_holomorphic_localCoordinate {K Ω X : Set Y} (hK : IsCompact K)
    (hKc : (Kᶜ).Nonempty) (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K)
    (hΩc : IsPreconnected Ω) (hXΩ : X ⊆ Ω) (hX : (Ω \ X).Nonempty) {p : Y} (hp : p ∈ X) :
    ∃ (G : Y → ℂ) (V : Set Y), IsOpen V ∧ X ⊆ V ∧ V ⊆ Ω ∧ (∀ y ∈ V, F.HolAt G y) ∧
      G p = 0 ∧ ∀ j, p ∈ (F.chart j).source → deriv (G ∘ (F.chart j).symm) (F.chart j p) ≠ 0 := by
  obtain ⟨G, V, hV, hXV, hVΩ, hG, hGp, -⟩ :=
    exists_holomorphic_simpleZero hK hKc hF hΩ hΩK hΩc hXΩ hX hp
  exact ⟨G, V, hV, hXV, hVΩ, hG, hGp.1, hGp.2⟩

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.principal_trans
#print axioms PLaplaceGenus.HolChartFamily.principal_of_isPreconnected
#print axioms PLaplaceGenus.HolChartFamily.exists_holomorphic_simpleZero
#print axioms PLaplaceGenus.HolChartFamily.exists_holomorphic_separating
#print axioms PLaplaceGenus.HolChartFamily.exists_holomorphic_localCoordinate
