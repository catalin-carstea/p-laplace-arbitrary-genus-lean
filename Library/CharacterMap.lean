import HolomorphicInterpolation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Characters of the algebra of holomorphic germs near a compact set

Lemma "From traces to the boundary-fixing map", first paragraph. On a connected Riemann surface
`Y` with a finite chart family `F` covering the compact `K` (`Kᶜ` nonempty), let
`Ω ⊆ interior K` be open and preconnected and `M ⊆ Ω` compact and preconnected with `Ω \ M`
nonempty.

* `HolChartFamily.germAlgebra F M` : the `ℂ`-subalgebra of `M → ℂ` of restrictions to `M` of
  functions holomorphic (in every chart of the family) on some open neighbourhood of `M`.
* `HolChartFamily.germAlgebra_character_eq_eval` : **every unital `ℂ`-algebra homomorphism
  `germAlgebra F M → ℂ` is evaluation at a unique point of `M`.**
* `HolChartFamily.isClosedEmbedding_germEval` : the evaluation map
  `M → (germAlgebra F M → ℂ)` is a closed embedding (a homeomorphism onto its image).

Proof of the main result: if every germ is constant on `M` with value given by the character,
any point works. Otherwise `b = f - χ f` is not identically zero near any point of the connected
component of its domain containing `M` (identity theorem by an open-closed argument), so its
zeros on the compact `M` lie in a finite set. A finite induction divides `b` at a zero `p` by
`G_p ^ n`, where `G_p` has a single simple zero at `p` (Lemma 4) and `n` is the order of `b`
there; multiplicativity of `χ` forces either `χ G_p = 0`, whence `χ` is evaluation at `p`
(again by division by `G_p`), or `χ` of the quotient is `0`, which has fewer zeros. With no
zeros left the function is invertible in the algebra, contradicting `χ = 0` on it.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

/-! ### Calculus of `HolAt` -/

theorem HolAt.add {f g : Y → ℂ} {y : Y} (hf : F.HolAt f y) (hg : F.HolAt g y) :
    F.HolAt (fun x => f x + g x) y := fun j hj => (hf j hj).add (hg j hj)

theorem HolAt.sub {f g : Y → ℂ} {y : Y} (hf : F.HolAt f y) (hg : F.HolAt g y) :
    F.HolAt (fun x => f x - g x) y := fun j hj => (hf j hj).sub (hg j hj)

theorem holAt_const (c : ℂ) (y : Y) : F.HolAt (fun _ => c) y := fun _ _ =>
  differentiableAt_const c

theorem HolAt.pow {f : Y → ℂ} {y : Y} (hf : F.HolAt f y) (n : ℕ) :
    F.HolAt (fun x => f x ^ n) y := fun j hj => (hf j hj).pow n

theorem HolAt.continuousAt {f : Y → ℂ} {y : Y} (hf : F.HolAt f y) {j : ι}
    (hj : y ∈ (F.chart j).source) : ContinuousAt f y := by
  have h1 : ContinuousAt (f ∘ (F.chart j).symm) (F.chart j y) := (hf j hj).continuousAt
  have h3 : ContinuousAt ((f ∘ (F.chart j).symm) ∘ F.chart j) y :=
    h1.comp ((F.chart j).continuousAt hj)
  refine h3.congr ?_
  filter_upwards [(F.chart j).open_source.mem_nhds hj] with x hx
  simp [(F.chart j).left_inv hx]

/-! ### The algebra of germs near `M` -/

/-- Restrictions to `M` of functions holomorphic on some open neighbourhood of `M`. -/
def germAlgebra (F : HolChartFamily Y ι) (M : Set Y) : Subalgebra ℂ (M → ℂ) where
  carrier := {u | ∃ (f : Y → ℂ) (V : Set Y), IsOpen V ∧ M ⊆ V ∧ (∀ y ∈ V, F.HolAt f y) ∧
    ∀ x : M, u x = f x}
  mul_mem' := by
    rintro u v ⟨f, V, hV, hMV, hf, hu⟩ ⟨g, W, hW, hMW, hg, hv⟩
    exact ⟨fun y => f y * g y, V ∩ W, hV.inter hW, subset_inter hMV hMW,
      fun y hy => HolAt.mul _ (hf y hy.1) (hg y hy.2), fun x => by simp [hu x, hv x]⟩
  add_mem' := by
    rintro u v ⟨f, V, hV, hMV, hf, hu⟩ ⟨g, W, hW, hMW, hg, hv⟩
    exact ⟨fun y => f y + g y, V ∩ W, hV.inter hW, subset_inter hMV hMW,
      fun y hy => (hf y hy.1).add (hg y hy.2), fun x => by simp [hu x, hv x]⟩
  algebraMap_mem' := by
    intro c
    exact ⟨fun _ => c, univ, isOpen_univ, subset_univ _, fun y _ => holAt_const c y,
      fun x => rfl⟩

/-- The element of `germAlgebra F M` given by a function holomorphic near `M`. -/
def germ {M : Set Y} (f : Y → ℂ) {V : Set Y} (hV : IsOpen V) (hMV : M ⊆ V)
    (hf : ∀ y ∈ V, F.HolAt f y) : F.germAlgebra M :=
  ⟨fun x => f x, f, V, hV, hMV, hf, fun _ => rfl⟩

@[simp] theorem coe_germ {M : Set Y} (f : Y → ℂ) {V : Set Y} (hV : IsOpen V) (hMV : M ⊆ V)
    (hf : ∀ y ∈ V, F.HolAt f y) (x : M) : (germ f hV hMV hf : M → ℂ) x = f x := rfl

/-! ### Local factorizations in a chart -/

/-- A function holomorphic near `p` and vanishing at `p` is `(z - z₀) · om` in a chart, with `om`
differentiable at `z₀` and `om z₀` the derivative. -/
theorem exists_dslope_factor {w : Y → ℂ} {V : Set Y} (hV : IsOpen V)
    (hw : ∀ y ∈ V, F.HolAt w y) {p : Y} (hpV : p ∈ V) {j : ι} (hj : p ∈ (F.chart j).source)
    (hwp : w p = 0) :
    ∃ om : ℂ → ℂ, DifferentiableAt ℂ om (F.chart j p) ∧
      om (F.chart j p) = deriv (w ∘ (F.chart j).symm) (F.chart j p) ∧
      ∀ z, w ((F.chart j).symm z) = (z - F.chart j p) * om z := by
  set z0 := F.chart j p
  have hN : IsOpen ((F.chart j).target ∩ (F.chart j).symm ⁻¹' V) :=
    (F.chart j).continuousOn_symm.isOpen_inter_preimage (F.chart j).open_target hV
  have hz0 : z0 ∈ (F.chart j).target ∩ (F.chart j).symm ⁻¹' V :=
    ⟨(F.chart j).map_source hj, by rw [mem_preimage, (F.chart j).left_inv hj]; exact hpV⟩
  have hd := differentiableOn_comp_symm hw j
  refine ⟨dslope (w ∘ (F.chart j).symm) z0,
    ((differentiableOn_dslope (hN.mem_nhds hz0)).2 hd).differentiableAt (hN.mem_nhds hz0),
    dslope_same _ _, fun z => ?_⟩
  have h := sub_smul_dslope (w ∘ (F.chart j).symm) z0 z
  have hw0 : (w ∘ (F.chart j).symm) z0 = 0 := by
    simp [z0, (F.chart j).left_inv hj, hwp]
  rw [hw0, sub_zero, smul_eq_mul] at h
  exact h.symm

/-- The chart reading of a function holomorphic near `y` either vanishes near `y` or has no
zeros in a punctured neighbourhood of `y`. -/
theorem HolAt.eventually_eq_zero_or_eventually_ne_zero {b : Y → ℂ} {V : Set Y} (hV : IsOpen V)
    (hb : ∀ y ∈ V, F.HolAt b y) {y : Y} (hyV : y ∈ V) {j : ι} (hj : y ∈ (F.chart j).source) :
    (∀ᶠ x in 𝓝 y, b x = 0) ∨ ∀ᶠ x in 𝓝[≠] y, b x ≠ 0 := by
  set z0 := F.chart j y
  have hN : IsOpen ((F.chart j).target ∩ (F.chart j).symm ⁻¹' V) :=
    (F.chart j).continuousOn_symm.isOpen_inter_preimage (F.chart j).open_target hV
  have hz0 : z0 ∈ (F.chart j).target ∩ (F.chart j).symm ⁻¹' V :=
    ⟨(F.chart j).map_source hj, by rw [mem_preimage, (F.chart j).left_inv hj]; exact hyV⟩
  have han : AnalyticAt ℂ (b ∘ (F.chart j).symm) z0 :=
    (differentiableOn_comp_symm hb j).analyticAt (hN.mem_nhds hz0)
  have hc : ContinuousAt (F.chart j) y := (F.chart j).continuousAt hj
  have hsrc : (F.chart j).source ∈ 𝓝 y := (F.chart j).open_source.mem_nhds hj
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [hc.eventually h, hsrc] with x hx hxs
    simpa [(F.chart j).left_inv hxs] using hx
  · right
    rw [eventually_nhdsWithin_iff] at h ⊢
    filter_upwards [hc.eventually h, hsrc] with x hx hxs hxy
    have hne : F.chart j x ≠ z0 := fun e => hxy ((F.chart j).injOn hxs hj e)
    simpa [(F.chart j).left_inv hxs] using hx hne

/-- If `b` is not identically zero near any point, it is not identically zero near the
transported chart point. -/
theorem not_eventually_comp_symm {b : Y → ℂ} {y : Y} {j : ι} (hj : y ∈ (F.chart j).source)
    (hb : ¬ ∀ᶠ x in 𝓝 y, b x = 0) :
    ¬ ∀ᶠ z in 𝓝 (F.chart j y), (b ∘ (F.chart j).symm) z = 0 := by
  intro h
  apply hb
  filter_upwards [((F.chart j).continuousAt hj).eventually h,
    (F.chart j).open_source.mem_nhds hj] with x hx hxs
  simpa [(F.chart j).left_inv hxs] using hx

/-- **Identity theorem on a preconnected open set.** -/
theorem eventually_eq_zero_of_isPreconnected {b : Y → ℂ} {V : Set Y} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hcov : ∀ y ∈ V, ∃ j, y ∈ (F.chart j).source)
    (hb : ∀ y ∈ V, F.HolAt b y) {y₀ : Y} (hy₀ : y₀ ∈ V) (h₀ : ∀ᶠ x in 𝓝 y₀, b x = 0) :
    ∀ y ∈ V, ∀ᶠ x in 𝓝 y, b x = 0 := by
  set S : Set Y := {y | ∀ᶠ x in 𝓝 y, b x = 0}
  have hS : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hsub : V ⊆ S := by
    refine hVc.subset_left_of_subset_union (v := interior Sᶜ) hS isOpen_interior ?_ ?_
      ⟨y₀, hy₀, h₀⟩
    · exact Set.disjoint_left.2 fun y h1 h2 => (interior_subset h2) h1
    · intro y hy
      by_cases hyS : y ∈ S
      · exact Or.inl hyS
      · right
        obtain ⟨j, hj⟩ := hcov y hy
        rcases HolAt.eventually_eq_zero_or_eventually_ne_zero hV hb hy hj with h | h
        · exact absurd h hyS
        · rw [eventually_nhdsWithin_iff] at h
          rw [mem_interior_iff_mem_nhds]
          filter_upwards [h] with x hx hxS
          by_cases hxy : x = y
          · exact hyS (hxy ▸ hxS)
          · exact hx hxy hxS.self_of_nhds
  exact fun y hy => hsub hy

/-! ### Division with a removable singularity -/

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [T2Space Y]

/-- **Division.** If `G` vanishes on `V` at most at `p`, and near `p` in a chart
`w = G · h` with `h` differentiable at the chart point, then `w = G · q` on `V` with `q`
holomorphic on `V` and `q p` the chart value of `h`. -/
theorem exists_div_of_local_factor {w G : Y → ℂ} {V : Set Y} (hV : IsOpen V) {p : Y}
    (hpV : p ∈ V) (hw : ∀ y ∈ V, F.HolAt w y) (hG : ∀ y ∈ V, F.HolAt G y)
    (hG0 : ∀ y ∈ V, y ≠ p → G y ≠ 0) {j : ι} (hj : p ∈ (F.chart j).source) {h : ℂ → ℂ}
    (hh : DifferentiableAt ℂ h (F.chart j p))
    (hfac : ∀ᶠ z in 𝓝 (F.chart j p),
      w ((F.chart j).symm z) = G ((F.chart j).symm z) * h z) :
    ∃ q : Y → ℂ, (∀ y ∈ V, F.HolAt q y) ∧ (∀ y ∈ V, w y = G y * q y) ∧
      q p = h (F.chart j p) := by
  classical
  set z0 := F.chart j p with hz0def
  refine ⟨fun y => if y = p then h z0 else w y / G y, ?_, ?_, by simp⟩
  · intro y hy
    by_cases hyp : y = p
    · rw [hyp]
      refine F.holAt_of_chart hj (hh.congr_of_eventuallyEq ?_)
      have hT : (F.chart j).target ∈ 𝓝 z0 :=
        (F.chart j).open_target.mem_nhds ((F.chart j).map_source hj)
      have hVz : (F.chart j).symm ⁻¹' V ∈ 𝓝 z0 :=
        ((F.chart j).continuousAt_symm ((F.chart j).map_source hj)).preimage_mem_nhds
          (by rw [(F.chart j).left_inv hj]; exact hV.mem_nhds hpV)
      filter_upwards [hfac, hT, hVz] with z hz hzT hzV
      simp only [Function.comp_apply]
      by_cases hzp : (F.chart j).symm z = p
      · rw [ite_eq_left hzp]
        have : z = z0 := by rw [← (F.chart j).right_inv hzT, hzp]
        rw [this]
      · rw [ite_eq_right hzp, hz, mul_div_cancel_left₀ _ (hG0 _ hzV hzp)]
    · have hev : (fun x => w x * (G x)⁻¹) =ᶠ[𝓝 y]
          fun x => if x = p then h z0 else w x / G x := by
        filter_upwards [isOpen_ne.mem_nhds hyp] with x hx
        rw [ite_eq_right hx, div_eq_mul_inv]
      exact HolAt.congr _ (HolAt.mul _ (hw y hy) ((hG y hy).inv (hG0 y hy hyp))) hev
  · intro y hy
    by_cases hyp : y = p
    · dsimp only
      rw [ite_eq_left hyp, hyp]
      have h0 := hfac.self_of_nhds
      rwa [(F.chart j).left_inv hj] at h0
    · dsimp only
      rw [ite_eq_right hyp, mul_div_cancel₀ _ (hG0 y hy hyp)]

/-! ### Characters -/

section Characters

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι]
  {K Ω M : Set Y}

omit [IsManifold 𝓘(ℂ, ℂ) 1 Y] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [SigmaCompactSpace Y]
  [ConnectedSpace Y] [Fintype ι] in
/-- A function holomorphic near `M` without zeros on `M` is invertible in `germAlgebra F M`. -/
theorem exists_germ_inv (hcov : ∀ y ∈ Ω, ∃ j, y ∈ (F.chart j).source) {b : Y → ℂ}
    {V : Set Y} (hV : IsOpen V) (hMV : M ⊆ V) (hVΩ : V ⊆ Ω) (hb : ∀ y ∈ V, F.HolAt b y)
    (hb0 : ∀ y ∈ M, b y ≠ 0) :
    ∃ c : F.germAlgebra M, ∀ x : M, b x * (c : M → ℂ) x = 1 := by
  have hcont : ContinuousOn b V := fun y hy => by
    obtain ⟨j, hj⟩ := hcov y (hVΩ hy)
    exact ((hb y hy).continuousAt hj).continuousWithinAt
  have hV' : IsOpen (V ∩ b ⁻¹' {0}ᶜ) := hcont.isOpen_inter_preimage hV isOpen_compl_singleton
  refine ⟨germ (fun y => (b y)⁻¹) hV' (fun y hy => ⟨hMV hy, hb0 y hy⟩)
    (fun y hy => (hb y hy.1).inv hy.2), fun x => ?_⟩
  simp [hb0 x x.2]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι] in
/-- **A character killing `G_p` is evaluation at `p`.** -/
theorem character_eq_eval_of_simpleZero (hcov : ∀ y ∈ Ω, ∃ j, y ∈ (F.chart j).source)
    (χ : F.germAlgebra M →ₐ[ℂ] ℂ) {G : Y → ℂ} {VG : Set Y} (hVG : IsOpen VG) (hMVG : M ⊆ VG)
    (hVGΩ : VG ⊆ Ω) (hG : ∀ y ∈ VG, F.HolAt G y) {p : Y} (hpM : p ∈ M)
    (hGp : F.SimpleZero G p) (hG0 : ∀ y ∈ VG, y ≠ p → G y ≠ 0)
    (hχ : χ (germ G hVG hMVG hG) = 0) :
    ∀ u : F.germAlgebra M, χ u = (u : M → ℂ) ⟨p, hpM⟩ := by
  intro u
  obtain ⟨f, V, hV, hMV, hf, hu⟩ := u.2
  set V' := V ∩ VG
  have hV' : IsOpen V' := hV.inter hVG
  have hMV' : M ⊆ V' := subset_inter hMV hMVG
  have hpV' : p ∈ V' := hMV' hpM
  obtain ⟨j, hj⟩ := hcov p (hVGΩ (hMVG hpM))
  set w : Y → ℂ := fun y => f y - f p
  have hw : ∀ y ∈ V', F.HolAt w y := fun y hy => (hf y hy.1).sub (holAt_const _ y)
  obtain ⟨om, homd, -, home⟩ := exists_dslope_factor hV' hw hpV' hj (by simp [w])
  obtain ⟨γ, hγd, hγ0, hγe⟩ :=
    exists_dslope_factor hV' (fun y hy => hG y hy.2) hpV' hj hGp.1
  have hγne : γ (F.chart j p) ≠ 0 := by rw [hγ0]; exact hGp.2 j hj
  have hfac : ∀ᶠ z in 𝓝 (F.chart j p),
      w ((F.chart j).symm z) = G ((F.chart j).symm z) * (om z / γ z) := by
    filter_upwards [hγd.continuousAt.eventually_ne hγne] with z hz
    rw [home z, hγe z]
    field_simp
  obtain ⟨q, hq, hwq, -⟩ := exists_div_of_local_factor hV' hpV' hw (fun y hy => hG y hy.2)
    (fun y hy hyp => hG0 y hy.2 hyp) hj (homd.div hγd hγne) hfac
  have hrel : u - algebraMap ℂ _ ((u : M → ℂ) ⟨p, hpM⟩) =
      germ G hVG hMVG hG * germ q hV' hMV' hq := by
    apply Subtype.ext
    funext x
    have h1 := hwq x (hMV' x.2)
    simp only [w] at h1
    simp [hu x, hu ⟨p, hpM⟩, h1]
  have h2 := congrArg χ hrel
  rw [map_sub, AlgHom.commutes, map_mul, hχ, zero_mul] at h2
  simpa [sub_eq_zero] using h2

/-- **Finite induction on the zeros.** -/
theorem character_eq_eval_of_zeros_subset (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    (hMΩ : M ⊆ Ω) (hM : (Ω \ M).Nonempty) (χ : F.germAlgebra M →ₐ[ℂ] ℂ) :
    ∀ (S : Finset Y) (b : Y → ℂ) (V : Set Y) (u : F.germAlgebra M), IsOpen V → M ⊆ V →
      V ⊆ Ω → (∀ y ∈ V, F.HolAt b y) → (∀ y ∈ M, b y = 0 → y ∈ S) →
      (∀ y ∈ M, ¬ ∀ᶠ x in 𝓝 y, b x = 0) → (∀ x : M, (u : M → ℂ) x = b x) → χ u = 0 →
      ∃ p : M, ∀ v : F.germAlgebra M, χ v = (v : M → ℂ) p := by
  classical
  have hcov : ∀ y ∈ Ω, ∃ j, y ∈ (F.chart j).source := fun y hy =>
    F.exists_source_of_mem hF (interior_subset (hΩK hy))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro b V u hV hMV hVΩ hb hZ _ hu hχ
    obtain ⟨c, hc⟩ := exists_germ_inv hcov hV hMV hVΩ hb (fun y hy h0 => by
      simpa using hZ y hy h0)
    have h1 : u * c = 1 := Subtype.ext (funext fun x => by simp [hu x, hc x])
    have h2 := congrArg χ h1
    rw [map_mul, hχ, zero_mul, map_one] at h2
    exact absurd h2 zero_ne_one
  | insert p s hps ih =>
    intro b V u hV hMV hVΩ hb hZ hnz hu hχ
    by_cases hp : p ∈ M ∧ b p = 0
    · obtain ⟨hpM, hbp⟩ := hp
      obtain ⟨j, hj⟩ := hcov p (hVΩ (hMV hpM))
      obtain ⟨G, VG, hVG, hMVG, hVGΩ, hG, hGp, hG0⟩ :=
        exists_holomorphic_simpleZero hK hKc hF hΩ hΩK hΩc hMΩ hM hpM
      set z0 := F.chart j p
      set V' := V ∩ VG
      have hV' : IsOpen V' := hV.inter hVG
      have hMV' : M ⊆ V' := subset_inter hMV hMVG
      have hpV' : p ∈ V' := hMV' hpM
      -- the order of `b` at `p`
      have hN : IsOpen ((F.chart j).target ∩ (F.chart j).symm ⁻¹' V) :=
        (F.chart j).continuousOn_symm.isOpen_inter_preimage (F.chart j).open_target hV
      have hz0 : z0 ∈ (F.chart j).target ∩ (F.chart j).symm ⁻¹' V :=
        ⟨(F.chart j).map_source hj, by
          rw [mem_preimage, (F.chart j).left_inv hj]; exact hMV hpM⟩
      have han : AnalyticAt ℂ (b ∘ (F.chart j).symm) z0 :=
        (differentiableOn_comp_symm hb j).analyticAt (hN.mem_nhds hz0)
      obtain ⟨n, β, hβa, hβ0, hβe⟩ :=
        han.exists_eventuallyEq_pow_smul_ne_zero_iff.2 (not_eventually_comp_symm hj (hnz p hpM))
      obtain ⟨γ, hγd, hγ0, hγe⟩ :=
        exists_dslope_factor hV' (fun y hy => hG y hy.2) hpV' hj hGp.1
      have hγne : γ z0 ≠ 0 := by rw [hγ0]; exact hGp.2 j hj
      have hfac : ∀ᶠ z in 𝓝 z0,
          b ((F.chart j).symm z) = (fun y => G y ^ n) ((F.chart j).symm z) * (β z / γ z ^ n) := by
        filter_upwards [hβe, hγd.continuousAt.eventually_ne hγne] with z hz hz'
        simp only [Function.comp_apply, smul_eq_mul] at hz
        have e : F.chart j p = z0 := rfl
        show b ((F.chart j).symm z) = G ((F.chart j).symm z) ^ n * (β z / γ z ^ n)
        rw [hz, hγe z, e, mul_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hz')]
      obtain ⟨q, hq, hbq, hqp⟩ := exists_div_of_local_factor hV' hpV'
        (fun y hy => hb y hy.1) (fun y hy => (hG y hy.2).pow n)
        (fun y hy hyp => pow_ne_zero _ (hG0 y hy.2 hyp)) hj
        (hβa.differentiableAt.div (hγd.pow n) (pow_ne_zero _ hγne)) hfac
      have hqp0 : q p ≠ 0 := by
        rw [hqp]; exact div_ne_zero hβ0 (pow_ne_zero _ hγne)
      have hrel : u = germ G hVG hMVG hG ^ n * germ q hV' hMV' hq := by
        apply Subtype.ext
        funext x
        have h1 := hbq x (hMV' x.2)
        simp [hu x, h1]
      have h2 := congrArg χ hrel
      rw [hχ, map_mul, map_pow] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact ⟨⟨p, hpM⟩, character_eq_eval_of_simpleZero hcov χ hVG hMVG hVGΩ hG hpM hGp hG0
          (pow_eq_zero_iff'.1 h3).1⟩
      · refine ih q V' _ hV' hMV' (inter_subset_left.trans hVΩ) hq ?_ ?_ (fun _ => rfl) h3
        · intro y hy hqy
          have hby : b y = 0 := by rw [hbq y (hMV' hy), hqy, mul_zero]
          rcases Finset.mem_insert.1 (hZ y hy hby) with h | h
          · exact absurd (h ▸ hqy) hqp0
          · exact h
        · intro y hy hqy
          apply hnz y hy
          filter_upwards [hqy, hV'.mem_nhds (hMV' hy)] with x hx hxV
          rw [hbq x hxV, hx, mul_zero]
    · refine ih b V u hV hMV hVΩ hb (fun y hy hby => ?_) hnz hu hχ
      rcases Finset.mem_insert.1 (hZ y hy hby) with h | h
      · exact absurd ⟨h ▸ hy, h ▸ hby⟩ hp
      · exact h

/-- **Every character of the algebra of holomorphic germs near `M` is evaluation at a unique
point of `M`.** -/
theorem germAlgebra_character_eq_eval (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    (hMc : IsCompact M) (hMconn : IsPreconnected M) (hMΩ : M ⊆ Ω) (hM : (Ω \ M).Nonempty)
    (χ : F.germAlgebra M →ₐ[ℂ] ℂ) :
    ∃! p : M, ∀ u : F.germAlgebra M, χ u = (u : M → ℂ) p := by
  classical
  have hcov : ∀ y ∈ Ω, ∃ j, y ∈ (F.chart j).source := fun y hy =>
    F.exists_source_of_mem hF (interior_subset (hΩK hy))
  have hex : ∃ p : M, ∀ u : F.germAlgebra M, χ u = (u : M → ℂ) p := by
    by_cases hA : ∀ u : F.germAlgebra M, ∀ x : M, (u : M → ℂ) x = χ u
    · rcases M.eq_empty_or_nonempty with hMe | ⟨x₀, hx₀⟩
      · exfalso
        have h10 : (1 : F.germAlgebra M) = 0 :=
          Subtype.ext (funext fun x => absurd x.2 (by simp [hMe]))
        have h := congrArg χ h10
        rw [map_one, map_zero] at h
        exact one_ne_zero h
      · exact ⟨⟨x₀, hx₀⟩, fun u => (hA u ⟨x₀, hx₀⟩).symm⟩
    · push Not at hA
      obtain ⟨u, x₀, hx₀⟩ := hA
      obtain ⟨f, V, hV, hMV, hf, hu⟩ := u.2
      have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
      set c := χ u
      set V₁ := V ∩ Ω
      set V' := connectedComponentIn V₁ (x₀ : Y)
      have hV₁ : IsOpen V₁ := hV.inter hΩ
      have hV' : IsOpen V' := hV₁.connectedComponentIn
      have hMV' : M ⊆ V' :=
        hMconn.subset_connectedComponentIn x₀.2 (subset_inter hMV hMΩ)
      have hV'V₁ : V' ⊆ V₁ := connectedComponentIn_subset _ _
      have hV'Ω : V' ⊆ Ω := hV'V₁.trans inter_subset_right
      set b : Y → ℂ := fun y => f y - c
      have hb : ∀ y ∈ V', F.HolAt b y := fun y hy =>
        (hf y (hV'V₁ hy).1).sub (holAt_const c y)
      have hbx₀ : b x₀ ≠ 0 := by
        simp only [b, ← hu x₀]
        exact sub_ne_zero.2 hx₀
      -- `b` is not identically zero near any point of `V'`
      have hnz : ∀ y ∈ V', ¬ ∀ᶠ x in 𝓝 y, b x = 0 := by
        intro y hy h
        have := eventually_eq_zero_of_isPreconnected hV' isPreconnected_connectedComponentIn
          (fun y hy => hcov y (hV'Ω hy)) hb hy h x₀ (hMV' x₀.2)
        exact hbx₀ this.self_of_nhds
      -- the zeros of `b` on `M` lie in a finite set
      have hU : ∀ y ∈ M, {x | x ≠ y → b x ≠ 0} ∈ 𝓝 y := by
        intro y hy
        obtain ⟨j, hj⟩ := hcov y (hMΩ hy)
        rcases HolAt.eventually_eq_zero_or_eventually_ne_zero hV' hb (hMV' hy) hj with h | h
        · exact absurd h (hnz y (hMV' hy))
        · exact eventually_nhdsWithin_iff.1 h
      obtain ⟨t, -, hcover⟩ := hMc.elim_nhds_subcover _ hU
      have hZ : ∀ y ∈ M, b y = 0 → y ∈ t := by
        intro y hy hby
        obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy)
        by_cases hxy : y = x
        · exact hxy ▸ hxt
        · exact absurd hby (hyx hxy)
      refine character_eq_eval_of_zeros_subset hK hKc hF hΩ hΩK hΩc hMΩ hM χ t b V'
        (u - algebraMap ℂ _ c) hV' hMV' hV'Ω hb hZ (fun y hy => hnz y (hMV' hy)) ?_ ?_
      · intro x
        simp [b, hu x]
      · rw [map_sub, AlgHom.commutes]
        simp [c]
  obtain ⟨p, hp⟩ := hex
  refine ⟨p, hp, fun p' hp' => ?_⟩
  by_contra hne
  have hne' : (p' : Y) ≠ p := fun h => hne (Subtype.ext h)
  obtain ⟨G, V, hV, hMV, -, hG, hGne⟩ :=
    exists_holomorphic_separating hK hKc hF hΩ hΩK hΩc hMΩ hM p'.2 p.2 hne'
  have h1 := hp (germ G hV hMV hG)
  have h2 := hp' (germ G hV hMV hG)
  rw [h1, coe_germ, coe_germ] at h2
  exact hGne h2.symm

/-- The evaluation map `M → (germAlgebra F M → ℂ)`. -/
def germEval (F : HolChartFamily Y ι) (M : Set Y) : M → (F.germAlgebra M → ℂ) :=
  fun p u => (u : M → ℂ) p

omit [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  [ConnectedSpace Y] [Fintype ι] in
theorem continuous_germAlgebra_apply (hcov : ∀ y ∈ M, ∃ j, y ∈ (F.chart j).source)
    (u : F.germAlgebra M) : Continuous (u : M → ℂ) := by
  obtain ⟨f, V, hV, hMV, hf, hu⟩ := u.2
  have hfc : ContinuousOn f M := fun y hy => by
    obtain ⟨j, hj⟩ := hcov y hy
    exact ((hf y (hMV hy)).continuousAt hj).continuousWithinAt
  have he : (u : M → ℂ) = M.domRestrict f := funext hu
  rw [he]
  exact hfc.domRestrict

/-- **The evaluation map of the compact `M` into `ℂ ^ (germAlgebra F M)` is a closed
embedding**, i.e. a homeomorphism onto its (closed) image. -/
theorem isClosedEmbedding_germEval (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    (hMc : IsCompact M) (hMΩ : M ⊆ Ω) (hM : (Ω \ M).Nonempty) :
    Topology.IsClosedEmbedding (F.germEval M) := by
  have hcov : ∀ y ∈ M, ∃ j, y ∈ (F.chart j).source := fun y hy =>
    F.exists_source_of_mem hF (interior_subset (hΩK (hMΩ hy)))
  have : CompactSpace M := isCompact_iff_compactSpace.1 hMc
  refine Continuous.isClosedEmbedding
    (continuous_pi fun u => continuous_germAlgebra_apply hcov u) ?_
  intro p p' hpp'
  by_contra hne
  have hne' : (p : Y) ≠ p' := fun h => hne (Subtype.ext h)
  obtain ⟨G, V, hV, hMV, -, hG, hGne⟩ :=
    exists_holomorphic_separating hK hKc hF hΩ hΩK hΩc hMΩ hM p.2 p'.2 hne'
  have h := congrFun hpp' (germ G hV hMV hG)
  exact hGne h

end Characters

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_div_of_local_factor
#print axioms PLaplaceGenus.HolChartFamily.eventually_eq_zero_of_isPreconnected
#print axioms PLaplaceGenus.HolChartFamily.character_eq_eval_of_simpleZero
#print axioms PLaplaceGenus.HolChartFamily.character_eq_eval_of_zeros_subset
#print axioms PLaplaceGenus.HolChartFamily.germAlgebra_character_eq_eval
#print axioms PLaplaceGenus.HolChartFamily.isClosedEmbedding_germEval
