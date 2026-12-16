import FlatBoundaryTaylorGlue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Filter Finset Function Set
open scoped BigOperators ContDiff Topology

namespace PLaplaceGenus


/-- Taylor coefficients of `∏_{n ≥ 0} (1 - y / 2^n)`, defined by the recursion coming from
the functional equation `P (2 y) = (1 - 2 y) P y`. -/
def seeleyR : ℕ → ℝ
  | 0 => 1
  | k + 1 => -2 * seeleyR k / (2 ^ (k + 1) - 1)

private lemma two_pow_succ_sub_one_pos (k : ℕ) : (0 : ℝ) < 2 ^ (k + 1) - 1 := by
  have : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma seeleyR_succ_mul (k : ℕ) :
    seeleyR (k + 1) * (2 ^ (k + 1) - 1) = -2 * seeleyR k := by
  have h := (two_pow_succ_sub_one_pos k).ne'
  simp only [seeleyR]
  field_simp

private lemma abs_seeleyR_succ (k : ℕ) :
    |seeleyR (k + 1)| = 2 * |seeleyR k| / (2 ^ (k + 1) - 1) := by
  have h := two_pow_succ_sub_one_pos k
  simp only [seeleyR]
  rw [abs_div, abs_mul, abs_of_pos h]
  norm_num

private lemma summable_seeleyR (y : ℝ) : Summable (fun k => seeleyR k * y ^ k) := by
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 * |y| + 1) (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hD := two_pow_succ_sub_one_pos n
  have hpow : (2 : ℝ) ^ N ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : 4 * |y| ≤ 2 ^ (n + 1) - 1 := by linarith
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_seeleyR_succ]
  rw [pow_succ |y| n, div_mul_eq_mul_div, div_le_iff₀ hD]
  have h0 : 0 ≤ |seeleyR n| * |y| ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h0]

private lemma seeleyP_two_mul (y : ℝ) :
    ∑' k, seeleyR k * (2 * y) ^ k = (1 - 2 * y) * ∑' k, seeleyR k * y ^ k := by
  have h1 := summable_seeleyR (2 * y)
  have h2 := summable_seeleyR y
  have key : ∑' k, seeleyR k * (2 * y) ^ k - ∑' k, seeleyR k * y ^ k
      = -2 * y * ∑' k, seeleyR k * y ^ k := by
    rw [← h1.tsum_sub h2, (h1.sub h2).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, mul_one, sub_self, zero_add]
    congr 1
    funext k
    have := seeleyR_succ_mul k
    rw [mul_pow]
    linear_combination (y ^ (k + 1)) * this
  linear_combination key

private lemma seeleyP_two_pow (m : ℕ) : ∑' k, seeleyR k * ((2 : ℝ) ^ m) ^ k = 0 := by
  induction m with
  | zero =>
    have := seeleyP_two_mul (1 / 2)
    norm_num at this
    simpa using this
  | succ m ih =>
    rw [pow_succ', seeleyP_two_mul, ih, mul_zero]

/-- Seeley coefficients before normalization. -/
def seeleyB (k : ℕ) : ℝ := seeleyR k / (2 ^ k + 1)

private lemma abs_seeleyB_le (k : ℕ) : |seeleyB k| ≤ |seeleyR k| / 2 ^ k := by
  unfold seeleyB
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k + 1)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)

private lemma summable_seeleyB (y : ℝ) : Summable (fun k => seeleyB k * y ^ k) := by
  refine Summable.of_norm_bounded (summable_seeleyR y).abs (fun k => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold seeleyB
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k + 1)]
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  exact div_le_self (abs_nonneg _) (by linarith)

private lemma seeleyG_two_mul (y : ℝ) :
    ∑' k, seeleyB k * (2 * y) ^ k + ∑' k, seeleyB k * y ^ k = ∑' k, seeleyR k * y ^ k := by
  rw [← (summable_seeleyB (2 * y)).tsum_add (summable_seeleyB y)]
  congr 1
  funext k
  unfold seeleyB
  have : (2 : ℝ) ^ k + 1 ≠ 0 := by positivity
  rw [mul_pow]
  field_simp

private lemma seeleyG_two_pow (m : ℕ) :
    ∑' k, seeleyB k * ((2 : ℝ) ^ m) ^ k = (-1) ^ m * ∑' k, seeleyB k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := seeleyG_two_mul ((2 : ℝ) ^ m)
    rw [seeleyP_two_pow, ← pow_succ', ih] at this
    rw [pow_succ (-1 : ℝ) m]
    linear_combination this

private lemma abs_seeleyR_add_three_le (k : ℕ) : |seeleyR (k + 3)| ≤ 8 / 21 * (1 / 4) ^ k := by
  induction k with
  | zero => norm_num [seeleyR]
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, abs_seeleyR_succ]
    have hD := two_pow_succ_sub_one_pos (k + 3)
    have h16 : (16 : ℝ) ≤ 2 ^ (k + 3 + 1) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (k + 3 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ hD, pow_succ]
    have h0 : 0 ≤ 8 / 21 * (1 / 4 : ℝ) ^ k := by positivity
    nlinarith [abs_nonneg (seeleyR (k + 3))]

private lemma seeleyS_pos : 0 < ∑' k, seeleyB k := by
  have hs : Summable seeleyB := by simpa using summable_seeleyB 1
  rw [← hs.sum_add_tsum_nat_add 3]
  have hfin : ∑ i ∈ range 3, seeleyB i = 1 / 10 := by
    norm_num [Finset.sum_range_succ, seeleyB, seeleyR]
  have htail : ‖∑' i, seeleyB (i + 3)‖ ≤ 1 / 21 * (1 - 1 / 4)⁻¹ := by
    refine tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
        (1 / 21)) (fun k => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_seeleyB_le (k + 3)).trans ?_
    have h8 : (8 : ℝ) ≤ 2 ^ (k + 3) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ (by positivity)]
    have := abs_seeleyR_add_three_le k
    have h0 : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
    nlinarith
  rw [Real.norm_eq_abs] at htail
  have := neg_abs_le (∑' i, seeleyB (i + 3))
  rw [hfin]
  norm_num at htail
  linarith

theorem exists_seeley_weights :
    ∃ a : ℕ → ℝ, (∀ m : ℕ, Summable (fun k : ℕ => |a k| * ((2 : ℝ) ^ k) ^ m)) ∧
      ∀ m : ℕ, ∑' k : ℕ, a k * (-((2 : ℝ) ^ k)) ^ m = 1 := by
  set S := ∑' k, seeleyB k with hSdef
  have hS : 0 < S := seeleyS_pos
  refine ⟨fun k => seeleyB k / S, fun m => ?_, fun m => ?_⟩
  · have := ((summable_seeleyB ((2 : ℝ) ^ m)).abs).div_const S
    refine this.congr (fun k => ?_)
    simp only [abs_mul, abs_div, abs_of_pos hS, abs_pow, abs_two]
    rw [pow_right_comm]
    ring
  · have h : ∀ k : ℕ, seeleyB k / S * (-((2 : ℝ) ^ k)) ^ m
        = (-1) ^ m / S * (seeleyB k * ((2 : ℝ) ^ m) ^ k) := by
      intro k
      rw [neg_pow, pow_right_comm]
      ring
    simp only [h]
    rw [tsum_mul_left, seeleyG_two_pow, ← hSdef]
    field_simp
    rw [← pow_mul, pow_mul']
    norm_num


/-! ### Infinite sums of Taylor fields on the closure of an open convex set -/

/-- A series of smooth Taylor fields on the closure of an open convex set, with summable
uniform bounds on every order, is again a smooth Taylor field. -/
theorem hasFTaylorSeriesUpToOn_tsum_closure
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {T : ℕ → E → F} {p : ℕ → E → FormalMultilinearSeries ℝ E F} {u : ℕ → ℕ → ℝ}
    (hT : ∀ k, HasFTaylorSeriesUpToOn ∞ (T k) (p k) (closure U))
    (hu : ∀ m, Summable (u m)) (hpu : ∀ m k, ∀ x ∈ closure U, ‖p k x m‖ ≤ u m k) :
    HasFTaylorSeriesUpToOn ∞ (fun x => ∑' k, T k x) (fun x m => ∑' k, p k x m)
      (closure U) := by
  have hsum (m : ℕ) (x : E) (hx : x ∈ closure U) : Summable (fun k => p k x m) :=
    Summable.of_norm_bounded (hu m) (fun k => hpu m k x hx)
  have hcont (m : ℕ) : ContinuousOn (fun x => ∑' k, p k x m) (closure U) :=
    continuousOn_tsum (fun k => (hT k).cont m (by exact_mod_cast le_top)) (hu m) (hpu m)
  constructor
  · intro x hx
    change (∑' k, p k x 0) 0 = ∑' k, T k x
    rw [ContinuousMultilinearMap.tsum_eval (hsum 0 x hx)]
    exact tsum_congr fun k => (hT k).zero_eq x hx
  · intro m _ x hx
    let G : E → ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F := fun y => ∑' k, p k y m
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
    let D : E → (E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F) :=
      fun y => (∑' k, p k y (m + 1)).curryLeft
    have hD (y : E) : D y = ∑' k, (p k y (m + 1)).curryLeft := by
      change L (∑' k, p k y (m + 1)) = ∑' k, L (p k y (m + 1))
      exact L.toContinuousLinearEquiv.map_tsum
    have hDcont : ContinuousOn D (closure U) :=
      L.continuous.comp_continuousOn (hcont (m + 1))
    by_cases hne : U.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hne, closure_empty] at hx
      exact absurd hx (notMem_empty x)
    obtain ⟨x₀, hx₀⟩ := hne
    have hderU (y : E) (hy : y ∈ U) : HasFDerivAt G (D y) y := by
      rw [hD y]
      refine hasFDerivAt_tsum_of_isPreconnected (u := u (m + 1)) (hu (m + 1)) hUo
        hUc.isPreconnected (f := fun k y => p k y m)
        (f' := fun k y => (p k y (m + 1)).curryLeft) ?_ ?_ hx₀
        (hsum m x₀ (subset_closure hx₀)) hy
      · intro k z hz
        exact ((hT k).fderivWithin m (by exact_mod_cast WithTop.coe_lt_top _) z
          (subset_closure hz)).hasFDerivAt
          (Filter.mem_of_superset (hUo.mem_nhds hz) subset_closure)
      · intro k z hz
        rw [ContinuousMultilinearMap.curryLeft_norm]
        exact hpu (m + 1) k z (subset_closure hz)
    have h := hasFDerivWithinAt_closure_of_tendsto_fderiv (f := G) (s := U) (x := x)
      (f' := D x) (fun y hy => (hderU y hy).differentiableAt.differentiableWithinAt)
      hUc hUo (fun y hy => ((hcont m) y hy).mono subset_closure) ?_
    · exact h
    · refine ((hDcont x hx).mono subset_closure).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((hderU y hy).fderiv).symm
  · intro m _
    exact hcont m

/-- Infinite normal moment identities reproduce a multilinear map on split
normal and tangential arguments. -/
theorem tsum_smul_multilinear_of_moments
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (w t : ℕ → ℝ) (hs : ∀ k ≤ m, Summable (fun i => w i * t i ^ k))
    (hm : ∀ k ≤ m, (∑' i, w i * t i ^ k) = 1)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) F)
    (a b : Fin m → E) :
    (∑' i, w i • B (t i • a + b)) = B (a + b) := by
  classical
  have h (i : ℕ) (s : Finset (Fin m)) :
      B (s.piecewise (t i • a) b) = t i ^ s.card • B (s.piecewise a b) := by
    have he : s.piecewise (t i • a) b =
        s.piecewise (fun j => t i • s.piecewise a b j) (s.piecewise a b) := by
      funext j
      by_cases hj : j ∈ s <;> simp [Finset.piecewise, hj]
    rw [he]
    change B.toMultilinearMap (s.piecewise (fun j => t i • s.piecewise a b j) (s.piecewise a b)) =
      t i ^ s.card • B.toMultilinearMap (s.piecewise a b)
    simpa only [Finset.prod_const, RingHom.id_apply] using B.toMultilinearMap.map_piecewise_smul
      (fun _ => t i) (s.piecewise a b) s
  have hcard (s : Finset (Fin m)) : s.card ≤ m := by
    simpa only [Fintype.card_fin] using s.card_le_univ
  calc
    _ = ∑' i, ∑ s : Finset (Fin m), (w i * t i ^ s.card) • B (s.piecewise a b) := by
      refine tsum_congr fun i => ?_
      have he := B.toMultilinearMap.map_add_univ (t i • a) b
      change B (t i • a + b) = ∑ s : Finset (Fin m), B (s.piecewise (t i • a) b) at he
      rw [he, Finset.smul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [h, smul_smul]
    _ = ∑ s : Finset (Fin m), ∑' i, (w i * t i ^ s.card) • B (s.piecewise a b) :=
      Summable.tsum_finsetSum fun s _ => (hs s.card (hcard s)).smul_const _
    _ = ∑ s : Finset (Fin m), (∑' i, w i * t i ^ s.card) • B (s.piecewise a b) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      exact (hs s.card (hcard s)).tsum_smul_const _
    _ = B (a + b) := by
      have he := B.toMultilinearMap.map_add_univ a b
      change B (a + b) = ∑ s : Finset (Fin m), B (s.piecewise a b) at he
      rw [he]
      apply Finset.sum_congr rfl
      intro s _
      rw [hm s.card (hcard s), one_smul]

/-! ### The smooth extension -/

local notation "X" => ℝ × ℝ

private def seeleyScale (t : ℝ) : X →L[ℝ] X :=
  (t • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem seeleyScale_apply (t : ℝ) (x : X) : seeleyScale t x = (t * x.1, x.2) :=
  rfl

private theorem norm_seeleyScale_le {t : ℝ} (ht : 1 ≤ |t|) : ‖seeleyScale t‖ ≤ |t| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [seeleyScale_apply, Prod.norm_def, Prod.norm_def]
  simp only [Real.norm_eq_abs, abs_mul]
  rw [mul_max_of_nonneg _ _ (abs_nonneg t)]
  exact max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) ht)

/-- A one-sided smooth field extends smoothly across the flat face of a
smaller rectangle (Seeley extension). -/
theorem exists_contDiffOn_smoothFlatExtension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {R : ℝ} (hR : 0 < R) {f : X → F}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 R ×ˢ Icc (-R) R)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ g : X → F,
      ContDiffOn ℝ ∞ g (Ioo (-r) r ×ˢ Ioo (-r) r) ∧
      EqOn g f (Icc 0 r ×ˢ Icc (-r) r) := by
  obtain ⟨a, ha_sum, ha_mom⟩ := exists_seeley_weights
  set r : ℝ := R / 4 with hr_def
  have hr : 0 < r := by positivity
  have hrR : r ≤ R := by linarith
  -- cutoff in the normal direction
  let φ : ℝ → ℝ := fun s => Real.smoothTransition ((R / 2 - s) / (R / 4))
  have hφ1 (s : ℝ) (hs : s ≤ R / 4) : φ s = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hφ0 (s : ℝ) (hs : R / 2 ≤ s) : φ s = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hφs : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  let big : Set X := Icc 0 R ×ˢ Icc (-R) R
  let H : Set X := Set.Ici 0 ×ˢ Icc (-R) R
  let ft : X → F := fun x => φ x.1 • f x
  have hbigH : big ⊆ H := fun x hx => ⟨hx.1.1, hx.2⟩
  have hft : ContDiffOn ℝ ∞ ft H := by
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    by_cases hxR : x.1 < R
    · refine ⟨{p | p.1 < R}, isOpen_lt continuous_fst continuous_const, hxR, ?_⟩
      have hsub : H ∩ {p | p.1 < R} ⊆ big := fun p hp => ⟨⟨hp.1.1, le_of_lt hp.2⟩, hp.1.2⟩
      exact (hφs.comp contDiff_fst).contDiffOn.smul (hf.mono hsub)
    · refine ⟨{p | R / 2 < p.1}, isOpen_lt continuous_const continuous_fst,
        show R / 2 < x.1 by linarith, ?_⟩
      refine (contDiffOn_const (c := (0 : F))).congr ?_
      intro p hp
      have hp2 : R / 2 < p.1 := hp.2
      simp [ft, hφ0 p.1 hp2.le]
  have hHU : UniqueDiffOn ℝ H := by
    apply uniqueDiffOn_convex ((convex_Ici (0 : ℝ)).prod (convex_Icc _ _))
    rw [interior_prod_eq, interior_Ici, interior_Icc]
    exact nonempty_Ioi.prod (nonempty_Ioo.mpr (by linarith))
  let P := ftaylorSeriesWithin ℝ ft H
  have hP : HasFTaylorSeriesUpToOn ∞ ft P H := hft.ftaylorSeriesWithin hHU
  have hbound (m : ℕ) : ∃ C, ∀ x ∈ H, ‖P x m‖ ≤ C := by
    have hcm : ContinuousOn (fun x => P x m) H := hP.cont m (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact big).exists_bound_of_continuousOn
      (hcm.mono hbigH)
    have h0 : (0 : X) ∈ big := ⟨⟨le_rfl, hR.le⟩, ⟨by simp [hR.le], hR.le⟩⟩
    refine ⟨C, fun x hx => ?_⟩
    by_cases hxR : x.1 ≤ R
    · exact hC x ⟨⟨hx.1, hxR⟩, hx.2⟩
    · have hxu : R / 2 < x.1 := by linarith
      have hz : P x m = 0 := by
        change iteratedFDerivWithin ℝ m ft H x = 0
        rw [← iteratedFDerivWithin_inter_open (u := {p : X | R / 2 < p.1})
          (isOpen_lt continuous_const continuous_fst) hxu]
        have heq : EqOn ft (fun _ => (0 : F)) (H ∩ {p : X | R / 2 < p.1}) := by
          intro p hp
          have hp2 : R / 2 < p.1 := hp.2
          simp [ft, hφ0 p.1 hp2.le]
        rw [iteratedFDerivWithin_congr heq ⟨hx, hxu⟩, iteratedFDerivWithin_fun_zero]
        rfl
      rw [hz, norm_zero]
      exact (norm_nonneg _).trans (hC 0 h0)
  choose C hC using hbound
  -- the reflected Seeley series
  let t : ℕ → ℝ := fun k => -((2 : ℝ) ^ k)
  let A : ℕ → X →L[ℝ] X := fun k => seeleyScale (t k)
  let U : Set X := Ioo (-r) 0 ×ˢ Ioo (-r) r
  let Sneg : Set X := Icc (-r) 0 ×ˢ Icc (-r) r
  have hUS : closure U = Sneg := by
    simp only [U, Sneg, closure_prod_eq]
    rw [closure_Ioo (by linarith), closure_Ioo (by linarith)]
  have hmaps (k : ℕ) : MapsTo (A k) Sneg H := by
    intro x hx
    have hx₁ : -r ≤ x.1 ∧ x.1 ≤ 0 := hx.1
    have hx₂ : -r ≤ x.2 ∧ x.2 ≤ r := hx.2
    have ht : t k ≤ 0 := by
      simp only [t, Left.neg_nonpos_iff]
      positivity
    change 0 ≤ t k * x.1 ∧ -R ≤ x.2 ∧ x.2 ≤ R
    exact ⟨mul_nonneg_of_nonpos_of_nonpos ht hx₁.2, by linarith, by linarith⟩
  have hnormA (k : ℕ) : ‖A k‖ ≤ (2 : ℝ) ^ k := by
    have habs : |t k| = (2 : ℝ) ^ k := by simp [t]
    have h := norm_seeleyScale_le (t := t k) (by rw [habs]; exact one_le_pow₀ (by norm_num))
    rwa [habs] at h
  let Lk : ℕ → F →L[ℝ] F := fun k => a k • ContinuousLinearMap.id ℝ F
  let T : ℕ → X → F := fun k x => a k • ft (A k x)
  let q : ℕ → X → FormalMultilinearSeries ℝ X F := fun k x m =>
    (Lk k).compContinuousMultilinearMap ((P (A k x) m).compContinuousLinearMap fun _ => A k)
  have hq (k : ℕ) : HasFTaylorSeriesUpToOn ∞ (T k) (q k) (closure U) := by
    rw [hUS]
    exact ((hP.compContinuousLinearMap (A k)).mono (hmaps k)).continuousLinearMap_comp (Lk k)
  have hqb (m k : ℕ) (x : X) (hx : x ∈ closure U) :
      ‖q k x m‖ ≤ |a k| * ((2 : ℝ) ^ k) ^ m * C m := by
    rw [hUS] at hx
    have hL : ‖Lk k‖ ≤ |a k| := by
      change ‖a k • ContinuousLinearMap.id ℝ F‖ ≤ |a k|
      refine (norm_smul_le (a k) (ContinuousLinearMap.id ℝ F)).trans ?_
      rw [Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
    have hc : ‖(P (A k x) m).compContinuousLinearMap fun _ => A k‖ ≤
        C m * ((2 : ℝ) ^ k) ^ m := by
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul (hC m _ (hmaps k hx)) (pow_le_pow_left₀ (norm_nonneg _) (hnormA k) m)
        (by positivity) ((norm_nonneg _).trans (hC m _ (hmaps k hx)))
    calc ‖q k x m‖ ≤ ‖Lk k‖ * ‖(P (A k x) m).compContinuousLinearMap fun _ => A k‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ |a k| * (C m * ((2 : ℝ) ^ k) ^ m) :=
          mul_le_mul hL hc (norm_nonneg _) (abs_nonneg _)
      _ = |a k| * ((2 : ℝ) ^ k) ^ m * C m := by ring
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUc : Convex ℝ U := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hN := hasFTaylorSeriesUpToOn_tsum_closure hUo hUc hq
    (fun m => (ha_sum m).mul_right (C m)) hqb
  rw [hUS] at hN
  let fNeg : X → F := fun x => ∑' k, T k x
  let PN : X → FormalMultilinearSeries ℝ X F := fun x m => ∑' k, q k x m
  -- gluing
  let S : Set X := Icc (-r) r ×ˢ Icc (-r) r
  let ℓ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hPos : flatPositive ℓ S ⊆ H := by
    intro x hx
    have h1 : 0 ≤ x.1 := hx.2
    have h2 : -r ≤ x.2 ∧ x.2 ≤ r := hx.1.2
    exact ⟨h1, by linarith, by linarith⟩
  have hNeg : flatNegative ℓ S = Sneg := by
    ext x
    change ((-r ≤ x.1 ∧ x.1 ≤ r) ∧ (-r ≤ x.2 ∧ x.2 ≤ r)) ∧ x.1 ≤ 0 ↔
      (-r ≤ x.1 ∧ x.1 ≤ 0) ∧ (-r ≤ x.2 ∧ x.2 ≤ r)
    constructor
    · rintro ⟨⟨⟨h₁, _⟩, h₂⟩, h₀⟩
      exact ⟨⟨h₁, h₀⟩, h₂⟩
    · rintro ⟨⟨h₁, h₀⟩, h₂⟩
      exact ⟨⟨⟨h₁, h₀.trans hr.le⟩, h₂⟩, h₀⟩
  have hMatch (x : X) (hx : x ∈ S) (h0 : ℓ x = 0) (m : ℕ) : P x m = PN x m := by
    have hx0 : x.1 = 0 := h0
    have hxN : x ∈ Sneg := hNeg ▸ ⟨hx, h0.le⟩
    have he (k : ℕ) : A k x = x := by
      change seeleyScale (t k) x = x
      rw [seeleyScale_apply, hx0, mul_zero]
      exact Prod.ext hx0.symm rfl
    have hsq : Summable (fun k => q k x m) :=
      Summable.of_norm_bounded ((ha_sum m).mul_right (C m)) (fun k => hqb m k x (hUS ▸ hxN))
    ext v
    change P x m v = (∑' k, q k x m) v
    rw [ContinuousMultilinearMap.tsum_eval hsq]
    let a' : Fin m → X := fun j => ((v j).1, 0)
    let b' : Fin m → X := fun j => (0, (v j).2)
    have hv : a' + b' = v := by funext j; simp [a', b']
    have hnv (k : ℕ) : (fun j => A k (v j)) = t k • a' + b' := by
      funext j
      simp [A, seeleyScale_apply, a', b', smul_eq_mul]
    have hterm (k : ℕ) : q k x m v = a k • P x m (t k • a' + b') := by
      simp only [q, Lk, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply, smul_apply,
        ContinuousLinearMap.id_apply, he, hnv]
    simp_rw [hterm]
    have hs (j : ℕ) (_ : j ≤ m) : Summable (fun i => a i * t i ^ j) := by
      refine Summable.of_norm_bounded (ha_sum j) fun i => ?_
      simp [t]
    rw [tsum_smul_multilinear_of_moments a t hs (fun j _ => ha_mom j) (P x m) a' b', hv]
  let g : X → F := fun x => if 0 ≤ ℓ x then ft x else fNeg x
  have hg : ContDiffOn ℝ ∞ g (interior S) := by
    rw [contDiffOn_infty]
    intro n
    have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    exact contDiffOn_flatGlue_of_taylor ℓ (isClosed_Icc.prod isClosed_Icc)
      ((hP.of_le hn).mono hPos) (hNeg ▸ hN.of_le hn) (fun x hx h0 m _ => hMatch x hx h0 m)
  have hi : interior S = Ioo (-r) r ×ˢ Ioo (-r) r := by
    simp only [S, interior_prod_eq, interior_Icc]
  refine ⟨r, hr, hrR, g, hi ▸ hg, ?_⟩
  intro x hx
  have h1 : 0 ≤ x.1 := hx.1.1
  have h2 : x.1 ≤ R / 4 := hx.1.2
  change (if 0 ≤ x.1 then ft x else fNeg x) = f x
  rw [ite_eq_left h1]
  simp only [ft, hφ1 x.1 h2, one_smul]

#print axioms exists_contDiffOn_smoothFlatExtension

end PLaplaceGenus
