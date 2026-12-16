import OrientedBilinearRay
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open Set Function
open scoped RealInnerProductSpace

namespace PLaplaceGenus.SurfaceDouble

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem finTwo (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

abbrev PlaneBilinear := V →L[ℝ] V →L[ℝ] ℝ

def gramDetTwo (b : Module.Basis (Fin 2) ℝ V) (g : PlaneBilinear (V := V)) : ℝ :=
  g (b 0) (b 0) * g (b 1) (b 1) - (g (b 0) (b 1)) ^ 2

omit [FiniteDimensional ℝ V] in
theorem gramDetTwo_pos (b : Module.Basis (Fin 2) ℝ V) (g : PlaneBilinear (V := V))
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v, v ≠ 0 → 0 < g v v) :
    0 < gramDetTwo b g := by
  let a := g (b 0) (b 0)
  let p := g (b 0) (b 1)
  let z := a • b 1 - p • b 0
  have ha : 0 < a := hp _ (b.ne_zero 0)
  have hz : z ≠ 0 := by
    intro he
    have := congrArg (fun v : V ↦ b.repr v 1) he
    simp [z, ha.ne'] at this
  have hpz := hp z hz
  have he : g z z = a * gramDetTwo b g := by
    simp only [z, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      hs (b 1) (b 0), gramDetTwo]
    dsimp only [a, p]
    ring
  rwa [he, mul_pos_iff_of_pos_left ha] at hpz

/-- The coordinate formula for a positively oriented quarter-turn. -/
def positivePlaneRotation (b : Module.Basis (Fin 2) ℝ V)
    (g A : PlaneBilinear (V := V)) : V →L[ℝ] V :=
  let r := (A (b 0) (b 1) / |A (b 0) (b 1)|) / Real.sqrt (gramDetTwo b g)
  r • (b.constr ℝ ![(-(g (b 0) (b 1))) • b 0 + g (b 0) (b 0) • b 1,
    (-(g (b 1) (b 1))) • b 0 + g (b 0) (b 1) • b 1]).toContinuousLinearMap

theorem positivePlaneRotation_basis_zero (b : Module.Basis (Fin 2) ℝ V)
    (g A : PlaneBilinear (V := V)) :
    positivePlaneRotation b g A (b 0) =
      ((A (b 0) (b 1) / |A (b 0) (b 1)|) / Real.sqrt (gramDetTwo b g)) •
        ((-(g (b 0) (b 1))) • b 0 + g (b 0) (b 0) • b 1) := by
  simp [positivePlaneRotation]

theorem positivePlaneRotation_basis_one (b : Module.Basis (Fin 2) ℝ V)
    (g A : PlaneBilinear (V := V)) :
    positivePlaneRotation b g A (b 1) =
      ((A (b 0) (b 1) / |A (b 0) (b 1)|) / Real.sqrt (gramDetTwo b g)) •
        ((-(g (b 1) (b 1))) • b 0 + g (b 0) (b 1) • b 1) := by
  simp [positivePlaneRotation]

/-- The defining metric and area equations for the positive quarter-turn. -/
def IsPositivePlaneRotation (g A : PlaneBilinear (V := V)) (J : V →L[ℝ] V) : Prop :=
  (∀ v, J (J v) = -v) ∧ ∃ t : ℝ, 0 < t ∧ ∀ v w, g (J v) w = t * A v w

set_option maxHeartbeats 900000 in
set_option linter.unusedSimpArgs false in
theorem positivePlaneRotation_spec (b : Module.Basis (Fin 2) ℝ V)
    (g A : PlaneBilinear (V := V)) (hs : ∀ v w, g v w = g w v)
    (hp : ∀ v, v ≠ 0 → 0 < g v v) (hskew : ∀ v w, A v w = -A w v) (hne : A ≠ 0) :
    IsPositivePlaneRotation g A (positivePlaneRotation b g A) := by
  let a := g (b 0) (b 0)
  let p := g (b 0) (b 1)
  let c := g (b 1) (b 1)
  let k := A (b 0) (b 1)
  let Δ := gramDetTwo b g
  let s := Real.sqrt Δ
  let r := (k / |k|) / s
  let J := positivePlaneRotation b g A
  have hΔ : 0 < Δ := gramDetTwo_pos b g hs hp
  have hspos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hss : s ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hk : k ≠ 0 := skewForm_nonzero_pair b A hskew hne
  have habs : 0 < |k| := abs_pos.mpr hk
  have hr : r ^ 2 * Δ = 1 := by
    dsimp only [r]
    rw [div_pow, div_pow, ← sq_abs, div_self (pow_ne_zero _ habs.ne'), ← hss]
    field_simp
  have hrd : r * Δ = (s / |k|) * k := by
    dsimp only [r]
    rw [← hss]
    field_simp
  have hj0 : J (b 0) = r • ((-p) • b 0 + a • b 1) := positivePlaneRotation_basis_zero b g A
  have hj1 : J (b 1) = r • ((-c) • b 0 + p • b 1) := positivePlaneRotation_basis_one b g A
  have hd : Δ = a * c - p ^ 2 := rfl
  refine ⟨?_, s / |k|, div_pos hspos habs, ?_⟩
  · have hsq : (J.comp J).toLinearMap = (-ContinuousLinearMap.id ℝ V).toLinearMap := by
      apply b.ext
      intro i
      rcases finTwo i with rfl | rfl
      all_goals
        apply b.repr.injective
        ext j
        rcases finTwo j with rfl | rfl
        all_goals
          change b.repr (J (J _)) _ = b.repr (-(_ : V)) _
          simp [hj0, hj1, smul_eq_mul]
          ring_nf
        linear_combination -hr + r ^ 2 * hd
    intro v
    exact LinearMap.congr_fun hsq v
  · have hdiag (v : V) : A v v = 0 := by linarith [hskew v v]
    have hs' : g (b 1) (b 0) = p := hs _ _
    have hA' : A (b 1) (b 0) = -k := hskew _ _
    have hpair (i j : Fin 2) : g (J (b i)) (b j) = (s / |k|) * A (b i) (b j) := by
      rcases finTwo i with rfl | rfl <;>
        rcases finTwo j with rfl | rfl
      all_goals simp [hj0, hj1, smul_eq_mul, hs', hA', hdiag]
      · change -(r * (p * a)) + r * (a * p) = 0
        ring
      · change -(r * (p * p)) + r * (a * c) = (s / |k|) * k
        linear_combination hrd - r * hd
      · change -(r * (c * a)) + r * (p * p) = -((s / |k|) * k)
        linear_combination -hrd + r * hd
      · change -(r * (c * p)) + r * (p * c) = 0
        ring
    intro v w
    calc
      g (J v) w = g (J (∑ i, b.repr v i • b i)) (∑ j, b.repr w j • b j) := by rw [b.sum_repr, b.sum_repr]
      _ = (s / |k|) * A (∑ i, b.repr v i • b i) (∑ j, b.repr w j • b j) := by
        simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpair]
        ring
      _ = _ := by rw [b.sum_repr, b.sum_repr]

omit [FiniteDimensional ℝ V] in
theorem IsPositivePlaneRotation.unique
    {g A : PlaneBilinear (V := V)} {J J' : V →L[ℝ] V}
    [Nontrivial V] (hp : ∀ v, v ≠ 0 → 0 < g v v)
    (hJ : IsPositivePlaneRotation g A J) (hJ' : IsPositivePlaneRotation g A J') :
    J = J' := by
  obtain ⟨hJ2, s, hs, hJg⟩ := hJ
  obtain ⟨hJ2', t, ht, hJg'⟩ := hJ'
  let r := t / s
  have hr : 0 < r := div_pos ht hs
  have hrs : r * s = t := div_mul_cancel₀ _ hs.ne'
  have hratio (v : V) : J' v = r • J v := by
    by_contra hne
    let u := J' v - r • J v
    have h := hp u (sub_ne_zero.mpr hne)
    have h0 : g u u = 0 := by
      simp only [u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hJg', hJg]
      rw [← hrs]
      ring
    linarith
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h : (r * r) • (-v) = (1 : ℝ) • (-v) := by
    calc
      (r * r) • (-v) = J' (J' v) := by
        rw [hratio (J' v), hratio v, map_smul, smul_smul, hJ2 v]
      _ = (1 : ℝ) • (-v) := by rw [hJ2', one_smul]
  have hr2 : r * r = 1 := (smul_left_injective ℝ (neg_ne_zero.mpr hv)) h
  have hr1 : r = 1 := by nlinarith
  ext v
  rw [hratio v, hr1, one_smul]

omit [FiniteDimensional ℝ V] in
theorem IsPositivePlaneRotation.metric_area_compatible
    {g A : PlaneBilinear (V := V)} {J : V →L[ℝ] V}
    (hs : ∀ v w, g v w = g w v) (hp : ∀ v, v ≠ 0 → 0 < g v v)
    (hskew : ∀ v w, A v w = -A w v) (hJ : IsPositivePlaneRotation g A J) :
    (∀ v w, g (J v) (J w) = g v w) ∧ (∀ v, v ≠ 0 → 0 < A v (J v)) := by
  obtain ⟨h2, t, ht, hJg⟩ := hJ
  have hi (v w : V) : g (J v) (J w) = g v w := by
    have h := hJg (J w) v
    rw [h2 w, map_neg, neg_apply, hskew (J w) v, hs w v] at h
    rw [hJg]
    linarith
  refine ⟨hi, fun v hv ↦ ?_⟩
  have h := hp v hv
  rw [← hi v v, hJg] at h
  exact (mul_pos_iff_of_pos_left ht).1 h

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.positivePlaneRotation_spec

#print axioms PLaplaceGenus.SurfaceDouble.IsPositivePlaneRotation.unique
