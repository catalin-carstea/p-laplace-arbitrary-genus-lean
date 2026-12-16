import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact

/-!
# Lifting a deformation of the plane through a proper map with finite fibres

Let `F : X → ℂ` be continuous on a Hausdorff space, with compact preimages of compact sets and
finite fibres, and let `A ⊆ ℂ` be closed with `F` a covering over `Aᶜ`. A homotopy
`H : I × ℂ → ℂ` of the identity which fixes `A` pointwise and does not enter `A` before time
`1` lifts to a homotopy `K : X × I → X` of the identity which fixes `F⁻¹ A` pointwise
(`exists_lift_deformation`). Before time `1` the lift is the covering lift over `Aᶜ`; at time `1`
it is the limit of the lifted curve, which exists by properness. Continuity uses that a point `z`
has arbitrarily small open neighbourhoods `U` such that every preconnected subset of
`F⁻¹ (ball (F z) δ)` meeting `U` lies in `U` (`exists_isolating_nhd`).

* `exists_isolating_nhd`, `exists_tendsto_nhdsLT`: the local lemmas.
* `exists_lift_deformation`: the lifted deformation.
-/

noncomputable section
open Set Function Filter Topology unitInterval

namespace PLaplaceGenus.GNIntegrate.StarHomotopy

instance neBot_nhdsLT_one : (𝓝[<] (1 : I)).NeBot :=
  nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩

theorem I_le_one (T : I) : T ≤ 1 := T.2.2

variable {X : Type*} [TopologicalSpace X] [T2Space X] {F : X → ℂ}

/-- **Isolating neighbourhoods.** For a continuous map with compact preimages of compact sets and
finite fibres, every neighbourhood `N` of `z` contains an open neighbourhood `U` of `z` and there
is `δ > 0` such that every preconnected set inside `F⁻¹ (ball (F z) δ)` which meets `U` lies in
`U`. -/
theorem exists_isolating_nhd (hFc : Continuous F)
    (hFp : ∀ K, IsCompact K → IsCompact (F ⁻¹' K)) (hfin : ∀ w, (F ⁻¹' {w}).Finite) (z : X)
    {N : Set X} (hN : N ∈ 𝓝 z) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ N ∧ ∃ δ > 0, ∀ C : Set X, IsPreconnected C →
      C ⊆ F ⁻¹' Metric.ball (F z) δ → (C ∩ U).Nonempty → C ⊆ U := by
  have : WeaklyLocallyCompactSpace X := ⟨fun x => ⟨F ⁻¹' Metric.closedBall (F x) 1,
    hFp _ (isCompact_closedBall _ _),
    hFc.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos)⟩⟩
  have : LocallyCompactSpace X := WeaklyLocallyCompactSpace.locallyCompactSpace
  have hN1 : (F ⁻¹' {F z} \ {z})ᶜ ∈ 𝓝 z :=
    ((hfin (F z)).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨Q, hQ, hQN, hQc⟩ := local_compact_nhds (inter_mem hN hN1)
  have hzU : z ∈ interior Q := mem_interior_iff_mem_nhds.2 hQ
  refine ⟨interior Q, isOpen_interior, hzU, interior_subset.trans (hQN.trans inter_subset_left),
    ?_⟩
  have hFrQ : frontier (interior Q) ⊆ Q := frontier_subset_closure.trans
    ((closure_mono interior_subset).trans hQc.isClosed.closure_subset)
  have hFrc : IsCompact (frontier (interior Q)) :=
    hQc.of_isClosed_subset isClosed_frontier hFrQ
  have hzFr : F z ∉ F '' frontier (interior Q) := by
    rintro ⟨x, hx, hxz⟩
    by_cases hxz' : x = z
    · subst hxz'
      exact hx.2 (by rwa [interior_interior])
    · exact (hQN (hFrQ hx)).2 ⟨hxz, hxz'⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (hFrc.image hFc).isClosed.isOpen_compl (F z) hzFr
  refine ⟨δ, hδ, fun C hC hCb hCU => ?_⟩
  refine hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) (fun x hx => ?_) hCU
  by_cases h : x ∈ interior Q
  · exact Or.inl h
  · refine Or.inr fun hcl => hball (hCb hx) ⟨x, ⟨hcl, ?_⟩, rfl⟩
    rwa [interior_interior]

/-- **Limits of curves at time `1`.** If `g` is continuous before time `1` and `F ∘ g` converges at
`1`, then `g` converges at `1` to a point over the limit. -/
theorem exists_tendsto_nhdsLT (hFc : Continuous F)
    (hFp : ∀ K, IsCompact K → IsCompact (F ⁻¹' K)) (hfin : ∀ w, (F ⁻¹' {w}).Finite)
    {g : I → X} (hg : ContinuousOn g (Iio 1)) {y : ℂ}
    (hy : Tendsto (F ∘ g) (𝓝[<] 1) (𝓝 y)) : ∃ z, F z = y ∧ Tendsto g (𝓝[<] 1) (𝓝 z) := by
  have hC : g ⁻¹' (F ⁻¹' Metric.closedBall y 1) ∈ 𝓝[<] (1 : I) :=
    hy (Metric.closedBall_mem_nhds _ one_pos)
  obtain ⟨z, -, hz⟩ := (hFp _ (isCompact_closedBall y 1)).exists_clusterPt
    (f := map g (𝓝[<] 1)) (le_principal_iff.2 hC)
  have hFz : F z = y := eq_of_nhds_neBot (hz.map hFc.continuousAt (tendsto_map'_iff.2 hy))
  refine ⟨z, hFz, fun N hN => ?_⟩
  obtain ⟨U, hUo, hzU, hUN, δ, hδ, hconn⟩ := exists_isolating_nhd hFc hFp hfin z hN
  have h1 : g ⁻¹' (F ⁻¹' Metric.ball y δ) ∈ 𝓝[<] (1 : I) := hy (Metric.ball_mem_nhds _ hδ)
  obtain ⟨T₁, hT₁, hT₁s⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one' I)).1 h1
  have hfreq : ∃ᶠ T in 𝓝[<] (1 : I), g T ∈ U :=
    (mapClusterPt_iff_frequently.1 hz) U (hUo.mem_nhds hzU)
  obtain ⟨T₀, hT₀U, hT₀⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT hT₁)).exists
  have hsub : g '' Ico T₀ 1 ⊆ U := by
    refine hconn _ (isPreconnected_Ico.image g (hg.mono Ico_subset_Iio_self)) ?_
      ⟨g T₀, ⟨T₀, left_mem_Ico.2 hT₀.2, rfl⟩, hT₀U⟩
    rintro _ ⟨T, hT, rfl⟩
    rw [hFz]
    exact hT₁s ⟨hT₀.1.trans_le hT.1, hT.2⟩
  show g ⁻¹' N ∈ 𝓝[<] (1 : I)
  exact mem_of_superset (Ioo_mem_nhdsLT hT₀.2)
    fun T hT => hUN (hsub ⟨T, Ioo_subset_Ico_self hT, rfl⟩)


section Lift

variable (hFc : Continuous F) {A : Set ℂ} (hA : IsClosed A) (hcov : IsCoveringMapOn F Aᶜ)
  (H : C(I × ℂ, ℂ)) (hH0 : ∀ y, H (0, y) = y) (hHA : ∀ t, ∀ a ∈ A, H (t, a) = a)
  (hHV : ∀ t : I, t < 1 → ∀ y ∉ A, H (t, y) ∉ A)

/-- The domain of the covering lift: points not over `A`, times before `1`. -/
def liftDom (F : X → ℂ) (A : Set ℂ) : Set (X × I) := {p | F p.1 ∉ A ∧ p.2 < 1}

omit [T2Space X] in
include hFc hA in
theorem isOpen_liftDom : IsOpen (liftDom F A) := by
  show IsOpen ((F ∘ Prod.fst) ⁻¹' Aᶜ ∩ {p : X × I | p.2 < 1})
  exact (hA.isOpen_compl.preimage (hFc.comp continuous_fst)).inter
    (isOpen_lt continuous_snd continuous_const)

/-- The base homotopy over `Aᶜ` parametrized by the lift domain. -/
def baseHom (hHV : ∀ t : I, t < 1 → ∀ y ∉ A, H (t, y) ∉ A) :
    C(I × liftDom F A, (Aᶜ : Set ℂ)) where
  toFun q := ⟨H (q.1 * q.2.1.2, F q.2.1.1),
    hHV _ (lt_of_le_of_lt mul_le_right q.2.2.2) _ q.2.2.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (H.continuous.comp (Continuous.prodMk ?_ ?_)) _
    · exact continuous_fst.mul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    · exact hFc.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))

/-- The starting lift. -/
def startLift (F : X → ℂ) (A : Set ℂ) : C(liftDom F A, (F ⁻¹' Aᶜ : Set X)) where
  toFun p := ⟨p.1.1, p.2.1⟩
  continuous_toFun := by fun_prop

omit [T2Space X] in
include hH0 in
theorem baseHom_zero (p : liftDom F A) :
    baseHom hFc H hHV (0, p) = (Aᶜ).restrictPreimage F (startLift F A p) := by
  apply Subtype.ext
  simp [baseHom, startLift, hH0]

/-- The covering lift on the lift domain. -/
def liftFun (p : liftDom F A) : X :=
  ((hcov.isCoveringMap_restrictPreimage).liftHomotopy (baseHom hFc H hHV) (startLift F A)
    (baseHom_zero hFc H hH0 hHV) (1, p)).1

omit [T2Space X] in
theorem continuous_liftFun : Continuous (liftFun hFc hcov H hH0 hHV) :=
  continuous_subtype_val.comp ((ContinuousMap.continuous _).comp
    (Continuous.prodMk continuous_const continuous_id))

omit [T2Space X] in
theorem liftFun_spec (p : liftDom F A) : F (liftFun hFc hcov H hH0 hHV p) = H (p.1.2, F p.1.1) := by
  have := congrFun ((hcov.isCoveringMap_restrictPreimage).liftHomotopy_lifts (baseHom hFc H hHV)
    (startLift F A) (baseHom_zero hFc H hH0 hHV)) (1, p)
  have h2 := congrArg Subtype.val this
  refine h2.trans ?_
  simp [baseHom]

omit [T2Space X] in
theorem liftFun_zero (p : liftDom F A) (hp : p.1.2 = 0) : liftFun hFc hcov H hH0 hHV p = p.1.1 := by
  set cov := hcov.isCoveringMap_restrictPreimage
  have key : (ContinuousMap.const I (startLift F A p)) = cov.liftPath
      ((baseHom hFc H hHV).comp ((ContinuousMap.id I).prodMk (.const I p))) (startLift F A p)
      (baseHom_zero hFc H hH0 hHV p) := by
    refine (cov.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, rfl⟩
    apply Subtype.ext
    simp [baseHom, startLift, hp, hH0]
  have h1 := congrArg (fun Γ : C(I, (F ⁻¹' Aᶜ : Set X)) => (Γ 1).1) key
  simp only [ContinuousMap.const_apply] at h1
  rw [liftFun, IsCoveringMap.liftHomotopy_apply]
  exact h1.symm

end Lift


section Def

variable (hFc : Continuous F) (hFp : ∀ K, IsCompact K → IsCompact (F ⁻¹' K))
  (hfin : ∀ w, (F ⁻¹' {w}).Finite) {A : Set ℂ} (hA : IsClosed A) (hcov : IsCoveringMapOn F Aᶜ)
  (H : C(I × ℂ, ℂ)) (hH0 : ∀ y, H (0, y) = y) (hHA : ∀ t, ∀ a ∈ A, H (t, a) = a)
  (hHV : ∀ t : I, t < 1 → ∀ y ∉ A, H (t, y) ∉ A)

open Classical in
/-- The lift before time `1`, extended by the identity. -/
def liftRaw (q : X × I) : X :=
  if h : q ∈ liftDom F A then liftFun hFc hcov H hH0 hHV ⟨q, h⟩ else q.1

omit [T2Space X] in
theorem continuousOn_liftRaw :
    ContinuousOn (liftRaw hFc hcov H hH0 hHV) (liftDom F A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert continuous_liftFun hFc hcov H hH0 hHV using 1
  funext p
  simp [liftRaw, p.2]

omit [T2Space X] in
include hHA in
theorem liftRaw_spec (q : X × I) (hq : q.2 < 1) :
    F (liftRaw hFc hcov H hH0 hHV q) = H (q.2, F q.1) := by
  by_cases h : q ∈ liftDom F A
  · rw [liftRaw, dite_eq_left_of_eq_true (eq_true h)]
    exact liftFun_spec hFc hcov H hH0 hHV ⟨q, h⟩
  · have hx : F q.1 ∈ A := by
      by_contra hx
      exact h ⟨hx, hq⟩
    rw [liftRaw, dite_eq_right_of_eq_false (eq_false h)]
    exact (hHA _ _ hx).symm

omit [T2Space X] in
theorem liftRaw_of_mem (q : X × I) (hx : F q.1 ∈ A) : liftRaw hFc hcov H hH0 hHV q = q.1 := by
  rw [liftRaw, dite_eq_right_of_eq_false (eq_false (fun h : q ∈ liftDom F A => h.1 hx))]

omit [T2Space X] in
theorem liftRaw_zero (x : X) : liftRaw hFc hcov H hH0 hHV (x, 0) = x := by
  by_cases h : (x, (0 : I)) ∈ liftDom F A
  · rw [liftRaw, dite_eq_left_of_eq_true (eq_true h)]
    exact liftFun_zero hFc hcov H hH0 hHV ⟨_, h⟩ rfl
  · rw [liftRaw, dite_eq_right_of_eq_false (eq_false h)]

omit [T2Space X] in
theorem continuousOn_liftRaw_curve (x : X) :
    ContinuousOn (fun T => liftRaw hFc hcov H hH0 hHV (x, T)) (Iio 1) := by
  by_cases hx : F x ∈ A
  · have : (fun T => liftRaw hFc hcov H hH0 hHV (x, T)) = fun _ => x :=
      funext fun T => liftRaw_of_mem hFc hcov H hH0 hHV (x, T) hx
    rw [this]
    exact continuousOn_const
  · exact (continuousOn_liftRaw hFc hcov H hH0 hHV).comp
      (Continuous.prodMk continuous_const continuous_id).continuousOn fun T hT => ⟨hx, hT⟩

/-- The lifted deformation: the covering lift before time `1`, its limit at time `1`. -/
def liftDef (q : X × I) : X :=
  haveI : Nonempty X := ⟨q.1⟩
  if q.2 < 1 then liftRaw hFc hcov H hH0 hHV q
  else limUnder (𝓝[<] (1 : I)) (fun T => liftRaw hFc hcov H hH0 hHV (q.1, T))

include hFp hfin hHA in
theorem liftDef_one (x : X) :
    Tendsto (fun T => liftRaw hFc hcov H hH0 hHV (x, T)) (𝓝[<] 1)
      (𝓝 (liftDef hFc hcov H hH0 hHV (x, 1))) ∧
      F (liftDef hFc hcov H hH0 hHV (x, 1)) = H (1, F x) := by
  have hy : Tendsto (F ∘ fun T => liftRaw hFc hcov H hH0 hHV (x, T)) (𝓝[<] 1)
      (𝓝 (H (1, F x))) := by
    have h1 : Tendsto (fun T : I => H (T, F x)) (𝓝[<] 1) (𝓝 (H (1, F x))) :=
      ((H.continuous.comp (Continuous.prodMk continuous_id continuous_const)).tendsto 1).mono_left
        nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (liftRaw_spec hFc hcov H hH0 hHA hHV (x, T) hT).symm
  obtain ⟨z, hz, hlim⟩ := exists_tendsto_nhdsLT hFc hFp hfin
    (continuousOn_liftRaw_curve hFc hcov H hH0 hHV x) hy
  have hK : liftDef hFc hcov H hH0 hHV (x, 1) = z := by
    rw [liftDef, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))]
    exact hlim.limUnder_eq
  rw [hK]
  exact ⟨hlim, hz⟩

include hFp hfin hHA in
theorem liftDef_spec (x : X) (T : I) :
    F (liftDef hFc hcov H hH0 hHV (x, T)) = H (T, F x) := by
  rcases lt_or_eq_of_le (I_le_one T) with hT | rfl
  · rw [liftDef, ite_eq_left_of_eq_true _ _ (eq_true hT)]
    exact liftRaw_spec hFc hcov H hH0 hHA hHV (x, T) hT
  · exact (liftDef_one hFc hFp hfin hcov H hH0 hHA hHV x).2

theorem liftDef_of_mem (x : X) (T : I) (hx : F x ∈ A) :
    liftDef hFc hcov H hH0 hHV (x, T) = x := by
  rcases lt_or_eq_of_le (I_le_one T) with hT | rfl
  · rw [liftDef, ite_eq_left_of_eq_true _ _ (eq_true hT)]
    exact liftRaw_of_mem hFc hcov H hH0 hHV (x, T) hx
  · rw [liftDef, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl _))]
    have : (fun T => liftRaw hFc hcov H hH0 hHV (x, T)) = fun _ => x :=
      funext fun T => liftRaw_of_mem hFc hcov H hH0 hHV (x, T) hx
    rw [this]
    exact tendsto_const_nhds.limUnder_eq

omit [T2Space X] in
theorem liftDef_zero (x : X) : liftDef hFc hcov H hH0 hHV (x, 0) = x := by
  rw [liftDef, ite_eq_left_of_eq_true _ _ (eq_true (zero_lt_one' I))]
  exact liftRaw_zero hFc hcov H hH0 hHV x

include hFp hfin hHA in
theorem continuous_liftDef_curve (x : X) :
    Continuous fun T => liftDef hFc hcov H hH0 hHV (x, T) := by
  rw [continuous_iff_continuousAt]
  intro T
  rcases lt_or_eq_of_le (I_le_one T) with hT | rfl
  · have heq : (fun T => liftDef hFc hcov H hH0 hHV (x, T)) =ᶠ[𝓝 T]
        fun T => liftRaw hFc hcov H hH0 hHV (x, T) := by
      filter_upwards [isOpen_Iio.mem_nhds (show T ∈ Iio 1 from hT)] with T' hT'
      rw [liftDef, ite_eq_left_of_eq_true _ _ (eq_true (show T' < 1 from hT'))]
    exact ((continuousOn_liftRaw_curve hFc hcov H hH0 hHV x).continuousAt
      (isOpen_Iio.mem_nhds (show T ∈ Iio 1 from hT))).congr heq.symm
  · rw [← continuousWithinAt_univ]
    have hu : Iic (1 : I) = univ := eq_univ_of_forall fun T => I_le_one T
    rw [← hu, ← continuousWithinAt_Iio_iff_Iic]
    exact (tendsto_nhdsWithin_congr (fun T hT => by
      rw [liftDef, ite_eq_left_of_eq_true _ _ (eq_true (show T < 1 from hT))])
      (liftDef_one hFc hFp hfin hcov H hH0 hHA hHV x).1)

omit [T2Space X] in
include hA in
theorem continuousAt_liftDef (x : X) (T₀ : I) (hx : F x ∉ A) (hT : T₀ < 1) :
    ContinuousAt (liftDef hFc hcov H hH0 hHV) (x, T₀) := by
  have heq : liftDef hFc hcov H hH0 hHV =ᶠ[𝓝 (x, T₀)] liftRaw hFc hcov H hH0 hHV := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const :
      IsOpen {q : X × I | q.2 < 1}).mem_nhds hT] with q hq
    rw [liftDef, ite_eq_left_of_eq_true _ _ (eq_true (show q.2 < 1 from hq))]
  exact ((continuousOn_liftRaw hFc hcov H hH0 hHV).continuousAt
    ((isOpen_liftDom hFc hA).mem_nhds ⟨hx, hT⟩)).congr heq.symm

theorem isPreconnected_closedBall_I (t : I) (r : ℝ) : IsPreconnected (Metric.closedBall t r) := by
  refine Set.OrdConnected.isPreconnected ⟨fun a ha b hb T hT => ?_⟩
  have h1 : (a : ℝ) ≤ T := hT.1
  have h2 : (T : ℝ) ≤ b := hT.2
  simp only [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le] at ha hb ⊢
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

include hFp hfin hHA in
theorem eventually_curve_subset (x z : X) {U : Set X} {δ : ℝ}
    (hconn : ∀ C : Set X, IsPreconnected C → C ⊆ F ⁻¹' Metric.ball (F z) δ →
      (C ∩ U).Nonempty → C ⊆ U)
    {J : Set I} (hJc : IsCompact J) (hJp : IsPreconnected J) {T₀ : I} (hT₀ : T₀ ∈ J)
    (hJH : ∀ T ∈ J, H (T, F x) ∈ Metric.ball (F z) δ)
    (hseed : ∀ᶠ x' in 𝓝 x, liftDef hFc hcov H hH0 hHV (x', T₀) ∈ U) :
    ∀ᶠ x' in 𝓝 x, ∀ T ∈ J, liftDef hFc hcov H hH0 hHV (x', T) ∈ U := by
  have htube : ∀ᶠ y in 𝓝 (F x), ∀ T ∈ J, H (T, y) ∈ Metric.ball (F z) δ := by
    refine hJc.eventually_forall_of_forall_eventually fun T hT => ?_
    have hc : ContinuousAt (fun q : ℂ × I => H (q.2, q.1)) (F x, T) :=
      (H.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
    exact hc.eventually_mem (Metric.isOpen_ball.mem_nhds (hJH T hT))
  filter_upwards [(hFc.tendsto x).eventually htube, hseed] with x' hx' hx's
  intro T hT
  have hsub := hconn ((fun T => liftDef hFc hcov H hH0 hHV (x', T)) '' J)
    (hJp.image _ (continuous_liftDef_curve hFc hFp hfin hcov H hH0 hHA hHV x').continuousOn)
    ?_ ⟨_, ⟨T₀, hT₀, rfl⟩, hx's⟩
  · exact hsub ⟨T, hT, rfl⟩
  · rintro _ ⟨T', hT', rfl⟩
    show F (liftDef hFc hcov H hH0 hHV (x', T')) ∈ Metric.ball (F z) δ
    rw [liftDef_spec hFc hFp hfin hcov H hH0 hHA hHV]
    exact hx' T' hT'

include hFp hfin hA hHA in
theorem continuous_liftDef : Continuous (liftDef hFc hcov H hH0 hHV) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, t⟩ N hN
  obtain ⟨U, hUo, hzU, hUN, δ, hδ, hconn⟩ := exists_isolating_nhd hFc hFp hfin _ hN
  show liftDef hFc hcov H hH0 hHV ⁻¹' N ∈ 𝓝 (x, t)
  by_cases hx : F x ∈ A
  · have hzx : liftDef hFc hcov H hH0 hHV (x, t) = x :=
      liftDef_of_mem hFc hcov H hH0 hHV x t hx
    have hev := eventually_curve_subset hFc hFp hfin hcov H hH0 hHA hHV x _ hconn
      isCompact_univ isPreconnected_univ (mem_univ 0)
      (fun T _ => by rw [hzx, hHA T _ hx]; exact Metric.mem_ball_self hδ)
      (by
        filter_upwards [hUo.mem_nhds (hzx ▸ hzU)] with x' hx'
        rwa [liftDef_zero])
    have := (continuous_fst.tendsto (x, t)).eventually hev
    exact this.mono fun q hq => hUN (hq q.2 (mem_univ _))
  · have hc1 : ∀ᶠ T in 𝓝 t, liftDef hFc hcov H hH0 hHV (x, T) ∈ U ∧
        H (T, F x) ∈ Metric.ball (F (liftDef hFc hcov H hH0 hHV (x, t))) δ := by
      refine ((continuous_liftDef_curve hFc hFp hfin hcov H hH0 hHA hHV x).continuousAt.eventually_mem
        (hUo.mem_nhds hzU)).and ?_
      have : ContinuousAt (fun T : I => H (T, F x)) t :=
        (H.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      refine this.eventually_mem (Metric.isOpen_ball.mem_nhds ?_)
      rw [liftDef_spec hFc hFp hfin hcov H hH0 hHA hHV]
      exact Metric.mem_ball_self hδ
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hc1
    have hJsub : Metric.closedBall t (ε / 2) ⊆ Metric.ball t ε :=
      Metric.closedBall_subset_ball (half_lt_self hε)
    have hJn : Metric.closedBall t (ε / 2) ∈ 𝓝 t := Metric.closedBall_mem_nhds t (half_pos hε)
    obtain ⟨T₀, hT₀J, hT₀1⟩ : ∃ T₀ ∈ Metric.closedBall t (ε / 2), T₀ < 1 := by
      rcases lt_or_eq_of_le (I_le_one t) with ht | rfl
      · exact ⟨t, Metric.mem_closedBall_self (half_pos hε).le, ht⟩
      · obtain ⟨T₀, hJ, hlt⟩ := Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds hJn)
          self_mem_nhdsWithin : Metric.closedBall (1 : I) (ε / 2) ∩ Iio 1 ∈ 𝓝[<] (1 : I))
        exact ⟨T₀, hJ, hlt⟩
    have hseed : ∀ᶠ x' in 𝓝 x, liftDef hFc hcov H hH0 hHV (x', T₀) ∈ U := by
      have hca : ContinuousAt (fun x' => liftDef hFc hcov H hH0 hHV (x', T₀)) x :=
        ContinuousAt.comp (g := liftDef hFc hcov H hH0 hHV) (f := fun x' : X => (x', T₀))
          (continuousAt_liftDef hFc hA hcov H hH0 hHV x T₀ hx hT₀1)
          (continuous_id.prodMk continuous_const).continuousAt
      exact hca.eventually_mem (hUo.mem_nhds (hball (hJsub hT₀J)).1)
    have hev := eventually_curve_subset hFc hFp hfin hcov H hH0 hHA hHV x _ hconn
      Metric.isClosed_closedBall.isCompact (isPreconnected_closedBall_I t _) hT₀J
      (fun T hT => (hball (hJsub hT)).2) hseed
    rw [nhds_prod_eq]
    exact mem_of_superset (prod_mem_prod hev hJn) fun q hq => hUN (hq.1 q.2 hq.2)

end Def

/-- **Lifting a deformation through a proper map with finite fibres.** Let `F : X → ℂ` be
continuous, with compact preimages of compact sets and finite fibres, and a covering over the
complement of a closed set `A`. A homotopy `H` of the identity of `ℂ` which fixes `A` pointwise
and maps `Aᶜ` into `Aᶜ` before time `1` lifts to a homotopy `K` of the identity of `X`, fixing
`F⁻¹ A` pointwise, with `F ∘ K = H ∘ F`. -/
theorem exists_lift_deformation (hFc : Continuous F)
    (hFp : ∀ K, IsCompact K → IsCompact (F ⁻¹' K)) (hfin : ∀ w, (F ⁻¹' {w}).Finite)
    {A : Set ℂ} (hA : IsClosed A) (hcov : IsCoveringMapOn F Aᶜ)
    (H : C(I × ℂ, ℂ)) (hH0 : ∀ y, H (0, y) = y) (hHA : ∀ t, ∀ a ∈ A, H (t, a) = a)
    (hHV : ∀ t : I, t < 1 → ∀ y ∉ A, H (t, y) ∉ A) :
    ∃ K : C(X × I, X), (∀ x, K (x, 0) = x) ∧ (∀ x T, F (K (x, T)) = H (T, F x)) ∧
      ∀ x T, F x ∈ A → K (x, T) = x :=
  ⟨⟨liftDef hFc hcov H hH0 hHV, continuous_liftDef hFc hFp hfin hA hcov H hH0 hHA hHV⟩,
    liftDef_zero hFc hcov H hH0 hHV, liftDef_spec hFc hFp hfin hcov H hH0 hHA hHV,
    liftDef_of_mem hFc hcov H hH0 hHV⟩

end PLaplaceGenus.GNIntegrate.StarHomotopy

#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.exists_isolating_nhd
#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.exists_tendsto_nhdsLT
#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.exists_lift_deformation
