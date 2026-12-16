import GNStarGraphBuild
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm

/-!
# Star graphs over a proper map, V: smoothness of lifted rays

Near a point where a holomorphic `g` on a Riemann surface has multiplicity `m`, Tau Ceti's local
normal form (`TauCeti.RiemannSurface.exists_chart_sub_eq_pow_localMultiplicity`) writes
`g - g(p) = e^m` in a centred holomorphic chart `e`. Along a lift `ℓ` of the flat ray
`starSeg c₀ c`, either `m = 1` and `e ∘ ℓ = starSeg - const`, or `ℓ` sits over the tip and
`(e ∘ ℓ)^m = (1 - σ) (c₀ - c)`. The flat transition has a smooth `m`-th root of `1 - σ`
(`rootFlat`, built from `exp (-1/(m x)) ^ m = exp (-1/x)`), and a continuity argument on the
roots of unity shows `e ∘ ℓ = ζ · rootFlat m · wr` near the tip. Hence:

* `rootFlat`, `contDiff_rootFlat`, `rootFlat_pow`: a smooth `m`-th root of `1 - σ`.
* `contMDiffAt_symm_of_mem_maximalAtlas_real`: holomorphic charts have real smooth inverses.
* `contMDiffAt_lift_of_localNormalForm`: a continuous lift of a flat ray through a holomorphic
  map, at a parameter where the map has multiplicity one or the ray has reached its tip, is
  smooth there.
-/

noncomputable section
open Set Function Topology Filter TauCeti TauCeti.RiemannSurface
open scoped Manifold ContDiff

namespace PLaplaceGenus.GNIntegrate

section Root

/-- `exp (-1/(m x))` raised to `m` is `exp (-1/x)`. -/
theorem expNegInvGlue_mul_pow (m : ℕ) (hm : 0 < m) (x : ℝ) :
    expNegInvGlue (m * x) ^ m = expNegInvGlue x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx,
      expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hx),
      zero_pow hm.ne']
  · have hmx : 0 < (m : ℝ) * x := mul_pos (Nat.cast_pos.mpr hm) hx
    simp only [expNegInvGlue, not_le.mpr hx, not_le.mpr hmx, ite_false]
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp

/-- **A smooth `m`-th root of `1 - σ`.** -/
def rootFlat (m : ℕ) (u : ℝ) : ℝ :=
  expNegInvGlue (m * (1 - u)) *
    (expNegInvGlue u + expNegInvGlue (1 - u)) ^ (-(1 / (m : ℝ)))

theorem contDiff_rootFlat (m : ℕ) : ContDiff ℝ ∞ (rootFlat m) := by
  have h1 : ContDiff ℝ ∞ fun u : ℝ => expNegInvGlue (m * (1 - u)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have h2 : ContDiff ℝ ∞ fun u : ℝ => expNegInvGlue u + expNegInvGlue (1 - u) :=
    expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  exact h1.mul (h2.rpow_const_of_ne fun u => (Real.smoothTransition.pos_denom u).ne')

theorem rootFlat_pow (m : ℕ) (hm : 0 < m) (u : ℝ) :
    rootFlat m u ^ m = 1 - Real.smoothTransition u := by
  have hD := Real.smoothTransition.pos_denom u
  rw [rootFlat, mul_pow, expNegInvGlue_mul_pow m hm, ← Real.rpow_natCast
    ((expNegInvGlue u + expNegInvGlue (1 - u)) ^ (-(1 / (m : ℝ)))), ← Real.rpow_mul hD.le]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have : -(1 / (m : ℝ)) * m = -1 := by field_simp
  rw [this, Real.rpow_neg_one, Real.smoothTransition]
  field_simp
  ring

theorem rootFlat_of_one_le (m : ℕ) {u : ℝ} (hu : 1 ≤ u) : rootFlat m u = 0 := by
  rw [rootFlat, expNegInvGlue.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by linarith)), zero_mul]

theorem rootFlat_ne_zero (m : ℕ) (hm : 0 < m) {u : ℝ} (hu : u < 1) : rootFlat m u ≠ 0 := by
  intro h0
  have := rootFlat_pow m hm u
  rw [h0, zero_pow hm.ne'] at this
  exact (Real.smoothTransition.lt_one_of_lt_one hu).ne (by linarith)

/-- The flat ray minus its tip, as a power. -/
theorem starSeg_sub_tip (c₀ c : ℂ) (u : ℝ) :
    starSeg c₀ c u - c = ((1 - Real.smoothTransition u : ℝ) : ℂ) * (c₀ - c) := by
  simp only [starSeg, Complex.real_smul]
  push_cast
  ring

end Root

/-- **A continuous ratio of `m`-th roots is a constant root of unity.** -/
theorem exists_eq_const_mul_of_pow_eq {a r : ℝ → ℂ} {m : ℕ} (hm : 0 < m) {S : Set ℝ}
    (hS : IsPreconnected S) (ha : ContinuousOn a S) (hr : ContinuousOn r S)
    (hrne : ∀ u ∈ S, r u ≠ 0) (hpow : ∀ u ∈ S, a u ^ m = r u ^ m) :
    ∃ ζ : ℂ, ∀ u ∈ S, a u = ζ * r u := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨0, fun u hu => absurd hu (notMem_empty u)⟩
  have hwc : ContinuousOn (fun u => a u / r u) S := ha.div hr hrne
  have hT : {x : ℂ | x ^ m = 1}.Finite := by
    refine (Polynomial.nthRoots m (1 : ℂ)).toFinset.finite_toSet.subset fun x hx => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots hm).mpr hx
  have hwT : MapsTo (fun u => a u / r u) S {x : ℂ | x ^ m = 1} := by
    intro u hu
    change (a u / r u) ^ m = 1
    rw [div_pow, hpow u hu]
    exact div_self (pow_ne_zero m (hrne u hu))
  refine ⟨a u₀ / r u₀, fun u hu => ?_⟩
  have hconst := hS.constant_of_mapsTo hT.isDiscrete hwc hwT hu hu₀
  rw [← hconst]
  exact (div_mul_cancel₀ _ (hrne u hu)).symm

section Chart

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [IsManifold 𝓘(ℝ, ℂ) ∞ Y]

/-- **Holomorphic charts have real smooth inverses.** -/
theorem contMDiffAt_symm_of_mem_maximalAtlas_real {e : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y) {z : ℂ} (hz : z ∈ e.target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm z := by
  set y := e.symm z
  set c := chartAt ℂ y
  set T : Set ℂ := e.target ∩ e.symm ⁻¹' c.source
  have hT : IsOpen T := e.isOpen_inter_preimage_symm c.open_source
  have hzT : z ∈ T := ⟨hz, mem_chart_source ℂ y⟩
  have hsymm := contMDiffOn_symm_of_mem_maximalAtlas he
  have hd : DifferentiableOn ℂ (c ∘ e.symm) T := by
    intro w hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm w :=
      (hsymm.contMDiffAt (e.open_target.mem_nhds hw.1)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c (e.symm w) :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ y) hw.2
    exact (mdifferentiableAt_iff_differentiableAt.mp (h2.comp w h1)).differentiableWithinAt
  have hcd : ContDiffAt ℝ ∞ (c ∘ e.symm) z :=
    ((hd.contDiffOn hT).restrict_scalars ℝ).contDiffAt (hT.mem_nhds hzT)
  have hcs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm (c y) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt
      (c.open_target.mem_nhds (c.map_source (mem_chart_source ℂ y)))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c.symm ∘ (c ∘ e.symm)) z :=
    hcs.comp z hcd.contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hT.mem_nhds hzT] with w hw
  exact (c.left_inv hw.2).symm

/-- **Smoothness of a lifted flat ray.** Let `ℓ` be a continuous lift of `starSeg c₀ c`
(`c ≠ c₀`) through `g`, holomorphic and nonconstant near `ℓ t₀`. If `g` has multiplicity one at
`ℓ t₀` or the ray has reached its tip (`1 ≤ t₀`), then `ℓ` is smooth at `t₀`. -/
theorem contMDiffAt_lift_of_localNormalForm {g : Y → ℂ} {ℓ : ℝ → Y} (hℓ : Continuous ℓ)
    {c₀ c : ℂ} (hc : c ≠ c₀) (hgl : ∀ t, g (ℓ t) = starSeg c₀ c t) {t₀ : ℝ}
    (hg : ∀ᶠ y in 𝓝 (ℓ t₀), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y)
    (hne : ¬ EventuallyConst g (𝓝 (ℓ t₀)))
    (hm : localMultiplicity g (ℓ t₀) = 1 ∨ 1 ≤ t₀) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ ℓ t₀ := by
  obtain ⟨e, he, hpe, he0, -, hpow⟩ :=
    exists_chart_sub_eq_pow_localMultiplicity hg hne (univ_mem (f := 𝓝 (ℓ t₀)))
  set m := localMultiplicity g (ℓ t₀)
  have hmpos : 0 < m := (localMultiplicity_pos_iff hg).2 hne
  have hev : ∀ᶠ u in 𝓝 t₀, ℓ u ∈ e.source :=
    hℓ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hpe)
  have hkey : ∀ u, ℓ u ∈ e.source → e (ℓ u) ^ m = starSeg c₀ c u - starSeg c₀ c t₀ := by
    intro u hu
    rw [← hpow _ hu, hgl, hgl]
  -- a smooth expression for `e ∘ ℓ` near `t₀`
  have hz : ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ ∀ᶠ u in 𝓝 t₀, e (ℓ u) = z u := by
    by_cases hm1 : m = 1
    · refine ⟨fun u => starSeg c₀ c u - starSeg c₀ c t₀,
        (contDiff_starSeg c₀ c).sub contDiff_const, ?_⟩
      filter_upwards [hev] with u hu
      have := hkey u hu
      rwa [hm1, pow_one] at this
    have ht₀ : 1 ≤ t₀ := hm.resolve_left hm1
    have htip : starSeg c₀ c t₀ = c := starSeg_of_one_le c₀ c ht₀
    obtain ⟨wr, hwr⟩ := IsAlgClosed.exists_pow_nat_eq (c₀ - c) hmpos
    set r : ℝ → ℂ := fun u => (rootFlat m u : ℂ) * wr
    have hr : ContDiff ℝ ∞ r :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_rootFlat m)).mul contDiff_const
    have hrpow : ∀ u, r u ^ m = starSeg c₀ c u - c := by
      intro u
      simp only [r, mul_pow, hwr, ← Complex.ofReal_pow, rootFlat_pow m hmpos, starSeg_sub_tip]
    have hzero : ∀ u, 1 ≤ u → ℓ u ∈ e.source → e (ℓ u) = 0 := by
      intro u hu hus
      have := hkey u hus
      rw [htip, starSeg_of_one_le c₀ c hu, sub_self] at this
      exact pow_eq_zero_iff hmpos.ne' |>.mp this
    rcases eq_or_lt_of_le ht₀ with h1 | h1
    · -- at the tip: a constant root of unity
      subst h1
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      set S : Set ℝ := Ioo (1 - δ) 1
      have hS : ∀ u ∈ S, ℓ u ∈ e.source := fun u hu =>
        hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
      have hrne : ∀ u ∈ S, r u ≠ 0 := fun u hu =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (rootFlat_ne_zero m hmpos hu.2))
          (by rintro rfl; rw [zero_pow hmpos.ne'] at hwr; exact hc (sub_eq_zero.mp hwr.symm).symm)
      have hac : ContinuousOn (fun u => e (ℓ u)) S :=
        e.continuousOn.comp hℓ.continuousOn fun u hu => hS u hu
      obtain ⟨ζ, hζ⟩ := exists_eq_const_mul_of_pow_eq hmpos isPreconnected_Ioo hac
        hr.continuous.continuousOn hrne fun u hu => by rw [hkey u (hS u hu), htip, hrpow]
      refine ⟨fun u => ζ * r u, contDiff_const.mul hr, ?_⟩
      filter_upwards [Ioo_mem_nhds (show 1 - δ < 1 by linarith) (show 1 < 1 + δ by linarith)]
        with u hu
      rcases lt_or_ge u 1 with hu1 | hu1
      · exact hζ u ⟨hu.1, hu1⟩
      · have hus : ℓ u ∈ e.source :=
          hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
        rw [hzero u hu1 hus]
        simp [r, rootFlat_of_one_le m hu1]
    · -- beyond the tip: the lift is at the centre of the chart
      refine ⟨fun _ => 0, contDiff_const, ?_⟩
      filter_upwards [hev, Ioi_mem_nhds h1] with u hu hu1
      exact hzero u (le_of_lt hu1) hu
  obtain ⟨z, hzc, hzeq⟩ := hz
  have hzt₀ : z t₀ = e (ℓ t₀) := (hzeq.self_of_nhds).symm
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm (z t₀) := by
    rw [hzt₀]
    exact contMDiffAt_symm_of_mem_maximalAtlas_real he (e.map_source hpe)
  have hcomp : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (e.symm ∘ z) t₀ :=
    hsm.comp t₀ hzc.contMDiff.contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hzeq, hev] with u hu hus
  simp only [comp_apply, ← hu]
  exact (e.left_inv hus).symm

end Chart

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.expNegInvGlue_mul_pow
#print axioms PLaplaceGenus.GNIntegrate.contDiff_rootFlat
#print axioms PLaplaceGenus.GNIntegrate.rootFlat_pow
#print axioms PLaplaceGenus.GNIntegrate.contMDiffAt_symm_of_mem_maximalAtlas_real
#print axioms PLaplaceGenus.GNIntegrate.contMDiffAt_lift_of_localNormalForm
