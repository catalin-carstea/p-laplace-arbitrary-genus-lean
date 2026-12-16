import AnnihilatorWeylContinuous
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.PartitionOfUnity

/-!
# Annihilators of `∂̄` are holomorphic densities on `U`

The local densities on disks agree on overlaps (they represent the same functional), so they glue
to a holomorphic density `a` on `U`; with a continuous partition of unity, `ℓ f = ∫ a f` for every
bounded continuous `f` with compact support in `U`.
-/

open MeasureTheory Set Metric Function Filter Topology Complex TauCeti
open scoped BoundedContinuousFunction ContDiff

noncomputable section

namespace PLaplaceGenus

/-- Products with a function continuous on an open set containing the compact support are
integrable. -/
theorem integrable_mul_of_continuousOn {a g : ℂ → ℂ} {V : Set ℂ} (ha : ContinuousOn a V)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgV : tsupport g ⊆ V) :
    Integrable (fun z => a z * g z) := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (((ha.mono hgV).mul hg.continuousOn).integrableOn_compact hgc) fun z hz => ?_
  simp [image_eq_zero_of_notMem_tsupport hz]

/-- Two continuous densities representing the same functional on an open set agree there. -/
theorem eqOn_of_integral_mul_eq {a₁ a₂ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (h₁ : ContinuousOn a₁ V) (h₂ : ContinuousOn a₂ V)
    (h : ∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ V →
      ∫ z, a₁ z * f z = ∫ z, a₂ z * f z) :
    EqOn a₁ a₂ V := by
  have hae := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun z => a₁ z - a₂ z) ((h₁.sub h₂).locallyIntegrableOn hV.measurableSet)
    (fun g hg hgc hgV => by
      set gC : ℂ → ℂ := fun z => ((g z : ℝ) : ℂ) with hgC
      have hgCc : Continuous gC := continuous_ofReal.comp hg.continuous
      have hgCs : HasCompactSupport gC := hgc.comp_left ofReal_zero
      have hgCV : tsupport gC ⊆ V := (closure_mono fun z hz => by
        rw [mem_support] at hz ⊢; intro h'; exact hz (by simp [hgC, h'])).trans hgV
      have e : ∀ z, g z • (a₁ z - a₂ z) = a₁ z * gC z - a₂ z * gC z := fun z => by
        rw [Complex.real_smul]; ring
      simp only [e]
      rw [integral_sub (integrable_mul_of_continuousOn h₁ hgCc hgCs hgCV)
        (integrable_mul_of_continuousOn h₂ hgCc hgCs hgCV)]
      exact sub_eq_zero.2 (h (annBCF gC hgCc hgCs) hgCs hgCV))
  have hae' : a₁ =ᵐ[volume.restrict V] a₂ := by
    rw [EventuallyEq, ae_restrict_iff' hV.measurableSet]
    filter_upwards [hae] with z hz hzV
    exact sub_eq_zero.1 (hz hzV)
  exact Measure.eqOn_open_of_ae_eq hae' hV h₁ h₂

/-- **(iv) Annihilators of `∂̄` are holomorphic densities.** Let `U ⊆ ℂ` be open and
`ℓ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ` vanish on `∂̄ v = (∂ₓ v + i ∂ᵧ v)/2` for every smooth `v` with compact
support in `U`. Then there is a holomorphic `a` on `U` with `ℓ f = ∫ a f` for every bounded
continuous `f` with compact support in `U`. -/
theorem exists_differentiableOn_density_of_annihilates_dbar (ℓ : (ℂ →ᵇ ℂ) →L[ℂ] ℂ) {U : Set ℂ}
    (hU : IsOpen U)
    (hℓ : ∀ v : ℂ → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
      ∀ g : ℂ →ᵇ ℂ, (∀ z, g z = conjWirtingerDeriv v z 1) → ℓ g = 0) :
    ∃ a : ℂ → ℂ, DifferentiableOn ℂ a U ∧
      ∀ f : ℂ →ᵇ ℂ, HasCompactSupport f → tsupport f ⊆ U → ℓ f = ∫ z, a z * f z := by
  classical
  have hR : ∀ z ∈ U, ∃ R > 0, closedBall z R ⊆ U := fun z hz => by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU z hz
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεU⟩
  choose! R hRpos hRU using hR
  set R' : ℂ → ℝ := fun z => if z ∈ U then R z else 1 with hR'
  have hR'pos : ∀ z, 0 < R' z := fun z => by
    by_cases hz : z ∈ U
    · simpa [hR', hz] using hRpos z hz
    · simp [hR', hz]
  have hR'U : ∀ z ∈ U, closedBall z (R' z) ⊆ U := fun z hz => by
    simpa [hR', hz] using hRU z hz
  let χ : ∀ z : ℂ, ContDiffBump z := fun z =>
    ⟨R' z / 2, R' z, half_pos (hR'pos z), half_lt_self (hR'pos z)⟩
  set B : ℂ → Set ℂ := fun z => ball z (R' z / 2) with hB
  have hBχ : ∀ z, B z = ball z (χ z).rIn := fun _ => rfl
  have hBU : ∀ z ∈ U, B z ⊆ U := fun z hz =>
    ball_subset_closedBall.trans ((closedBall_subset_closedBall
      (half_lt_self (hR'pos z)).le).trans (hR'U z hz))
  set loc : ℂ → ℂ → ℂ := fun z => annDensity ℓ (χ z) with hloc
  have hloch : ∀ z, DifferentiableOn ℂ (loc z) (B z) := fun z =>
    differentiableOn_annDensity ℓ (χ z)
  have hlocr : ∀ z ∈ U, ∀ f : ℂ →ᵇ ℂ, tsupport f ⊆ B z → ℓ f = ∫ w, loc z w * f w :=
    fun z hz f hf => annihilator_eq_integral ℓ hℓ (χ z) (hR'U z hz) f hf
  have hcons : ∀ z ∈ U, ∀ z' ∈ U, EqOn (loc z) (loc z') (B z ∩ B z') := by
    intro z hz z' hz'
    refine eqOn_of_integral_mul_eq (isOpen_ball.inter isOpen_ball)
      ((hloch z).continuousOn.mono inter_subset_left)
      ((hloch z').continuousOn.mono inter_subset_right) fun f _ hfV => ?_
    rw [← hlocr z hz f (hfV.trans inter_subset_left), ← hlocr z' hz' f (hfV.trans inter_subset_right)]
  set a : ℂ → ℂ := fun w => loc w w with ha
  have haloc : ∀ z ∈ U, EqOn a (loc z) (B z) := by
    intro z hz w hw
    have hwU : w ∈ U := hBU z hz hw
    exact hcons w hwU z hz ⟨mem_ball_self (half_pos (hR'pos w)), hw⟩
  have hdiff : DifferentiableOn ℂ a U := by
    intro z hz
    have hzB : B z ∈ 𝓝 z := isOpen_ball.mem_nhds (mem_ball_self (half_pos (hR'pos z)))
    have hev : loc z =ᶠ[𝓝 z] a := by
      filter_upwards [hzB] with w hw
      exact (haloc z hz hw).symm
    exact (((hloch z).differentiableAt hzB).congr_of_eventuallyEq hev.symm).differentiableWithinAt
  refine ⟨a, hdiff, fun f hfc hfU => ?_⟩
  -- finite cover of the support by disks and a subordinate partition of unity
  obtain ⟨t, ht⟩ := hfc.isCompact.elim_finite_subcover (fun i : tsupport f => B i)
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hR'pos x))⟩)
  set e := t.equivFin
  set ctr : Fin t.card → ℂ := fun k => ((e.symm k : t) : tsupport f) with hctr
  have hctrU : ∀ k, ctr k ∈ U := fun k => hfU ((e.symm k : t) : tsupport f).2
  have hcov : tsupport f ⊆ ⋃ k, B (ctr k) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨e ⟨i, hi⟩, by simpa [hctr] using hxi⟩
  obtain ⟨ρ, hρs, hρ1, -, hρc⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun k => isOpen_ball) hfc.isCompact hcov
  set p : Fin t.card → ℂ → ℂ := fun k z => ((ρ k z : ℝ) : ℂ) * f z with hp
  have hpc : ∀ k, Continuous (p k) := fun k =>
    (continuous_ofReal.comp (ρ k).continuous).mul f.continuous
  have hps : ∀ k, HasCompactSupport (p k) := fun k =>
    ((hρc k).comp_left ofReal_zero).mul_right
  have hpB : ∀ k, tsupport (p k) ⊆ B (ctr k) := fun k =>
    (closure_mono fun z hz => by
      rw [mem_support] at hz ⊢; intro h'; exact hz (by simp [hp, h'])).trans (hρs k)
  set q : Fin t.card → ℂ →ᵇ ℂ := fun k => annBCF (p k) (hpc k) (hps k) with hq
  have hfq : f = ∑ k, q k := by
    ext z
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [hq, annBCF_apply, hp]
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport f
    · have h1 := hρ1 hz
      simp only [Finset.sum_apply, Pi.one_apply] at h1
      rw [← ofReal_sum, h1, ofReal_one, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hqrep : ∀ k, ℓ (q k) = ∫ z, a z * q k z := by
    intro k
    rw [hlocr (ctr k) (hctrU k) (q k) (hpB k)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hw : w ∈ B (ctr k)
    · simp only [haloc (ctr k) (hctrU k) hw]
    · have : q k w = 0 := image_eq_zero_of_notMem_tsupport fun h' => hw (hpB k h')
      simp [this]
  have hqint : ∀ k, Integrable (fun z => a z * q k z) := fun k =>
    integrable_mul_of_continuousOn hdiff.continuousOn (hpc k) (hps k)
      ((hpB k).trans (hBU _ (hctrU k)))
  calc ℓ f = ∑ k, ℓ (q k) := by rw [← map_sum]; exact congrArg ℓ hfq
    _ = ∑ k, ∫ z, a z * q k z := Finset.sum_congr rfl fun k _ => hqrep k
    _ = ∫ z, ∑ k, a z * q k z := (integral_finsetSum _ fun k _ => hqint k).symm
    _ = ∫ z, a z * f z := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only
        rw [← Finset.mul_sum, DFunLike.congr_fun hfq z, FunLike.coe_sum, Finset.sum_apply]

#print axioms annihilator_eq_integral_of_contDiff
#print axioms differentiableOn_annDensity
#print axioms annihilator_eq_integral
#print axioms exists_differentiableOn_density_of_annihilates_dbar

end PLaplaceGenus
