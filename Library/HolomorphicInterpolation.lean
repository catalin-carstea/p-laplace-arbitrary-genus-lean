import HolomorphicInterpolationSeparation

/-!
# Lemma 4 (Finite interpolation)

On a connected Riemann surface `Y`, let `K` be compact with `Kᶜ` nonempty, covered by the chart
family `F`, `Ω ⊆ interior K` open and preconnected, `X ⊆ Ω` with `Ω \ X` nonempty. For finitely
many distinct points `p l ∈ X`, charts `jdx l` of the family at them, an order `m` and entire
functions `g l` (for instance the prescribed Taylor polynomials) in these charts, there is a
function `f` holomorphic on an open `V` with `X ⊆ V ⊆ Ω` such that in chart `jdx l` near the
coordinate `z_l` of `p l`,
`f = g l + (z - z_l)^(m+1) · h_l` with `h_l` analytic at `z_l`,
i.e. `f` has the prescribed Taylor polynomial of order `m` at every `p l`.

Proof (a variant of the paper's twisted solve, with the line bundle `O(-(m+1)P)` trivialized by
the function `W = ∏ G_l^(m+1)` of `exists_holomorphic_simpleZero`): with cutoffs `β_l = 1` near
`p l`, `b = ∑ β_l g_l`; then `∂̄ b` vanishes near the points, `σ = ∂̄ b / W` is a smooth
`(0,1)`-form, and `f = b - W · S σ`.

* `HolChartFamily.exists_holomorphic_jets` : Lemma 4.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

theorem differentiableAt_finset_prod {κ : Type*} {u : Finset κ} {g : κ → ℂ → ℂ} {z : ℂ}
    (h : ∀ i ∈ u, DifferentiableAt ℂ (g i) z) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ u, g i w) z := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

/-- A pushed coefficient supported in `T` vanishes near points whose image in `Y` avoids
`(chart i).symm '' T`. -/
theorem push_eventually_eq_zero [T2Space Y] {i j : ι} {T : Set ℂ} (hT : IsCompact T)
    (hTi : T ⊆ (F.chart i).target) {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hzT : (F.chart j).symm z ∉ (F.chart i).symm '' T) {q : ℂ → ℂ} (hq : support q ⊆ T)
    (r s : ℕ) : ∀ᶠ w in 𝓝 z, F.push r s i q j w = 0 := by
  have hc : ContinuousAt (F.chart j).symm z := (F.chart j).continuousAt_symm hz
  have hcl : IsClosed ((F.chart i).symm '' T) := (F.isCompact_symm_image hT hTi).isClosed
  filter_upwards [hc.eventually (hcl.isOpen_compl.mem_nhds hzT)] with w hw
  by_cases hwi : w ∈ F.overlap j i
  · rw [F.push_of_mem r s q hwi]
    have : q (F.transition j i w) = 0 := by
      by_contra h
      exact hw ⟨_, hq h, F.symm_transition hwi⟩
    rw [this, zero_mul, zero_mul]
  · exact F.push_of_notMem r s q hwi

theorem push_self_apply (r s : ℕ) {i : ι} {q : ℂ → ℂ} {z : ℂ} (hz : z ∈ (F.chart i).target)
    (hqz : q z = 0) : F.push r s i q i z = 0 := by
  rw [F.push_of_mem r s q (F.self_mem_overlap hz), F.transition_self hz, hqz, zero_mul, zero_mul]

theorem push_zero_zero_self {i : ι} {q : ℂ → ℂ} {z : ℂ} (hz : z ∈ (F.chart i).target) :
    F.push 0 0 i q i z = q z := by
  rw [F.push_of_mem 0 0 q (F.self_mem_overlap hz), F.transition_self hz]
  simp

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y]
  [Fintype ι]

/-- **Lemma 4 (Finite interpolation).** Prescribed jets of order `m` (given by entire functions
`g l` in the charts `jdx l`) at finitely many distinct points of `X` are attained by one function
holomorphic on a neighbourhood `V ⊆ Ω` of `X`. -/
theorem exists_holomorphic_jets {K Ω X : Set Y} (hK : IsCompact K) (hKc : (Kᶜ).Nonempty)
    (hF : F.covers K) (hΩ : IsOpen Ω) (hΩK : Ω ⊆ interior K) (hΩc : IsPreconnected Ω)
    (hXΩ : X ⊆ Ω) (hX : (Ω \ X).Nonempty) {n : ℕ} (p : Fin n → Y) (hp : Injective p)
    (hpX : ∀ l, p l ∈ X) (jdx : Fin n → ι) (hjdx : ∀ l, p l ∈ (F.chart (jdx l)).source) (m : ℕ)
    (g : Fin n → ℂ → ℂ) (hg : ∀ l, Differentiable ℂ (g l)) :
    ∃ (f : Y → ℂ) (V : Set Y), IsOpen V ∧ X ⊆ V ∧ V ⊆ Ω ∧ (∀ y ∈ V, F.HolAt f y) ∧
      ∀ l, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (F.chart (jdx l) (p l)) ∧
        ∀ᶠ z in 𝓝 (F.chart (jdx l) (p l)),
          f ((F.chart (jdx l)).symm z) = g l z + (z - F.chart (jdx l) (p l)) ^ (m + 1) * h z := by
  classical
  -- functions with a single simple zero at each point
  have hGex := fun l => exists_holomorphic_simpleZero hK hKc hF hΩ hΩK hΩc hXΩ hX (hpX l)
  choose G VG hVGo hXVG hVGΩ hGhol hGz hG0 using hGex
  set V : Set Y := Ω ∩ ⋂ l, VG l with hVdef
  have hVo : IsOpen V := hΩ.inter (isOpen_iInter_of_finite hVGo)
  have hXV : X ⊆ V := fun y hy => ⟨hXΩ hy, mem_iInter.2 fun l => hXVG l hy⟩
  have hVΩ : V ⊆ Ω := inter_subset_left
  have hVG : ∀ l, V ⊆ VG l := fun l y hy => mem_iInter.1 hy.2 l
  set W : Y → ℂ := fun y => ∏ l, G l y ^ (m + 1) with hWdef
  have hWhol : ∀ y ∈ V, F.HolAt W y := by
    intro y hy j hj
    have h := differentiableAt_finset_prod (u := Finset.univ)
      (g := fun l w => (G l ∘ (F.chart j).symm) w ^ (m + 1)) (z := F.chart j y)
      (fun l _ => (hGhol l y (hVG l hy) j hj).pow (m + 1))
    exact h
  have hW0 : ∀ y ∈ V, (∀ l, y ≠ p l) → W y ≠ 0 := by
    intro y hy hyp
    exact Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hG0 l y (hVG l hy) (hyp l))
  -- chart data
  set zc : Fin n → ℂ := fun l => F.chart (jdx l) (p l) with hzc
  have hzcT : ∀ l, zc l ∈ (F.chart (jdx l)).target := fun l =>
    (F.chart (jdx l)).map_source (hjdx l)
  have hszc : ∀ l, (F.chart (jdx l)).symm (zc l) = p l := fun l =>
    (F.chart (jdx l)).left_inv (hjdx l)
  set Pex : Fin n → Set Y := fun l => p '' {l' | l' ≠ l} with hPex
  have hPexc : ∀ l, IsClosed (Pex l) := fun l => ((Set.toFinite _).image p).isClosed
  have hpPex : ∀ l, p l ∉ Pex l := fun l ⟨l', hl', he⟩ => hl' (hp he)
  set O : Fin n → Set ℂ := fun l =>
    (F.chart (jdx l)).target ∩ (F.chart (jdx l)).symm ⁻¹' (V ∩ (Pex l)ᶜ) with hOdef
  have hOo : ∀ l, IsOpen (O l) := fun l =>
    (F.chart (jdx l)).continuousOn_symm.isOpen_inter_preimage (F.chart (jdx l)).open_target
      (hVo.inter (hPexc l).isOpen_compl)
  have hzO : ∀ l, zc l ∈ O l := fun l =>
    ⟨hzcT l, by rw [mem_preimage, hszc l]; exact ⟨hXV (hpX l), hpPex l⟩⟩
  have hcut := fun l => PLaplaceGenus.exists_cutoff (isCompact_singleton (x := zc l)) (hOo l)
    (singleton_subset_iff.2 (hzO l))
  choose β hβ hβc hβt U hU hzU hβU using hcut
  have hzU' : ∀ l, zc l ∈ U l := fun l => hzU l rfl
  have hUt : ∀ l, U l ⊆ tsupport (β l) := fun l => U_subset_tsupport (hβU l)
  have hβT : ∀ l, tsupport (β l) ⊆ (F.chart (jdx l)).target := fun l z hz => (hβt l hz).1
  -- the smooth function with the prescribed jets
  set ψ : Fin n → ℂ → ℂ := fun l z => β l z * g l z with hψdef
  have hψs : ∀ l, ContDiff ℝ ∞ (ψ l) := fun l =>
    (hβ l).mul (((hg l).contDiff (n := ∞)).restrict_scalars ℝ)
  have hψsupp : ∀ l, support (ψ l) ⊆ tsupport (β l) := fun l z hz =>
    subset_tsupport _ (left_ne_zero_of_mul hz)
  have hψc : ∀ l, HasCompactSupport (ψ l) := fun l => (hβc l).mono' (hψsupp l)
  have hψt : ∀ l, tsupport (ψ l) ⊆ tsupport (β l) := fun l =>
    closure_minimal (hψsupp l) (isClosed_tsupport _)
  set dψ : Fin n → ℂ → ℂ := fun l => dzbar (ψ l) with hdψdef
  have hdψU : ∀ l, ∀ z ∈ U l, dψ l z = 0 := by
    intro l z hz
    have hev : ψ l =ᶠ[𝓝 z] g l := Filter.eventually_of_mem ((hU l).mem_nhds hz) fun w hw => by
      simp [hψdef, hβU l hw]
    show dzbar (ψ l) z = 0
    rw [dzbar_congr hev]
    exact dzbar_eq_zero_of_differentiableAt ((hg l) z)
  have hdψsupp : ∀ l, support (dψ l) ⊆ tsupport (β l) ∩ (U l)ᶜ := by
    intro l z hz
    refine ⟨?_, fun h => hz (hdψU l z h)⟩
    by_contra h
    apply hz
    have : z ∉ tsupport (ψ l) := fun h' => h (hψt l h')
    show dzbar (ψ l) z = 0
    rw [dzbar_congr (notMem_tsupport_iff_eventuallyEq.1 this)]
    simp [dzbar]
  have hdψt : ∀ l, tsupport (dψ l) ⊆ tsupport (β l) ∩ (U l)ᶜ := fun l =>
    closure_minimal (hdψsupp l) ((isClosed_tsupport _).inter (hU l).isClosed_compl)
  -- the twisted form `∂̄ b / W`
  set φ : Fin n → ℂ → ℂ := fun l z => dψ l z * (W ((F.chart (jdx l)).symm z))⁻¹ with hφdef
  have hφsupp : ∀ l, support (φ l) ⊆ tsupport (β l) := fun l z hz =>
    ((hdψsupp l) (left_ne_zero_of_mul hz)).1
  have hφc : ∀ l, HasCompactSupport (φ l) := fun l => (hβc l).mono' (hφsupp l)
  have hφt : ∀ l, tsupport (φ l) ⊆ (F.chart (jdx l)).target := fun l =>
    (closure_minimal (hφsupp l) (isClosed_tsupport _)).trans (hβT l)
  have hWne_of : ∀ l, ∀ z ∈ tsupport (dψ l),
      W ((F.chart (jdx l)).symm z) ≠ 0 ∧ (F.chart (jdx l)).symm z ∈ V := by
    intro l z hz
    obtain ⟨hzβ, hzU⟩ := hdψt l hz
    obtain ⟨hzT, hzV, hzP⟩ := hβt l hzβ
    refine ⟨hW0 _ hzV fun l' h => ?_, hzV⟩
    by_cases hl : l' = l
    · subst hl
      apply hzU
      have : z = zc l' := by
        rw [← (F.chart (jdx l')).right_inv hzT, h]
      rw [this]; exact hzU' l'
    · exact hzP ⟨l', hl, h.symm⟩
  have hWsm : ∀ l, DifferentiableOn ℂ (W ∘ (F.chart (jdx l)).symm)
      ((F.chart (jdx l)).target ∩ (F.chart (jdx l)).symm ⁻¹' V) := fun l =>
    differentiableOn_comp_symm hWhol (jdx l)
  have hφs : ∀ l, ContDiff ℝ ∞ (φ l) := by
    intro l
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (dψ l)
    · obtain ⟨hWz, hzV⟩ := hWne_of l z hz
      have hzT : z ∈ (F.chart (jdx l)).target := hβT l (hdψt l hz).1
      have hopen : IsOpen ((F.chart (jdx l)).target ∩ (F.chart (jdx l)).symm ⁻¹' V) :=
        (F.chart (jdx l)).continuousOn_symm.isOpen_inter_preimage
          (F.chart (jdx l)).open_target hVo
      have hWc : ContDiffAt ℝ ∞ (W ∘ (F.chart (jdx l)).symm) z :=
        (((hWsm l).contDiffOn hopen (n := ∞)).contDiffAt
          (hopen.mem_nhds ⟨hzT, hzV⟩)).restrict_scalars ℝ
      exact (contDiff_dzbar (hψs l)).contDiffAt.mul (hWc.inv hWz)
    · refine (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hz)] with w hw
      simp [hφdef, hw]
  set σ : ι → ℂ → ℂ := ∑ l, F.push 0 1 (jdx l) (φ l) with hσdef
  have hσs : σ ∈ F.smoothFormSpace 0 1 :=
    Submodule.sum_mem _ fun l _ =>
      F.push_mem_smoothFormSpace 0 1 (hφc l) (hφt l) (hφs l).contDiffOn
  have hσapp : ∀ j z, σ j z = ∑ l, F.push 0 1 (jdx l) (φ l) j z := by
    intro j z; simp [hσdef, Finset.sum_apply]
  -- the correction
  obtain ⟨S, hSmem, hS⟩ := F.exists_dbar_rightInverse_differentiable hK hKc hF
  have hSσ := hS σ hσs.1 (fun i => (hσs.2 i).continuousOn.mono (F.coreSlice_subset_target K i))
    (fun i => ((hσs.2 i).of_le (by simp)).mono inter_subset_left)
  set v := S σ with hvdef
  have hv0 : v ∈ F.formSpace 0 0 := hSmem σ
  set b : Y → ℂ := fun y => ∑ l, F.chartExt (jdx l) (ψ l) y with hbdef
  set f : Y → ℂ := fun y => b y - W y * F.famFun v y with hfdef
  have hbcomp : ∀ j, ∀ z ∈ (F.chart j).target,
      (b ∘ (F.chart j).symm) z = ∑ l, F.push 0 0 (jdx l) (ψ l) j z := by
    intro j z hz
    simp only [Function.comp_apply, hbdef]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact F.ofFun_chartExt (ψ l) hz
  have hbev : ∀ j, ∀ z ∈ (F.chart j).target,
      b ∘ (F.chart j).symm =ᶠ[𝓝 z] fun w => ∑ l, F.push 0 0 (jdx l) (ψ l) j w := by
    intro j z hz
    exact Filter.eventually_of_mem ((F.chart j).open_target.mem_nhds hz) fun w hw =>
      hbcomp j w hw
  -- the key identity `W · σ = ∂̄ b`
  have hkey : ∀ j l, ∀ z ∈ (F.chart j).target, (F.chart j).symm z ∈ V →
      W ((F.chart j).symm z) * F.push 0 1 (jdx l) (φ l) j z =
        F.push 0 1 (jdx l) (dψ l) j z := by
    intro j l z hz _
    by_cases hzi : z ∈ F.overlap j (jdx l)
    · rw [F.push_of_mem 0 1 _ hzi, F.push_of_mem 0 1 _ hzi]
      set w := F.transition j (jdx l) z
      have hsw : (F.chart (jdx l)).symm w = (F.chart j).symm z := F.symm_transition hzi
      by_cases hw : dψ l w = 0
      · simp [hφdef, hw]
      · have hWw := (hWne_of l w (subset_tsupport _ hw)).1
        rw [hsw] at hWw
        simp only [hφdef, hsw]
        field_simp
    · rw [F.push_of_notMem 0 1 _ hzi, F.push_of_notMem 0 1 _ hzi, mul_zero]
  refine ⟨f, V, hVo, hXV, hVΩ, ?_, ?_⟩
  · -- holomorphy
    intro y hy
    obtain ⟨j, hj⟩ := F.exists_source_of_mem hF (interior_subset (hΩK (hVΩ hy)))
    refine F.holAt_of_chart hj ?_
    set z := F.chart j y
    have hz : z ∈ (F.chart j).target := (F.chart j).map_source hj
    have hzy : (F.chart j).symm z = y := (F.chart j).left_inv hj
    obtain ⟨hvd, hvz⟩ := hSσ j z hz (by rw [hzy]; exact hΩK (hVΩ hy))
    have hWd : DifferentiableAt ℂ (W ∘ (F.chart j).symm) z := hWhol y hy j hj
    have hψd : ∀ l, DifferentiableAt ℝ (F.push 0 0 (jdx l) (ψ l) j) z := fun l =>
      F.differentiableAt_push 0 0 (hψc l) ((hψt l).trans (hβT l)) hz
        fun _ => (hψs l).differentiable (by simp) _
    have hev : f ∘ (F.chart j).symm =ᶠ[𝓝 z] fun w =>
        (∑ l, F.push 0 0 (jdx l) (ψ l) j w) - (W ∘ (F.chart j).symm) w * v j w := by
      filter_upwards [hbev j z hz, F.famFun_comp_eventuallyEq hv0 hz] with w hw1 hw2
      simp only [Function.comp_apply, hfdef] at hw1 hw2 ⊢
      rw [← hw1, hw2]
    have hsumd : DifferentiableAt ℝ (fun w => ∑ l, F.push 0 0 (jdx l) (ψ l) j w) z :=
      DifferentiableAt.fun_sum fun l _ => hψd l
    have hprodd : DifferentiableAt ℝ (fun w => (W ∘ (F.chart j).symm) w * v j w) z :=
      (hWd.restrictScalars ℝ).mul hvd
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine differentiableAt_complex_of_dzbar_eq_zero (hsumd.sub hprodd) ?_
    change dzbar ((fun w => ∑ l, F.push 0 0 (jdx l) (ψ l) j w) -
      (fun w => (W ∘ (F.chart j).symm) w * v j w)) z = 0
    rw [dzbar_sub_of_differentiableAt hsumd hprodd, dzbar_mul (hWd.restrictScalars ℝ) hvd,
      dzbar_eq_zero_of_differentiableAt hWd, zero_mul, add_zero, hvz, hσapp,
      dzbar_sum (fun l _ => hψd l), Finset.mul_sum]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [F.dzbar_push (hψc l) ((hψt l).trans (hβT l)) hz
      fun _ => (hψs l).differentiable (by simp) _]
    simp only [Function.comp_apply]
    rw [hkey j l z hz (by rw [hzy]; exact hy)]
  · -- the jets
    intro l
    set j := jdx l
    set z0 := zc l
    change ∃ h : ℂ → ℂ, AnalyticAt ℂ h z0 ∧ ∀ᶠ z in 𝓝 z0,
      f ((F.chart j).symm z) = g l z + (z - z0) ^ (m + 1) * h z
    have hz0T := hzcT l
    have hsz0 : (F.chart j).symm z0 = p l := hszc l
    -- other cutoffs vanish near `p l`
    have hpT : ∀ l', l' ≠ l → (F.chart j).symm z0 ∉ (F.chart (jdx l')).symm '' tsupport (β l') := by
      rintro l' hl' ⟨w, hw, he⟩
      have := (hβt l' hw).2.2
      rw [he, hszc l] at this
      exact this ⟨l, Ne.symm hl', rfl⟩
    have hψ0 : ∀ l', l' ≠ l → ∀ᶠ w in 𝓝 z0, F.push 0 0 (jdx l') (ψ l') j w = 0 := fun l' hl' =>
      push_eventually_eq_zero (hβc l') (hβT l') hz0T (hpT l' hl') (hψsupp l') 0 0
    have hφ0 : ∀ l', l' ≠ l → ∀ᶠ w in 𝓝 z0, F.push 0 1 (jdx l') (φ l') j w = 0 := fun l' hl' =>
      push_eventually_eq_zero (hβc l') (hβT l') hz0T (hpT l' hl') (hφsupp l') 0 1
    have hψ0' : ∀ᶠ w in 𝓝 z0, ∀ l' ∈ Finset.univ.erase l,
        F.push 0 0 (jdx l') (ψ l') j w = 0 :=
      (Filter.eventually_all_finset _).2 fun l' hl' => hψ0 l' (Finset.ne_of_mem_erase hl')
    have hφ0' : ∀ᶠ w in 𝓝 z0, ∀ l' ∈ Finset.univ.erase l,
        F.push 0 1 (jdx l') (φ l') j w = 0 :=
      (Filter.eventually_all_finset _).2 fun l' hl' => hφ0 l' (Finset.ne_of_mem_erase hl')
    have hUT : U l ∩ (F.chart j).target ∈ 𝓝 z0 :=
      ((hU l).inter (F.chart j).open_target).mem_nhds ⟨hzU' l, hz0T⟩
    have hpV : p l ∈ V := hXV (hpX l)
    have hVT : (F.chart j).target ∩ (F.chart j).symm ⁻¹' V ∈ 𝓝 z0 :=
      ((F.chart j).continuousOn_symm.isOpen_inter_preimage (F.chart j).open_target
        hVo).mem_nhds ⟨hz0T, by rw [mem_preimage, hszc l]; exact hpV⟩
    -- `v j` is holomorphic near `z0`
    have hσ0 : ∀ᶠ w in 𝓝 z0, σ j w = 0 := by
      filter_upwards [hφ0', hUT] with w hw hwU
      rw [hσapp, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), Finset.sum_eq_zero hw,
        add_zero]
      exact push_self_apply 0 1 hwU.2 (by simp [hφdef, hdψU l w hwU.1])
    have hvhol : ∀ᶠ w in 𝓝 z0, DifferentiableAt ℂ (v j) w := by
      filter_upwards [hσ0, hVT, (F.chart j).open_target.mem_nhds hz0T,
        eventually_eventually_nhds.2 hσ0] with w hw hwV hwT _
      obtain ⟨hd, hdz⟩ := hSσ j w hwT (hΩK (hVΩ hwV.2))
      exact differentiableAt_complex_of_dzbar_eq_zero hd (by rw [hdz, hw])
    -- factorization of `W`
    set Gl := G l ∘ (F.chart j).symm with hGl
    have hGl0 : Gl z0 = 0 := by simp only [hGl, Function.comp_apply, hsz0, (hGz l).1]
    have hGlfac : ∀ w, Gl w = (w - z0) * dslope Gl z0 w := by
      intro w
      have := sub_smul_dslope Gl z0 w
      rw [hGl0, sub_zero, smul_eq_mul] at this
      exact this.symm
    set Wh : ℂ → ℂ := fun w => dslope Gl z0 w ^ (m + 1) *
      ∏ l' ∈ Finset.univ.erase l, G l' ((F.chart j).symm w) ^ (m + 1) with hWh
    have hWfac : ∀ w, W ((F.chart j).symm w) = (w - z0) ^ (m + 1) * Wh w := by
      intro w
      simp only [hWdef, hWh]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
      have : G l ((F.chart j).symm w) = (w - z0) * dslope Gl z0 w := hGlfac w
      rw [this, mul_pow]
      ring
    have hGld : DifferentiableOn ℂ Gl ((F.chart j).target ∩ (F.chart j).symm ⁻¹' V) :=
      differentiableOn_comp_symm (fun y hy => hGhol l y (hVG l hy)) j
    have hdsl : DifferentiableOn ℂ (dslope Gl z0) ((F.chart j).target ∩ (F.chart j).symm ⁻¹' V) :=
      (Complex.differentiableOn_dslope hVT).2 hGld
    set h : ℂ → ℂ := fun w => -(Wh w * v j w) with hhdef
    refine ⟨h, ?_, ?_⟩
    · refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      filter_upwards [hvhol, hVT, eventually_mem_nhds_iff.2 hVT] with w hwv hwV hwVn
      have h1 : DifferentiableAt ℂ (fun w => dslope Gl z0 w ^ (m + 1)) w :=
        (hdsl.differentiableAt hwVn).pow (m + 1)
      have h2 : DifferentiableAt ℂ
          (fun w => ∏ l' ∈ Finset.univ.erase l, G l' ((F.chart j).symm w) ^ (m + 1)) w :=
        differentiableAt_finset_prod fun l' _ =>
          ((differentiableOn_comp_symm (fun y hy => hGhol l' y (hVG l' hy)) j).differentiableAt
            hwVn).pow (m + 1)
      exact ((h1.mul h2).mul hwv).neg
    · filter_upwards [hψ0', hUT, F.famFun_comp_eventuallyEq hv0 hz0T] with w hw hwU hwv
      simp only [Function.comp_apply] at hwv
      have hb : b ((F.chart j).symm w) = g l w := by
        rw [← Function.comp_apply (f := b), hbcomp j w hwU.2,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ l), Finset.sum_eq_zero hw, add_zero,
          push_zero_zero_self hwU.2]
        simp [hψdef, hβU l hwU.1]
      have hwv' : F.famFun v ((F.chart j).symm w) = v j w := hwv
      simp only [hfdef, hb, hwv', hWfac w, hhdef]
      ring

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_holomorphic_jets
