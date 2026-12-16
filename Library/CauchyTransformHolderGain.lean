import CauchyTransformHolderNewton

/-!
# Local derivative gain for the planar Cauchy transforms

`DbarReg k g z` says that near `z`, `g = ∂̄ φ + ψ` with `φ, ψ` of class `C^(k+1)` at `z`.

* `contDiffAt_cauchyTransform_of_dbarReg` : **the Cauchy transform gains one derivative on
  `∂̄`-data**: for bounded, integrable, compactly supported `f` with `DbarReg k f z`, the Cauchy
  transform `L f` is `C^(k+1)` at `z`.
* `dbarReg_cauchyTransformConj` : for bounded, integrable, compactly supported `f` of class `C^k`
  on an open neighbourhood of `z` (`k = 0`: continuous), `DbarReg k (L̄ f) z`.
* closure properties: sums, products with `C^∞` functions, holomorphic changes of variables of
  `(0,1)`-coefficients (`DbarReg.comp_holo`).

Together: `L (m · L̄ f)` gains one derivative over `f`, the mechanism behind the interior
regularity of the exponential solutions.
-/

open MeasureTheory Set Metric Function Filter ComplexConjugate TauCeti
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

theorem natCast_add_one_ne_infty (k : ℕ) : ((k : WithTop ℕ∞) + 1) ≠ ∞ := by
  exact_mod_cast (ENat.natCast_ne_top (k + 1))

theorem natCast_le_infty (k : ℕ) : ((k : WithTop ℕ∞)) ≤ ∞ := by
  exact_mod_cast le_top

theorem natCast_add_one_le_infty (k : ℕ) : ((k : WithTop ℕ∞) + 1) ≤ ∞ := by
  exact_mod_cast le_top

theorem dzbar_eq_fun (f : ℂ → ℂ) :
    dzbar f = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + Complex.I * fderiv ℝ f w Complex.I) := by
  funext w; simp [dzbar, conjWirtingerDeriv_apply]

theorem contDiffAt_dzbar_succ {f : ℂ → ℂ} {z : ℂ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ (n + 1) f z) :
    ContDiffAt ℝ n (dzbar f) z := by
  rw [dzbar_eq_fun]
  have hd := hf.fderiv_right_succ
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))

theorem contDiffAt_dzbar_infty {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) {n : WithTop ℕ∞}
    (hn : n ≤ ∞) : ContDiffAt ℝ n (dzbar f) z := by
  have : ContDiffAt ℝ (∞ + 1) f z := hf.of_le (by simp)
  exact (contDiffAt_dzbar_succ this).of_le hn

/-! ### The class `DbarReg` -/

/-- Near `z`, `g = ∂̄ φ + ψ` with `φ, ψ` of class `C^(k+1)` at `z`. -/
def DbarReg (k : ℕ) (g : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ φ ψ : ℂ → ℂ, ContDiffAt ℝ (k + 1) φ z ∧ ContDiffAt ℝ (k + 1) ψ z ∧
    g =ᶠ[𝓝 z] fun w => dzbar φ w + ψ w

theorem DbarReg.of_contDiffAt {k : ℕ} {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ (k + 1) g z) :
    DbarReg k g z :=
  ⟨0, g, contDiffAt_const, hg, Eventually.of_forall fun w => by simp [dzbar]⟩

theorem DbarReg.congr {k : ℕ} {g g' : ℂ → ℂ} {z : ℂ} (hg : DbarReg k g z) (h : g =ᶠ[𝓝 z] g') :
    DbarReg k g' z := by
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := hg
  exact ⟨φ, ψ, hφ, hψ, h.symm.trans he⟩

theorem DbarReg.add {k : ℕ} {g g' : ℂ → ℂ} {z : ℂ} (hg : DbarReg k g z) (hg' : DbarReg k g' z) :
    DbarReg k (fun w => g w + g' w) z := by
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := hg
  obtain ⟨φ', ψ', hφ', hψ', he'⟩ := hg'
  refine ⟨fun w => φ w + φ' w, fun w => ψ w + ψ' w, hφ.add hφ', hψ.add hψ', ?_⟩
  have h1 := hφ.eventually (natCast_add_one_ne_infty k)
  have h2 := hφ'.eventually (natCast_add_one_ne_infty k)
  filter_upwards [he, he', h1, h2] with w hw hw' hw1 hw2
  have hd1 : DifferentiableAt ℝ φ w := hw1.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ φ' w := hw2.differentiableAt (by simp)
  rw [hw, hw', show (fun w => φ w + φ' w) = φ + φ' from rfl, dzbar_add hd1 hd2]
  ring

theorem DbarReg.zero {k : ℕ} {z : ℂ} : DbarReg k (fun _ => 0) z :=
  DbarReg.of_contDiffAt contDiffAt_const

theorem DbarReg.of_eventuallyEq_zero {k : ℕ} {g : ℂ → ℂ} {z : ℂ} (h : g =ᶠ[𝓝 z] 0) :
    DbarReg k g z :=
  DbarReg.zero.congr (h.symm.trans (Eventually.of_forall fun _ => rfl))

theorem DbarReg.sum {k : ℕ} {ι : Type*} (s : Finset ι) {g : ι → ℂ → ℂ} {z : ℂ}
    (hg : ∀ i ∈ s, DbarReg k (g i) z) : DbarReg k (fun w => ∑ i ∈ s, g i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (DbarReg.zero (k := k) (z := z))
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    refine (h1.add h2).congr (Eventually.of_forall fun w => ?_)
    simp [Finset.sum_insert ha]

theorem DbarReg.contDiffAt {k : ℕ} {g : ℂ → ℂ} {z : ℂ} (hg : DbarReg k g z) :
    ContDiffAt ℝ k g z := by
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := hg
  exact ((contDiffAt_dzbar_succ hφ).add (hψ.of_le (by simp))).congr_of_eventuallyEq he

/-- Products with `C^∞` multipliers: `m (∂̄ φ + ψ) = ∂̄ (m φ) + (m ψ - (∂̄ m) φ)`. -/
theorem DbarReg.mul_left {k : ℕ} {g m : ℂ → ℂ} {z : ℂ} (hm : ContDiffAt ℝ ∞ m z)
    (hg : DbarReg k g z) : DbarReg k (fun w => m w * g w) z := by
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := hg
  have hmk : ContDiffAt ℝ (k + 1) m z := hm.of_le (natCast_add_one_le_infty k)
  refine ⟨fun w => m w * φ w, fun w => m w * ψ w - dzbar m w * φ w, hmk.mul hφ,
    (hmk.mul hψ).sub ((contDiffAt_dzbar_infty hm (natCast_add_one_le_infty k)).mul hφ), ?_⟩
  have h1 := hφ.eventually (natCast_add_one_ne_infty k)
  have h2 := hmk.eventually (natCast_add_one_ne_infty k)
  filter_upwards [he, h1, h2] with w hw hw1 hw2
  have hd1 : DifferentiableAt ℝ φ w := hw1.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ m w := hw2.differentiableAt (by simp)
  rw [hw, dzbar_mul hd2 hd1]
  ring

/-- **Holomorphic change of variables** of a `(0,1)`-coefficient:
`(g ∘ τ) · conj τ'` with `g = ∂̄ φ + ψ` is `∂̄ (φ ∘ τ) + (ψ ∘ τ) conj τ'`. -/
theorem DbarReg.comp_holo {k : ℕ} {g τ : ℂ → ℂ} {z : ℂ} (hg : DbarReg k g (τ z))
    (hτd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ τ w) (hτ : ContDiffAt ℝ (k + 1) τ z)
    (hτ' : ContDiffAt ℝ (k + 1) (deriv τ) z) :
    DbarReg k (fun w => g (τ w) * conj (deriv τ w)) z := by
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := hg
  refine ⟨φ ∘ τ, fun w => ψ (τ w) * conj (deriv τ w), hφ.comp z hτ,
    (hψ.comp z hτ).mul (Complex.conjCLE.contDiff.contDiffAt.comp z hτ'), ?_⟩
  have hτc : Tendsto τ (𝓝 z) (𝓝 (τ z)) := hτ.continuousAt.tendsto
  have h1 := hτc.eventually (hφ.eventually (natCast_add_one_ne_infty k))
  have h2 := hτc.eventually he
  filter_upwards [h1, h2, hτd] with w hw1 hw2 hw3
  have hd1 : DifferentiableAt ℝ φ (τ w) := hw1.differentiableAt (by simp)
  rw [hw2, dzbar_comp hd1 hw3]
  ring

/-! ### Cutoffs -/

theorem contDiff_bump_mul {z : ℂ} (b : ContDiffBump z) {h : ℂ → ℂ} {n : WithTop ℕ∞}
    (hn : n ≤ ∞) (hh : ∀ w ∈ closedBall z b.rOut, ContDiffAt ℝ n h w) :
    ContDiff ℝ n fun w => (b w : ℂ) * h w := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ closedBall z b.rOut
  · have hbs : ContDiff ℝ ∞ (fun w => (b w : ℂ)) := Complex.ofRealCLM.contDiff.comp b.contDiff
    exact (hbs.contDiffAt.of_le hn).mul (hh x hx)
  · have hx' : x ∉ tsupport (b : ℂ → ℝ) := by rw [b.tsupport_eq]; exact hx
    have : (fun w => (b w : ℂ) * h w) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with w hw
      simp [hw]
    exact contDiffAt_const.congr_of_eventuallyEq this

theorem hasCompactSupport_bump_mul {z : ℂ} (b : ContDiffBump z) (h : ℂ → ℂ) :
    HasCompactSupport fun w => (b w : ℂ) * h w := by
  refine b.hasCompactSupport.mono ?_
  intro w hw h0
  apply hw
  simp [h0]

/-! ### The gain for the Cauchy transform -/

/-- **The Cauchy transform gains one derivative on `∂̄`-data.** -/
theorem contDiffAt_cauchyTransform_of_dbarReg {k : ℕ} {f : ℂ → ℂ} (hf : Integrable f)
    (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hc : HasCompactSupport f) {z : ℂ} (hreg : DbarReg k f z) :
    ContDiffAt ℝ (k + 1) (cauchyTransform f) z := by
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := hreg
  have hall : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ (k + 1) φ w ∧ ContDiffAt ℝ (k + 1) ψ w ∧
      f w = dzbar φ w + ψ w :=
    (hφ.eventually (natCast_add_one_ne_infty k)).and
      ((hψ.eventually (natCast_add_one_ne_infty k)).and he)
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hall
  let b : ContDiffBump z := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hcb : closedBall z b.rOut ⊆ ball z r := closedBall_subset_ball (by show r / 2 < r; linarith)
  set ρ : ℂ → ℂ := fun w => (b w : ℂ) with hρ
  have hρs : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hρ0' : ∀ w, w ∉ tsupport (b : ℂ → ℝ) → ρ =ᶠ[𝓝 w] 0 := by
    intro w hw
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hw] with x hx
    simp [hρ, hx]
  have hρ0 : ∀ w, w ∉ ball z r → ρ =ᶠ[𝓝 w] 0 := fun w hw =>
    hρ0' w (by rw [b.tsupport_eq]; exact fun h => hw (hcb h))
  have hK : IsCompact (tsupport (b : ℂ → ℝ)) := b.hasCompactSupport
  have hzero : ∀ (h : ℂ → ℂ) w, w ∉ tsupport (b : ℂ → ℝ) →
      (fun x => ρ x * h x) =ᶠ[𝓝 w] 0 := by
    intro h w hw
    filter_upwards [hρ0' w hw] with x hx
    simp [show ρ x = 0 from hx]
  set u : ℂ → ℂ := fun w => ρ w * φ w with hu
  set C : ℂ → ℂ := fun w => ρ w * ψ w - dzbar ρ w * φ w with hC
  have hu1 : ContDiff ℝ (k + 1) u := contDiff_bump_mul b (natCast_add_one_le_infty k) fun w hw => (hrs (hcb hw)).1
  have huc : HasCompactSupport u := hasCompactSupport_bump_mul b φ
  have hC1 : ContDiff ℝ (k + 1) C := by
    have h1 : ContDiff ℝ (k + 1) fun w => ρ w * ψ w :=
      contDiff_bump_mul b (natCast_add_one_le_infty k) fun w hw => (hrs (hcb hw)).2.1
    have h2 : ContDiff ℝ (k + 1) fun w => dzbar ρ w * φ w := by
      rw [contDiff_iff_contDiffAt]
      intro w
      by_cases hw : w ∈ ball z r
      · exact (contDiffAt_dzbar_infty hρs.contDiffAt (natCast_add_one_le_infty k)).mul (hrs hw).1
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        have hev := hρ0 w hw
        have : ∀ᶠ x in 𝓝 w, ρ =ᶠ[𝓝 x] 0 := hev.eventually_nhds
        filter_upwards [this] with x hx
        rw [dzbar_congr hx]
        simp [dzbar]
    exact h1.sub h2
  have hCc : HasCompactSupport C := by
    refine HasCompactSupport.intro hK fun w hw => ?_
    have hev := hρ0' w hw
    rw [hC]
    simp only
    rw [dzbar_congr hev, hev.self_of_nhds]
    simp [dzbar]
  have hduc : HasCompactSupport (dzbar u) := by
    refine HasCompactSupport.intro hK fun w hw => ?_
    rw [dzbar_congr (hzero φ w hw)]
    simp [dzbar]
  have hid : ∀ w, ρ w * f w = dzbar u w + C w := by
    intro w
    by_cases hw : w ∈ ball z r
    · obtain ⟨hw1, -, hw3⟩ := hrs hw
      have hd1 : DifferentiableAt ℝ φ w := hw1.differentiableAt (by simp)
      have hd2 : DifferentiableAt ℝ ρ w := hρs.contDiffAt.differentiableAt (by simp)
      rw [hw3, hu, dzbar_mul hd2 hd1, hC]
      ring
    · have hev := hρ0 w hw
      have hu0 : u =ᶠ[𝓝 w] 0 := by
        filter_upwards [hev] with x hx
        simp [hu, show ρ x = 0 from hx]
      rw [dzbar_congr hu0, hC]
      simp only
      rw [dzbar_congr hev, hev.self_of_nhds]
      simp [dzbar]
  set A : ℂ → ℂ := fun w => ρ w * f w with hA
  have hAeq : A = dzbar u + C := funext hid
  have hdu : Continuous (dzbar u) := by
    rw [dzbar_eq_fun]
    have := hu1.continuous_fderiv (by simp)
    fun_prop
  have hA0 : ContDiff ℝ 0 A := by
    rw [contDiff_zero, hAeq]; exact hdu.add hC1.continuous
  have hAc : HasCompactSupport A := hasCompactSupport_bump_mul b f
  have hLu : cauchyTransform (dzbar u) = u := by
    funext w
    exact huc.cauchyTransform_conjWirtingerDeriv (hu1.of_le (by simp)) w
  have hLA : cauchyTransform A = u + cauchyTransform C := by
    rw [hAeq, cauchyTransform_add hdu hduc hC1.continuous hCc, hLu]
  have hLC : ContDiff ℝ (k + 1) (cauchyTransform C) := by
    have := hCc.contDiff_cauchyTransform (n := ((k + 1 : ℕ) : ℕ∞)) (by exact_mod_cast hC1)
    exact_mod_cast this
  rw [cauchyTransform_split hf hb hc hA0 hAc, hLA]
  · refine (hu1.contDiffAt.add hLC.contDiffAt).add ?_
    set B : ℂ → ℂ := fun w => f w - A w with hBdef
    have hBi : Integrable B := hf.sub (hA0.continuous.integrable_of_hasCompactSupport hAc)
    have hz : z ∉ tsupport B := by
      rw [notMem_tsupport_iff_eventuallyEq]
      have : ∀ᶠ w in 𝓝 z, w ∈ ball z b.rIn := ball_mem_nhds z b.rIn_pos
      filter_upwards [this] with w hw
      have : b w = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hw)
      show f w - ρ w * f w = (0 : ℂ → ℂ) w
      simp only [hρ, this, Complex.ofReal_one, one_mul, sub_self, Pi.zero_apply]
    have hd := differentiableOn_cauchyTransform_compl_tsupport hBi
    have hopen : IsOpen (tsupport B)ᶜ := (isClosed_tsupport B).isOpen_compl
    have h3 : ContDiffOn ℂ (k + 1) (cauchyTransform B) (tsupport B)ᶜ := hd.contDiffOn hopen
    exact (h3.restrict_scalars ℝ).contDiffAt (hopen.mem_nhds hz)

/-! ### The gain for the conjugate Cauchy transform -/

/-- **`L̄ f` is `∂̄` of a `C^(k+1)` potential plus a smooth term** near every point where the
bounded compactly supported data `f` is `C^k`. -/
theorem dbarReg_cauchyTransformConj {k : ℕ} {f : ℂ → ℂ} (hf : Integrable f)
    (hb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hc : HasCompactSupport f) {V : Set ℂ} (hV : IsOpen V)
    (hs : ContDiffOn ℝ k f V) {z : ℂ} (hz : z ∈ V) : DbarReg k (cauchyTransformConj f) z := by
  obtain ⟨A, hA, hAc, hev, -⟩ := exists_smooth_split (n := (k : ℕ∞)) hc hV
    (by exact_mod_cast hs) hz
  have hA' : ContDiff ℝ k A := by exact_mod_cast hA
  set fc : ℂ → ℂ := fun w => conj (f w) with hfc
  set Ac : ℂ → ℂ := fun w => conj (A w) with hAcdef
  have hfci : Integrable fc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf
  have hfcb : ∃ C, ∀ w, ‖fc w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb; exact ⟨C, fun w => by simpa [hfc] using hC w⟩
  have hfcc : HasCompactSupport fc := hc.comp_left (g := conj) (map_zero _)
  have hAcs : ContDiff ℝ (k : ℕ∞) Ac := Complex.conjCLE.contDiff.comp hA
  have hAcc : HasCompactSupport Ac := hAc.comp_left (g := conj) (map_zero _)
  have hsplit := cauchyTransform_split hfci hfcb hfcc hAcs hAcc
  set B : ℂ → ℂ := fun w => fc w - Ac w with hB
  have hBi : Integrable B := hfci.sub (hAcs.continuous.integrable_of_hasCompactSupport hAcc)
  have hzB : z ∉ tsupport B := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hev] with w hw
    have : f w - A w = 0 := hw
    simp only [hB, hfc, hAcdef, Pi.zero_apply, ← map_sub, this, map_zero]
  refine ⟨newtonPot A, fun w => conj (cauchyTransform B w),
    (contDiff_newtonPot hA' hAc).contDiffAt, ?_, Eventually.of_forall fun w => ?_⟩
  · have hd := differentiableOn_cauchyTransform_compl_tsupport hBi
    have hopen : IsOpen (tsupport B)ᶜ := (isClosed_tsupport B).isOpen_compl
    have h3 : ContDiffOn ℂ (k + 1) (cauchyTransform B) (tsupport B)ᶜ := hd.contDiffOn hopen
    exact Complex.conjCLE.contDiff.contDiffAt.comp z
      ((h3.restrict_scalars ℝ).contDiffAt (hopen.mem_nhds hzB))
  · show cauchyTransformConj f w = dzbar (newtonPot A) w + conj (cauchyTransform B w)
    rw [dzbar_newtonPot hA.continuous hAc, cauchyTransformConj, cauchyTransformConj]
    rw [show (fun z => conj (f z)) = fc from rfl, hsplit, Pi.add_apply, map_add]

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffAt_cauchyTransform_of_dbarReg
#print axioms PLaplaceGenus.dbarReg_cauchyTransformConj
#print axioms PLaplaceGenus.DbarReg.comp_holo
#print axioms PLaplaceGenus.DbarReg.mul_left
