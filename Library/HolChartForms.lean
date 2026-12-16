import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Forms on a Riemann surface as families of chart coefficients

Let `Y` be a complex one-dimensional manifold (`ChartedSpace ℂ Y` with holomorphic
transitions, `IsManifold 𝓘(ℂ, ℂ) 1 Y`, which is inferred from `IsManifold 𝓘(ℂ, ℂ) ⊤ Y`).

* `HolChartFamily Y ι` : a family of atlas charts `chart i` with compact coordinate cores
  `core i ⊆ (chart i).target`. Its transitions `transition i j = chart j ∘ (chart i).symm` are
  holomorphic on the open overlap `overlap i j` (`differentiableOn_transition`).
* `HolChartFamily.covers F X` and `HolChartFamily.exists_covers` : every compact set is covered by
  the interiors of the cores of a finite family.
* `formSpace F p q` : coefficient families `a : ι → ℂ → ℂ` of `(p, q)`-forms
  `a i dz^p dz̄^q`, i.e. on overlaps
  `a i z = a j (τ z) * (τ' z) ^ p * conj (τ' z) ^ q`, `τ = transition i j`.
  `smoothFormSpace F p q` adds `C^∞` regularity of each coefficient on its chart target.
* `dz`, `dzbar` : the scalar Wirtinger derivatives `∂/∂z`, `∂/∂z̄` (values at `1` of
  `TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`), with the holomorphic chain rules
  `dz_comp`, `dzbar_comp`.
* `HolChartFamily.dbar` : `∂̄`, smooth `(0,0)` → smooth `(0,1)`, and
  `HolChartFamily.del` : `∂`, smooth `(0,1)` → smooth `(1,1)`, as `ℂ`-linear maps.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-! ### Scalar Wirtinger derivatives and the holomorphic chain rule -/

/-- The Wirtinger derivative `∂f/∂z` of a function of one complex variable. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := wirtingerDeriv f z 1

/-- The conjugate Wirtinger derivative `∂f/∂z̄` of a function of one complex variable. -/
def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ := conjWirtingerDeriv f z 1

theorem fderiv_eq_wirtingerPartsCLM_dz_dzbar (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ f z = wirtingerPartsCLM (dz f z) (dzbar f z) :=
  fderiv_eq_wirtingerPartsCLM f z

/-- If the real derivative has Wirtinger parts `a, b`, then `∂f = a` and `∂̄f = b`. -/
theorem dz_dzbar_of_fderiv_eq {f : ℂ → ℂ} {z a b : ℂ}
    (h : fderiv ℝ f z = wirtingerPartsCLM a b) : dz f z = a ∧ dzbar f z = b := by
  rw [fderiv_eq_wirtingerPartsCLM_dz_dzbar] at h
  exact wirtingerPartsCLM_inj.1 h

/-- Real derivative of `f ∘ τ` for a holomorphic `τ`. -/
theorem fderiv_comp_holomorphic {f τ : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (τ z))
    (hτ : DifferentiableAt ℂ τ z) :
    fderiv ℝ (f ∘ τ) z =
      wirtingerPartsCLM (deriv τ z * dz f (τ z)) (conj (deriv τ z) * dzbar f (τ z)) := by
  have hτR : HasFDerivAt τ ((fderiv ℂ τ z).restrictScalars ℝ) z :=
    hτ.hasFDerivAt.restrictScalars ℝ
  rw [(hf.hasFDerivAt.comp z hτR).fderiv, hτ.hasDerivAt.hasFDerivAt.fderiv]
  ext1 v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    fderiv_eq_wirtingerPartsCLM_dz_dzbar, wirtingerPartsCLM_apply, smul_eq_mul, map_mul]
  ring

/-- **Chain rule for `∂`** through a holomorphic map: `∂(f ∘ τ) = τ' · (∂f) ∘ τ`. -/
theorem dz_comp {f τ : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (τ z))
    (hτ : DifferentiableAt ℂ τ z) : dz (f ∘ τ) z = deriv τ z * dz f (τ z) :=
  (dz_dzbar_of_fderiv_eq (fderiv_comp_holomorphic hf hτ)).1

/-- **Chain rule for `∂̄`** through a holomorphic map: `∂̄(f ∘ τ) = conj τ' · (∂̄f) ∘ τ`. -/
theorem dzbar_comp {f τ : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (τ z))
    (hτ : DifferentiableAt ℂ τ z) : dzbar (f ∘ τ) z = conj (deriv τ z) * dzbar f (τ z) :=
  (dz_dzbar_of_fderiv_eq (fderiv_comp_holomorphic hf hτ)).2

theorem hasFDerivAt_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    HasFDerivAt (fun w => conj (g w)) (wirtingerPartsCLM 0 (conj (deriv g z))) z := by
  have h := (conjCLE.hasFDerivAt (x := g z)).comp z
    (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  refine h.congr_fderiv ?_
  ext1 v
  simp

/-- The conjugate of a holomorphic function is antiholomorphic: `∂(conj g) = 0`. -/
theorem dz_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    dz (fun w => conj (g w)) z = 0 :=
  (dz_dzbar_of_fderiv_eq (hasFDerivAt_conj_comp hg).fderiv).1

/-- `∂̄(conj g) = conj g'` for holomorphic `g`. -/
theorem dzbar_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    dzbar (fun w => conj (g w)) z = conj (deriv g z) :=
  (dz_dzbar_of_fderiv_eq (hasFDerivAt_conj_comp hg).fderiv).2

/-- Product rule for `∂`. -/
theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w * g w) z = f z * dz g z + dz f z * g z := by
  simpa only [dz, smul_eq_mul] using wirtingerDeriv_smul_apply hf hg (1 : ℂ)

/-- Product rule for `∂̄`. -/
theorem dzbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dzbar (fun w => f w * g w) z = f z * dzbar g z + dzbar f z * g z := by
  simpa only [dzbar, smul_eq_mul] using conjWirtingerDeriv_smul_apply hf hg (1 : ℂ)

theorem dz_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dz (f + g) z = dz f z + dz g z := by
  simp [dz, wirtingerDeriv_add hf hg]

theorem dzbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dzbar (f + g) z = dzbar f z + dzbar g z := by
  simp [dzbar, conjWirtingerDeriv_add hf hg]

theorem dz_const_smul {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    dz (c • f) z = c * dz f z := by
  have h1 : DifferentiableAt ℝ (fun _ : ℂ => c) z := differentiableAt_const _
  have := dz_mul h1 hf
  have h0 : dz (fun _ : ℂ => c) z = 0 := by
    simp [dz]
  rw [h0, zero_mul, add_zero] at this
  simpa [Pi.smul_def, smul_eq_mul] using this

theorem dzbar_const_smul {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    dzbar (c • f) z = c * dzbar f z := by
  have h1 : DifferentiableAt ℝ (fun _ : ℂ => c) z := differentiableAt_const _
  have := dzbar_mul h1 hf
  have h0 : dzbar (fun _ : ℂ => c) z = 0 := by
    simp [dzbar]
  rw [h0, zero_mul, add_zero] at this
  simpa [Pi.smul_def, smul_eq_mul] using this

theorem dz_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  simp only [dz, h.wirtingerDeriv_eq]

theorem dzbar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : dzbar f z = dzbar g z := by
  simp only [dzbar, h.conjWirtingerDeriv_eq]

/-- `∂̄f` of a `C^∞` function on an open set is `C^∞` there. -/
theorem contDiffOn_dzbar {f : ℂ → ℂ} {s : Set ℂ} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (dzbar f) s :=
  hf.conjWirtingerDeriv_apply_of_isOpen hs (by simp) 1

/-- `∂f` of a `C^∞` function on an open set is `C^∞` there. -/
theorem contDiffOn_dz {f : ℂ → ℂ} {s : Set ℂ} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (dz f) s := by
  have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z 1) s :=
    (hf.fderiv_of_isOpen hs (by simp)).clm_apply contDiffOn_const
  refine (h1.sub (contDiffOn_dzbar hf hs)).congr fun z _ => ?_
  simp only [PLaplaceGenus.dz, PLaplaceGenus.dzbar]
  rw [← wirtingerDeriv_add_conjWirtingerDeriv f z 1]
  ring

/-! ### Finite holomorphic chart families -/

/-- A family of atlas charts of the Riemann surface `Y`, each with a compact core in its
coordinate image. -/
structure HolChartFamily (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y] (ι : Type*) where
  /-- The charts. -/
  chart : ι → OpenPartialHomeomorph Y ℂ
  chart_mem_atlas : ∀ i, chart i ∈ atlas ℂ Y
  /-- Compact coordinate cores. -/
  core : ι → Set ℂ
  isCompact_core : ∀ i, IsCompact (core i)
  core_subset_target : ∀ i, core i ⊆ (chart i).target

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-- The coordinate change `chart j ∘ (chart i).symm`, from chart `i` to chart `j`. -/
def transition (i j : ι) : ℂ → ℂ := fun z => F.chart j ((F.chart i).symm z)

/-- The coordinate overlap in chart `i`: the open set where `transition i j` is a genuine
coordinate change. -/
def overlap (i j : ι) : Set ℂ := (F.chart i).target ∩ (F.chart i).symm ⁻¹' (F.chart j).source

theorem isOpen_overlap (i j : ι) : IsOpen (F.overlap i j) :=
  (F.chart i).isOpen_inter_preimage_symm (F.chart j).open_source

theorem overlap_subset_target (i j : ι) : F.overlap i j ⊆ (F.chart i).target :=
  inter_subset_left

theorem transition_mem_target {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) :
    F.transition i j z ∈ (F.chart j).target :=
  (F.chart j).map_source hz.2

theorem symm_transition {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) :
    (F.chart j).symm (F.transition i j z) = (F.chart i).symm z :=
  (F.chart j).left_inv hz.2

theorem transition_self {i : ι} {z : ℂ} (hz : z ∈ (F.chart i).target) :
    F.transition i i z = z :=
  (F.chart i).right_inv hz

/-- The transition maps of a family of atlas charts are holomorphic on the overlaps. -/
theorem differentiableOn_transition [IsManifold 𝓘(ℂ, ℂ) 1 Y] (i j : ι) :
    DifferentiableOn ℂ (F.transition i j) (F.overlap i j) := by
  have h := (contDiffGroupoid 1 𝓘(ℂ, ℂ)).compatible (F.chart_mem_atlas i) (F.chart_mem_atlas j)
  have h1 : ContDiffOn ℂ 1 ((F.chart i).symm ≫ₕ F.chart j)
      ((F.chart i).symm ≫ₕ F.chart j).source := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using h.1
  have h2 := h1.differentiableOn one_ne_zero
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans] at h2
  exact h2

theorem differentiableAt_transition [IsManifold 𝓘(ℂ, ℂ) 1 Y] {i j : ι} {z : ℂ}
    (hz : z ∈ F.overlap i j) : DifferentiableAt ℂ (F.transition i j) z :=
  (F.differentiableOn_transition i j).differentiableAt ((F.isOpen_overlap i j).mem_nhds hz)

theorem differentiableAt_deriv_transition [IsManifold 𝓘(ℂ, ℂ) 1 Y] {i j : ι} {z : ℂ}
    (hz : z ∈ F.overlap i j) : DifferentiableAt ℂ (deriv (F.transition i j)) z :=
  ((F.differentiableOn_transition i j).deriv (F.isOpen_overlap i j)).differentiableAt
    ((F.isOpen_overlap i j).mem_nhds hz)

/-! ### Covering a compact set -/

/-- The open subset of `Y` seen by the interior of the core of chart `i`. -/
def coreSet (i : ι) : Set Y := (F.chart i).symm '' interior (F.core i)

theorem isOpen_coreSet (i : ι) : IsOpen (F.coreSet i) := by
  have h := (F.chart i).symm.isOpen_image_source_inter (isOpen_interior (s := F.core i))
  have he : (F.chart i).symm.source ∩ interior (F.core i) = interior (F.core i) :=
    inter_eq_right.2 (interior_subset.trans (F.core_subset_target i))
  rwa [he] at h

theorem coreSet_subset_source (i : ι) : F.coreSet i ⊆ (F.chart i).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (F.chart i).map_target (F.core_subset_target i (interior_subset hz))

/-- The family covers `X` when the interiors of the cores do. -/
def covers (X : Set Y) : Prop := X ⊆ ⋃ i, F.coreSet i

end HolChartFamily

section Exists

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

private theorem exists_radius (x : Y) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target :=
  Metric.isOpen_iff.1 (chartAt ℂ x).open_target _ (mem_chart_target ℂ x)

/-- The chart at `x` with the closed ball of half the chosen radius as core. -/
private def pointCore (x : Y) : Set ℂ :=
  Metric.closedBall (chartAt ℂ x x) ((exists_radius x).choose / 2)

private theorem pointCore_subset (x : Y) : pointCore x ⊆ (chartAt ℂ x).target := by
  obtain ⟨hr, hsub⟩ := (exists_radius x).choose_spec
  exact (Metric.closedBall_subset_ball (by linarith)).trans hsub

private theorem mem_pointCoreSet (x : Y) :
    x ∈ (chartAt ℂ x).symm '' interior (pointCore x) := by
  refine ⟨chartAt ℂ x x, ?_, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩
  have hr := (exists_radius x).choose_spec.1
  refine interior_mono Metric.ball_subset_closedBall ?_
  rw [Metric.isOpen_ball.interior_eq]
  exact Metric.mem_ball_self (by linarith)

/-- Every compact subset of `Y` is covered by a finite holomorphic chart family, indexed by a
finite set of points of `Y`. -/
theorem HolChartFamily.exists_covers {X : Set Y} (hX : IsCompact X) :
    ∃ (s : Finset Y) (F : HolChartFamily Y s), F.covers X := by
  let G : HolChartFamily Y Y :=
    { chart := fun x => chartAt ℂ x
      chart_mem_atlas := fun x => _root_.chart_mem_atlas ℂ x
      core := pointCore
      isCompact_core := fun x => isCompact_closedBall _ _
      core_subset_target := pointCore_subset }
  obtain ⟨s, -, hs⟩ := hX.elim_nhds_subcover G.coreSet
    (fun x _ => (G.isOpen_coreSet x).mem_nhds (mem_pointCoreSet x))
  let F : HolChartFamily Y s :=
    { chart := fun x => G.chart x
      chart_mem_atlas := fun x => G.chart_mem_atlas x
      core := fun x => G.core x
      isCompact_core := fun x => G.isCompact_core x
      core_subset_target := fun x => G.core_subset_target x }
  refine ⟨s, F, ?_⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hs hy)
  exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩

end Exists

/-! ### Coefficient families of `(p, q)`-forms -/

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-- Coefficient families of `(p, q)`-forms `a i dz^p dz̄^q`: on each overlap
`a i = (a j ∘ τ) · τ'^p · conj(τ')^q` with `τ = transition i j`. -/
def formSpace (p q : ℕ) : Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {a | ∀ i j z, z ∈ F.overlap i j →
    a i z = a j (F.transition i j z) * deriv (F.transition i j) z ^ p *
      conj (deriv (F.transition i j) z) ^ q}
  add_mem' {a b} ha hb i j z hz := by
    simp only [Pi.add_apply, ha i j z hz, hb i j z hz]
    ring
  zero_mem' i j z hz := by simp
  smul_mem' c a ha i j z hz := by
    simp only [Pi.smul_apply, smul_eq_mul, ha i j z hz]
    ring

theorem mem_formSpace {p q : ℕ} {a : ι → ℂ → ℂ} :
    a ∈ F.formSpace p q ↔ ∀ i j z, z ∈ F.overlap i j →
      a i z = a j (F.transition i j z) * deriv (F.transition i j) z ^ p *
        conj (deriv (F.transition i j) z) ^ q :=
  Iff.rfl

/-- The transformation law of a form at a point of an overlap. -/
theorem formSpace_law {p q : ℕ} (a : F.formSpace p q) {i j : ι} {z : ℂ}
    (hz : z ∈ F.overlap i j) :
    (a : ι → ℂ → ℂ) i z = (a : ι → ℂ → ℂ) j (F.transition i j z) *
      deriv (F.transition i j) z ^ p * conj (deriv (F.transition i j) z) ^ q :=
  a.2 i j z hz

/-- Products of coefficient families multiply bidegrees. In particular a `(p, q)`-form times a
function (`(0, 0)`-form) is a `(p, q)`-form. -/
theorem mul_mem_formSpace {p q p' q' : ℕ} {a b : ι → ℂ → ℂ} (ha : a ∈ F.formSpace p q)
    (hb : b ∈ F.formSpace p' q') : a * b ∈ F.formSpace (p + p') (q + q') := by
  intro i j z hz
  simp only [Pi.mul_apply, ha i j z hz, hb i j z hz, pow_add]
  ring

/-- The coefficient family of a function on `Y` (a `(0, 0)`-form). -/
def ofFun (f : Y → ℂ) : ι → ℂ → ℂ := fun i z => f ((F.chart i).symm z)

theorem ofFun_mem (f : Y → ℂ) : F.ofFun f ∈ F.formSpace 0 0 := by
  intro i j z hz
  simp only [ofFun, pow_zero, mul_one]
  rw [F.symm_transition hz]

/-- Smooth coefficient families: forms whose coefficients are `C^∞` on their chart targets. -/
def smoothFormSpace (p q : ℕ) : Submodule ℂ (ι → ℂ → ℂ) where
  carrier := {a | a ∈ F.formSpace p q ∧ ∀ i, ContDiffOn ℝ ∞ (a i) (F.chart i).target}
  add_mem' ha hb := ⟨(F.formSpace p q).add_mem ha.1 hb.1, fun i => (ha.2 i).add (hb.2 i)⟩
  zero_mem' := ⟨(F.formSpace p q).zero_mem, fun _ => contDiffOn_const⟩
  smul_mem' c _ ha := ⟨(F.formSpace p q).smul_mem c ha.1, fun i => (ha.2 i).const_smul c⟩

theorem mem_smoothFormSpace {p q : ℕ} {a : ι → ℂ → ℂ} :
    a ∈ F.smoothFormSpace p q ↔
      a ∈ F.formSpace p q ∧ ∀ i, ContDiffOn ℝ ∞ (a i) (F.chart i).target :=
  Iff.rfl

theorem smoothFormSpace_le (p q : ℕ) : F.smoothFormSpace p q ≤ F.formSpace p q :=
  fun _ ha => ha.1

theorem mul_mem_smoothFormSpace {p q p' q' : ℕ} {a b : ι → ℂ → ℂ}
    (ha : a ∈ F.smoothFormSpace p q) (hb : b ∈ F.smoothFormSpace p' q') :
    a * b ∈ F.smoothFormSpace (p + p') (q + q') :=
  ⟨F.mul_mem_formSpace ha.1 hb.1, fun i => (ha.2 i).mul (hb.2 i)⟩

/-- Multiplication of a smooth `(p, q)`-form by a smooth function, as a `ℂ`-linear map in the
form. -/
def mulFun {p q : ℕ} (f : F.smoothFormSpace 0 0) :
    F.smoothFormSpace p q →ₗ[ℂ] F.smoothFormSpace p q where
  toFun a := ⟨(f : ι → ℂ → ℂ) * a, by
    simpa using F.mul_mem_smoothFormSpace f.2 a.2⟩
  map_add' a b := by ext; simp [mul_add]
  map_smul' c a := by ext; simp; ring

@[simp]
theorem coe_mulFun_apply {p q : ℕ} (f : F.smoothFormSpace 0 0) (a : F.smoothFormSpace p q)
    (i : ι) (z : ℂ) :
    ((F.mulFun f a : F.smoothFormSpace p q) : ι → ℂ → ℂ) i z =
      (f : ι → ℂ → ℂ) i z * (a : ι → ℂ → ℂ) i z :=
  rfl

/-! ### The operators `∂̄` and `∂` -/

theorem differentiableAt_of_smooth {p q : ℕ} {a : ι → ℂ → ℂ} (ha : a ∈ F.smoothFormSpace p q)
    {i : ι} {z : ℂ} (hz : z ∈ (F.chart i).target) : DifferentiableAt ℝ (a i) z :=
  ((ha.2 i).contDiffAt ((F.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)

/-- Coefficients of `∂̄a`: `∂a_i/∂z̄` on the chart target, `0` outside. -/
def dbarCoeff (a : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  fun i => (F.chart i).target.indicator (dzbar (a i))

/-- Coefficients of `∂a`: `∂a_i/∂z` on the chart target, `0` outside. -/
def delCoeff (a : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  fun i => (F.chart i).target.indicator (dz (a i))

theorem dbarCoeff_of_mem (a : ι → ℂ → ℂ) {i : ι} {z : ℂ} (hz : z ∈ (F.chart i).target) :
    F.dbarCoeff a i z = dzbar (a i) z :=
  indicator_of_mem hz _

theorem delCoeff_of_mem (a : ι → ℂ → ℂ) {i : ι} {z : ℂ} (hz : z ∈ (F.chart i).target) :
    F.delCoeff a i z = dz (a i) z :=
  indicator_of_mem hz _

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- `∂̄` maps smooth functions to smooth `(0,1)`-forms. -/
theorem dbarCoeff_mem {a : ι → ℂ → ℂ} (ha : a ∈ F.smoothFormSpace 0 0) :
    F.dbarCoeff a ∈ F.smoothFormSpace 0 1 := by
  refine ⟨fun i j z hz => ?_, fun i => ?_⟩
  · have hzi : z ∈ (F.chart i).target := F.overlap_subset_target i j hz
    have hτ := F.transition_mem_target hz
    rw [F.dbarCoeff_of_mem a hzi, F.dbarCoeff_of_mem a hτ]
    have hev : a i =ᶠ[𝓝 z] a j ∘ F.transition i j :=
      Filter.eventually_of_mem ((F.isOpen_overlap i j).mem_nhds hz) fun w hw => by
        simpa using ha.1 i j w hw
    rw [dzbar_congr hev, dzbar_comp (F.differentiableAt_of_smooth ha hτ)
      (F.differentiableAt_transition hz)]
    ring
  · exact (contDiffOn_dzbar (ha.2 i) (F.chart i).open_target).congr fun z hz => F.dbarCoeff_of_mem a hz

/-- `∂` maps smooth `(0,1)`-forms to smooth `(1,1)`-forms. -/
theorem delCoeff_mem {a : ι → ℂ → ℂ} (ha : a ∈ F.smoothFormSpace 0 1) :
    F.delCoeff a ∈ F.smoothFormSpace 1 1 := by
  refine ⟨fun i j z hz => ?_, fun i => ?_⟩
  · have hzi : z ∈ (F.chart i).target := F.overlap_subset_target i j hz
    have hτ := F.transition_mem_target hz
    rw [F.delCoeff_of_mem a hzi, F.delCoeff_of_mem a hτ]
    have hev : a i =ᶠ[𝓝 z] fun w =>
        (a j ∘ F.transition i j) w * conj (deriv (F.transition i j) w) :=
      Filter.eventually_of_mem ((F.isOpen_overlap i j).mem_nhds hz) fun w hw => by
        simpa using ha.1 i j w hw
    have hT := F.differentiableAt_transition hz
    have hdT := F.differentiableAt_deriv_transition hz
    have hc : DifferentiableAt ℝ (a j ∘ F.transition i j) z :=
      (F.differentiableAt_of_smooth ha hτ).comp z (hT.restrictScalars ℝ)
    have hg : DifferentiableAt ℝ (fun w => conj (deriv (F.transition i j) w)) z :=
      (hasFDerivAt_conj_comp hdT).differentiableAt
    rw [dz_congr hev, dz_mul hc hg, dz_conj_comp hdT,
      dz_comp (F.differentiableAt_of_smooth ha hτ) hT]
    simp only [Function.comp_apply]
    ring
  · exact (contDiffOn_dz (ha.2 i) (F.chart i).open_target).congr fun z hz => F.delCoeff_of_mem a hz

/-- The operator `∂̄` from smooth functions to smooth `(0,1)`-forms. -/
def dbar : F.smoothFormSpace 0 0 →ₗ[ℂ] F.smoothFormSpace 0 1 where
  toFun a := ⟨F.dbarCoeff a, F.dbarCoeff_mem a.2⟩
  map_add' a b := by
    ext i z
    by_cases hz : z ∈ (F.chart i).target
    · simp only [Submodule.coe_add, Pi.add_apply, F.dbarCoeff_of_mem _ hz]
      exact dzbar_add (F.differentiableAt_of_smooth a.2 hz) (F.differentiableAt_of_smooth b.2 hz)
    · simp [dbarCoeff, indicator_of_notMem hz]
  map_smul' c a := by
    ext i z
    by_cases hz : z ∈ (F.chart i).target
    · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        F.dbarCoeff_of_mem _ hz]
      exact dzbar_const_smul (F.differentiableAt_of_smooth a.2 hz) c
    · simp [dbarCoeff, indicator_of_notMem hz]

/-- The operator `∂` from smooth `(0,1)`-forms to smooth `(1,1)`-forms. -/
def del : F.smoothFormSpace 0 1 →ₗ[ℂ] F.smoothFormSpace 1 1 where
  toFun a := ⟨F.delCoeff a, F.delCoeff_mem a.2⟩
  map_add' a b := by
    ext i z
    by_cases hz : z ∈ (F.chart i).target
    · simp only [Submodule.coe_add, Pi.add_apply, F.delCoeff_of_mem _ hz]
      exact dz_add (F.differentiableAt_of_smooth a.2 hz) (F.differentiableAt_of_smooth b.2 hz)
    · simp [delCoeff, indicator_of_notMem hz]
  map_smul' c a := by
    ext i z
    by_cases hz : z ∈ (F.chart i).target
    · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        F.delCoeff_of_mem _ hz]
      exact dz_const_smul (F.differentiableAt_of_smooth a.2 hz) c
    · simp [delCoeff, indicator_of_notMem hz]

@[simp]
theorem dbar_apply_of_mem (a : F.smoothFormSpace 0 0) {i : ι} {z : ℂ}
    (hz : z ∈ (F.chart i).target) :
    ((F.dbar a : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) i z = dzbar ((a : ι → ℂ → ℂ) i) z :=
  F.dbarCoeff_of_mem _ hz

@[simp]
theorem del_apply_of_mem (a : F.smoothFormSpace 0 1) {i : ι} {z : ℂ}
    (hz : z ∈ (F.chart i).target) :
    ((F.del a : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) i z = dz ((a : ι → ℂ → ℂ) i) z :=
  F.delCoeff_of_mem _ hz

theorem coe_dbar (a : F.smoothFormSpace 0 0) :
    ((F.dbar a : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) = F.dbarCoeff a :=
  rfl

theorem coe_del (a : F.smoothFormSpace 0 1) :
    ((F.del a : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) = F.delCoeff a :=
  rfl

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.dz_comp
#print axioms PLaplaceGenus.dzbar_comp
#print axioms PLaplaceGenus.HolChartFamily.differentiableOn_transition
#print axioms PLaplaceGenus.HolChartFamily.exists_covers
#print axioms PLaplaceGenus.HolChartFamily.ofFun_mem
#print axioms PLaplaceGenus.HolChartFamily.mul_mem_formSpace
#print axioms PLaplaceGenus.HolChartFamily.dbarCoeff_mem
#print axioms PLaplaceGenus.HolChartFamily.delCoeff_mem
#print axioms PLaplaceGenus.HolChartFamily.dbar
#print axioms PLaplaceGenus.HolChartFamily.del
