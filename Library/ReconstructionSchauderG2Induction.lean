import ReconstructionSchauderG2Tools

/-!
# Reconstruction, premise G2: reduction to the tangential `C^{2,γ}` regularity

`reconstructionFlatNondivergenceSchauderPremise_of_tangential` proves
`ReconstructionFlatNondivergenceSchauderPremise` (Gilbarg–Trudinger, Lemma 6.18 and Theorem
6.19, flat-boundary form) from its analytic core `ReconstructionFlatNondivergenceTangentialPremise`
(the case `k = 1`, tangential part: `∂₁u ∈ C^{2,γ}` near `q₀` when `a, f ∈ C^{1,γ}`), by the
classical induction on `k`:

* `k = 0` is the hypothesis `v ∈ C^{1,γ}`;
* `k = 1`: the premise gives `∂₁u ∈ C^{2,γ}`, hence `∂₁v ∈ C^{1,γ}` (`rb_tangential_column`), and
  the equation gives `∂₀v₀` (`rb_normal_from_equation`);
* `k + 2`: by the case `k + 1`, `v ∈ C^{k+2,γ}` on a patch `K₁`; the tangential derivative
  `w = ∂₁u` has gradient `∂₁v ∈ C^{1,γ}`, solves `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw = ∂₁f - ∑ᵢⱼ ∂₁aᵢⱼ ∂ᵢ∂ⱼu`
  (`rb_equation_tangential_derivative`), with right side in `C^{k+1,γ}`, and `w = ∂₁ψ` on the face
  (`rb_face_tangential`); the case `k + 1` applied to `w` gives `∂₁v ∈ C^{k+2,γ}`, and the
  equation gives `v ∈ C^{k+3,γ}` (`rb_normal_from_equation`).
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- **Tangential `C^{2,γ}` regularity up to a flat face** (general linear regularity, the
analytic core of Gilbarg–Trudinger Lemma 6.18 in its flat-boundary form, cf. the proof of GT
Theorem 6.19 and Problem 6.2): with `C^{1,γ}` coefficients and right side, a `C^{2,γ}` solution
`u` of `aⁱʲ ∂ᵢ∂ⱼ u = f` which equals a smooth `ψ` on the flat face has tangential derivative
`∂₁u ∈ C^{2,γ}` on some smaller patch. (Classically: the tangential difference quotients of `u`
solve equations of the same type with uniformly `C^{0,γ}` data and uniformly `C^{2,γ}` face
values; the boundary and interior Schauder estimates bound them uniformly in `C^{2,γ}`; and the
limit `h → 0` gives `∂₁u ∈ C^{2,γ}`.) The hypotheses are exactly those of
`ReconstructionFlatNondivergenceSchauderPremise` for `k = 1`. -/
def ReconstructionFlatNondivergenceTangentialPremise : Prop :=
  ∀ (γ : ℝ≥0), 0 < γ → γ < 1 → ∀ (q₀ : ChartPlane) (r : ℝ), 0 ≤ q₀ 0 → 0 < r →
  ∀ (a : ChartPlane → Mat₂) (f u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector),
    (∀ i j, RBHolderC γ (rrClosedPatch q₀ r) 1 ℝ (fun q => a q i j)) →
    (∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, η ≠ 0 → 0 < η ⬝ᵥ a q *ᵥ η) →
    RBHolderC γ (rrClosedPatch q₀ r) 1 ℝ f →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ q ∈ rrPatch q₀ r, ∑ i, ∑ j,
      a q i j * fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ i) j = f q) →
    ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧ RBHolderC γ (rrClosedPatch q₀ r') 2 ℝ (fun q => v q 1)

/-- `ReconstructionFlatNondivergenceSchauderPremise` at a fixed order `k`. -/
def RBFlatNondivergenceSchauderAt (k : ℕ) : Prop :=
  ∀ (γ : ℝ≥0), 0 < γ → γ < 1 → ∀ (q₀ : ChartPlane) (r : ℝ), 0 ≤ q₀ 0 → 0 < r →
  ∀ (a : ChartPlane → Mat₂) (f u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector),
    (∀ i j, RBHolderC γ (rrClosedPatch q₀ r) k ℝ (fun q => a q i j)) →
    (∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, η ≠ 0 → 0 < η ⬝ᵥ a q *ᵥ η) →
    RBHolderC γ (rrClosedPatch q₀ r) k ℝ f →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ q ∈ rrPatch q₀ r, ∑ i, ∑ j,
      a q i j * fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ i) j = f q) →
    ∃ r' : ℝ, 0 < r' ∧ RBHolderC γ (rrClosedPatch q₀ r') (k + 1) Covector v

theorem rb_a00_pos {a : ChartPlane → Mat₂} {S : Set ChartPlane}
    (hpos : ∀ q ∈ S, ∀ η : Covector, η ≠ 0 → 0 < η ⬝ᵥ a q *ᵥ η) :
    ∀ q ∈ S, 0 < a q 0 0 := by
  intro q hq
  have h := hpos q hq (Pi.single 0 1) (by simp)
  simpa [dotProduct_single, mulVec_single] using h

theorem rbFlatNondivergenceSchauderAt_zero : RBFlatNondivergenceSchauderAt 0 := by
  intro γ _ _ q₀ r _ hr a f u ψ v _ _ _ _ _ _ hv _ _
  exact ⟨r, hr, hv⟩

theorem rbFlatNondivergenceSchauderAt_one (hT : ReconstructionFlatNondivergenceTangentialPremise) :
    RBFlatNondivergenceSchauderAt 1 := by
  intro γ hγ hγ1 q₀ r hq₀ hr a f u ψ v ha hpos hf hψ hu hdu hv hface heq
  obtain ⟨r', hr', hr'r, hw⟩ :=
    hT γ hγ hγ1 q₀ r hq₀ hr a f u ψ v ha hpos hf hψ hu hdu hv hface heq
  have hsub := rrClosedPatch_mono q₀ hr'r
  have hU' := rb_uniqueDiffOn_rrClosedPatch hq₀ hr'
  have hdu' : ∀ q ∈ rrPatch q₀ r', DifferentiableAt ℝ u q ∧ chartDifferential u q = v q :=
    fun q hq => hdu q (rrPatch_mono q₀ hr'r hq)
  have hv' := hv.subset hsub hU'
  refine ⟨r', hr', rb_normal_from_equation hγ hγ1.le hq₀ hr'
    (fun i j => (ha i j).subset hsub hU') (fun q hq => rb_a00_pos hpos q (hsub hq))
    (hf.subset hsub hU') hdu' hv' (fun q hq => heq q (rrPatch_mono q₀ hr'r hq))
    (rb_tangential_column hγ hq₀ hr' hdu' hv' hw)⟩

theorem rbFlatNondivergenceSchauderAt_succ_succ (k : ℕ)
    (h : RBFlatNondivergenceSchauderAt (k + 1)) : RBFlatNondivergenceSchauderAt (k + 2) := by
  intro γ hγ hγ1 q₀ r hq₀ hr a f u ψ v ha hpos hf hψ hu hdu hv hface heq
  set K := rrClosedPatch q₀ r
  have hSu : UniqueDiffOn ℝ K := rb_uniqueDiffOn_rrClosedPatch hq₀ hr
  have hSc : Convex ℝ K := rb_convex_rrClosedPatch q₀ r
  have hSD := rb_dist_le_rrClosedPatch (q₀ := q₀) hr
  have hγ1' : γ ≤ 1 := hγ1.le
  -- Step 1: `v ∈ C^{k+2,γ}` on a patch `K₁`
  obtain ⟨r1', hr1', hv1'⟩ := h γ hγ hγ1 q₀ r hq₀ hr a f u ψ v
    (fun i j => (ha i j).le hSc hSD hγ1' (by omega)) hpos (hf.le hSc hSD hγ1' (by omega))
    hψ hu hdu hv hface heq
  set r1 := min r1' r
  have hr1 : 0 < r1 := lt_min hr1' hr
  have hr1r : r1 ≤ r := min_le_right _ _
  set K1 := rrClosedPatch q₀ r1
  set O1 := rrPatch q₀ r1
  have hK1K : K1 ⊆ K := rrClosedPatch_mono q₀ hr1r
  have hO1K1 : O1 ⊆ K1 := rrPatch_subset_rrClosedPatch q₀ r1
  have hO1 : IsOpen O1 := isOpen_rrPatch q₀ r1
  have hSu1 : UniqueDiffOn ℝ K1 := rb_uniqueDiffOn_rrClosedPatch hq₀ hr1
  have hSc1 : Convex ℝ K1 := rb_convex_rrClosedPatch q₀ r1
  have hSD1 := rb_dist_le_rrClosedPatch (q₀ := q₀) hr1
  have hv1 : RBHolderC γ K1 (k + 2) Covector v :=
    hv1'.subset (rrClosedPatch_mono q₀ (min_le_left _ _)) hSu1
  have hdu1 : ∀ q ∈ O1, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q :=
    fun q hq => hdu q (rrPatch_mono q₀ hr1r hq)
  have hv11 : RBHolderC γ K1 1 Covector v := hv1.le hSc1 hSD1 hγ1' (by omega)
  have hK1n : ∀ q ∈ O1, K1 ∈ 𝓝 q := fun q hq => mem_of_superset (hO1.mem_nhds hq) hO1K1
  have hKn : ∀ q ∈ O1, K ∈ 𝓝 q := fun q hq => mem_of_superset (hK1n q hq) hK1K
  set Dv := fderivWithin ℝ v K1
  have hvD : ∀ q ∈ O1, HasFDerivAt v (Dv q) q := fun q hq =>
    (hv1.2.1 q (hO1K1 hq)).hasFDerivWithinAt.hasFDerivAt (hK1n q hq)
  have hDv : RBHolderC γ K1 (k + 1) (ChartPlane →L[ℝ] Covector) Dv := hv1.2.2
  have hvc1 : ContinuousOn v K1 := (hv1.contDiffOn hSu1 hγ).continuousOn
  have hsym := rb_sym_closedPatch hγ hq₀ hr1 hdu1 hv11
  -- Step 2: the tangential derivative `w = ∂₁u` on the patch `K₂`
  set r2 := r1 / 2
  have hr2 : 0 < r2 := by positivity
  have hr21 : r2 < r1 := by simp only [r2]; linarith
  set K2 := rrClosedPatch q₀ r2
  set O2 := rrPatch q₀ r2
  have hK2K1 : K2 ⊆ K1 := rrClosedPatch_mono q₀ hr21.le
  have hO2O1 : O2 ⊆ O1 := rrPatch_mono q₀ hr21.le
  have hK2K : K2 ⊆ K := hK2K1.trans hK1K
  have hSu2 : UniqueDiffOn ℝ K2 := rb_uniqueDiffOn_rrClosedPatch hq₀ hr2
  have hSc2 : Convex ℝ K2 := rb_convex_rrClosedPatch q₀ r2
  have hSD2 := rb_dist_le_rrClosedPatch (q₀ := q₀) hr2
  set ψ' : ChartPlane → ℝ := fun q => fderivWithin ℝ ψ K1 q (e 1)
  have hψ1 : ContDiffOn ℝ ∞ ψ K1 := hψ.mono hK1K
  have hψ' : ContDiffOn ℝ ∞ ψ' K1 :=
    (hψ1.fderivWithin hSu1 (by simp)).clm_apply contDiffOn_const
  set v' : ChartPlane → Covector := fun q => Dv q (e 1)
  have hv'1 : RBHolderC γ K1 1 Covector v' :=
    (hDv.le hSc1 hSD1 hγ1' (by omega)).clm hSu1 (ContinuousLinearMap.apply ℝ Covector (e 1))
  -- the data of the differentiated equation
  set df1 : ChartPlane → ℝ := fun q => fderivWithin ℝ f K q (e 1)
  set da1 : ChartPlane → Fin 2 → Fin 2 → ℝ := fun q i j =>
    fderivWithin ℝ (fun x => a x i j) K q (e 1)
  set f' : ChartPlane → ℝ := fun q => df1 q - ∑ i, ∑ j, da1 q i j * Dv q (e i) j
  have hmul : ∀ g g' : ChartPlane → ℝ, RBHolderC γ K2 (k + 1) ℝ g →
      RBHolderC γ K2 (k + 1) ℝ g' → RBHolderC γ K2 (k + 1) ℝ (fun q => g q * g' q) :=
    fun g g' hg hg' => RBHolderC.bilinear hSu2 hSc2 hSD2 hγ1' (ContinuousLinearMap.mul ℝ ℝ) hg hg'
  have hdf1 : RBHolderC γ K2 (k + 1) ℝ df1 :=
    (hf.2.2.subset hK2K hSu2).clm hSu2 (ContinuousLinearMap.apply ℝ ℝ (e 1))
  have hda1 : ∀ i j, RBHolderC γ K2 (k + 1) ℝ (fun q => da1 q i j) := fun i j =>
    ((ha i j).2.2.subset hK2K hSu2).clm hSu2 (ContinuousLinearMap.apply ℝ ℝ (e 1))
  have hDvij : ∀ i j, RBHolderC γ K2 (k + 1) ℝ (fun q => Dv q (e i) j) := fun i j =>
    (hDv.subset hK2K1 hSu2).clm hSu2
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
        (ContinuousLinearMap.apply ℝ Covector (e i)))
  have hf' : RBHolderC γ K2 (k + 1) ℝ f' := by
    refine (hdf1.sub hSu2 ((((hmul _ _ (hda1 0 0) (hDvij 0 0)).add hSu2
      (hmul _ _ (hda1 0 1) (hDvij 0 1))).add hSu2
      ((hmul _ _ (hda1 1 0) (hDvij 1 0)).add hSu2 (hmul _ _ (hda1 1 1) (hDvij 1 1)))))).congr
      (fun q _ => ?_)
    simp only [f', Fin.sum_univ_two]
  -- the differentiated equation on `O₁`
  have hderiv := rb_equation_tangential_derivative hO1
    (Da := fun x i j => fderivWithin ℝ (fun y => a y i j) K x)
    (Df := fun x => fderivWithin ℝ f K x)
    (fun x hx i j => ((ha i j).2.1 x (hK1K (hO1K1 hx))).hasFDerivWithinAt.hasFDerivAt (hKn x hx))
    (fun x hx => (hf.2.1 x (hK1K (hO1K1 hx))).hasFDerivWithinAt.hasFDerivAt (hKn x hx))
    (((hv1.contDiffOn hSu1 hγ).mono hO1K1).of_le (by norm_cast; omega))
    (fun x hx => heq x (rrPatch_mono q₀ hr1r hx))
  have heq' : ∀ q ∈ O2, ∑ i, ∑ j,
      a q i j * fderiv ℝ v' q (EuclideanSpace.basisFun (Fin 2) ℝ i) j = f' q := by
    intro q hq
    have hq1 := hO2O1 hq
    have hv'eq : v' =ᶠ[𝓝 q] fun x => fderiv ℝ v x (e 1) := by
      filter_upwards [hO1.mem_nhds hq1] with x hx
      simp only [v', (hvD x hx).fderiv]
    rw [hv'eq.fderiv_eq, hderiv q hq1]
    simp only [f', df1, da1, (hvD q hq1).fderiv]
  have hdu' : ∀ q ∈ O2, DifferentiableAt ℝ (fun x => v x 1) q ∧
      chartDifferential (fun x => v x 1) q = v' q := by
    intro q hq
    have hq1 := hO2O1 hq
    have hd : HasFDerivAt (fun x => v x 1)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp (Dv q)) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp q
        (hvD q hq1)
    refine ⟨hd.differentiableAt, ?_⟩
    funext i
    simp only [chartDifferential, hd.fderiv, v', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    fin_cases i
    · exact (hsym q (hO1K1 hq1)).symm
    · rfl
  have hface' : ∀ q ∈ K2, q 0 = 0 → v q 1 = ψ' q :=
    rb_face_tangential hq₀ hr1 (hu.mono hK1K) hdu1 hvc1
      (hψ1.differentiableOn (by simp)) (fun q hq hq0 => hface q (hK1K hq) hq0) hr21
  obtain ⟨r3', hr3', hw3'⟩ := h γ hγ hγ1 q₀ r2 hq₀ hr2 a f' (fun x => v x 1) ψ' v'
    (fun i j => ((ha i j).le hSc hSD hγ1' (by omega)).subset hK2K hSu2)
    (fun q hq => hpos q (hK2K hq)) hf' (hψ'.mono hK2K1)
    ((continuous_apply 1).comp_continuousOn (hvc1.mono hK2K1)) hdu'
    (hv'1.subset hK2K1 hSu2) hface' heq'
  -- Step 3: the normal derivative from the equation
  set r3 := min r3' r2
  have hr3 : 0 < r3 := lt_min hr3' hr2
  have hr32 : r3 ≤ r2 := min_le_right _ _
  set K3 := rrClosedPatch q₀ r3
  have hK3K2 : K3 ⊆ K2 := rrClosedPatch_mono q₀ hr32
  have hK3K1 : K3 ⊆ K1 := hK3K2.trans hK2K1
  have hK3K : K3 ⊆ K := hK3K1.trans hK1K
  have hSu3 : UniqueDiffOn ℝ K3 := rb_uniqueDiffOn_rrClosedPatch hq₀ hr3
  have hw3 : RBHolderC γ K3 (k + 2) Covector v' :=
    hw3'.subset (rrClosedPatch_mono q₀ (min_le_left _ _)) hSu3
  have hO3 : rrPatch q₀ r3 ⊆ rrPatch q₀ r := rrPatch_mono q₀ (hr32.trans (hr21.le.trans hr1r))
  refine ⟨r3, hr3, rb_normal_from_equation hγ hγ1' hq₀ hr3
    (fun i j => (ha i j).subset hK3K hSu3) (fun q hq => rb_a00_pos hpos q (hK3K hq))
    (hf.subset hK3K hSu3) (fun q hq => hdu q (hO3 hq)) (hv.subset hK3K hSu3)
    (fun q hq => heq q (hO3 hq)) (hw3.congr fun q hq => ?_)⟩
  simp only [v', Dv]
  rw [fderivWithin_subset hK3K1 (hSu3 q hq) (hv1.2.1 q (hK3K1 hq))]

theorem rbFlatNondivergenceSchauderAt_of_tangential
    (hT : ReconstructionFlatNondivergenceTangentialPremise) :
    ∀ k, RBFlatNondivergenceSchauderAt k
  | 0 => rbFlatNondivergenceSchauderAt_zero
  | 1 => rbFlatNondivergenceSchauderAt_one hT
  | k + 2 => rbFlatNondivergenceSchauderAt_succ_succ k
      (rbFlatNondivergenceSchauderAt_of_tangential hT (k + 1))

/-- **G2 from its tangential core.** -/
theorem reconstructionFlatNondivergenceSchauderPremise_of_tangential
    (hT : ReconstructionFlatNondivergenceTangentialPremise) :
    ReconstructionFlatNondivergenceSchauderPremise :=
  fun k => rbFlatNondivergenceSchauderAt_of_tangential hT k

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_a00_pos
#print axioms PLaplaceGenus.rbFlatNondivergenceSchauderAt_one
#print axioms PLaplaceGenus.rbFlatNondivergenceSchauderAt_succ_succ
#print axioms PLaplaceGenus.reconstructionFlatNondivergenceSchauderPremise_of_tangential
