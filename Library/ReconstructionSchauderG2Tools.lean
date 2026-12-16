import ReconstructionSchauderG2Normal
import ReconstructionBootstrapTangential

/-!
# Reconstruction, premise G2: calculus tools for the induction on `k`

Elementary ingredients (ours) of the induction proving
`ReconstructionFlatNondivergenceSchauderPremise` from its tangential case:

* `rb_sym_closedPatch`: `∂₁v₀ = ∂₀v₁` on the closed patch for `v = ∇u ∈ C^{1,γ}`;
* `rb_tangential_column`: if moreover `∂₁u = v₁ ∈ C^{n+1,γ}`, then `∂₁v ∈ C^{n,γ}`;
* `rb_face_tangential`: on the flat face (strictly inside the ball) `∂₁u = ∂₁ψ`, when `u = ψ` on
  the face;
* `rb_equation_tangential_derivative`: the tangential derivative of the equation
  `∑ᵢⱼ aᵢⱼ ∂ᵢvⱼ = f` for `C²` fields `v`: `∑ᵢⱼ aᵢⱼ ∂ᵢ(∂₁v)ⱼ = ∂₁f - ∑ᵢⱼ ∂₁aᵢⱼ ∂ᵢvⱼ`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Symmetry of the mixed second derivatives of `u` on the closed patch. -/
theorem rb_sym_closedPatch {γ : ℝ≥0} (hγ : 0 < γ) {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0)
    (hr : 0 < r) {u : ChartPlane → ℝ} {v : ChartPlane → Covector}
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v) :
    ∀ q ∈ rrClosedPatch q₀ r, fderivWithin ℝ v (rrClosedPatch q₀ r) q (e 1) 0 =
      fderivWithin ℝ v (rrClosedPatch q₀ r) q (e 0) 1 := by
  set K := rrClosedPatch q₀ r
  set O := rrPatch q₀ r
  have hOK : O ⊆ K := rrPatch_subset_rrClosedPatch q₀ r
  have hO : IsOpen O := isOpen_rrPatch q₀ r
  have hKn : ∀ q ∈ O, K ∈ 𝓝 q := fun q hq => mem_of_superset (hO.mem_nhds hq) hOK
  obtain ⟨_, hvd, hDv⟩ := hv
  set Dv := fderivWithin ℝ v K
  have hDvc : ContinuousOn Dv K := by
    obtain ⟨_, C, hC⟩ := hDv
    exact hC.continuousOn hγ
  have hvD : ∀ q ∈ O, HasFDerivAt v (Dv q) q := fun q hq =>
    (hvd q (hOK hq)).hasFDerivWithinAt.hasFDerivAt (hKn q hq)
  set Dw : ChartPlane → ChartPlane →L[ℝ] ℝ := fun q =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp (Dv q)
  have hwD : ∀ q ∈ O, HasFDerivAt (fun x => v x 1) (Dw q) q := fun q hq =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp q (hvD q hq)
  have hDwc : ContinuousOn Dw K :=
    (ContinuousLinearMap.compL ℝ ChartPlane Covector ℝ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)).continuous.comp_continuousOn
      hDvc
  have hmix := rb_mixed_partial hO hdu hwD (hDwc.mono hOK)
  have hsymO : EqOn (fun q => Dv q (e 1) 0) (fun q => Dv q (e 0) 1) O := by
    intro q hq
    have h1 : HasLineDerivAt ℝ (fun x => v x 0) (Dv q (e 1) 0) q (e 1) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt.comp q
        (hvD q hq)).hasLineDerivAt (e 1)
    have := h1.unique (hmix q hq)
    simpa [Dw] using this
  have hcol : ∀ y : ChartPlane, ∀ i : Fin 2, ContinuousOn (fun q => Dv q y i) K := fun y i =>
    (continuous_apply i).comp_continuousOn (hDvc.clm_apply continuousOn_const)
  exact rb_eqOn_closedPatch hq₀ hr (hcol _ _) (hcol _ _) hsymO

/-- The column map `M ↦ (M e₀, M e₁)`. -/
def rbColumns : (ChartPlane →L[ℝ] ℝ) →L[ℝ] Covector :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.apply ℝ ℝ (e 0), ContinuousLinearMap.apply ℝ ℝ (e 1)]

theorem rbColumns_apply (M : ChartPlane →L[ℝ] ℝ) (i : Fin 2) : rbColumns M i = M (e i) := by
  fin_cases i <;> simp [rbColumns]

/-- If `∂₁u = v₁ ∈ C^{n+1,γ}` then `∂₁v ∈ C^{n,γ}`. -/
theorem rb_tangential_column {n : ℕ} {γ : ℝ≥0} (hγ : 0 < γ) {q₀ : ChartPlane} {r : ℝ}
    (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r) {u : ChartPlane → ℝ} {v : ChartPlane → Covector}
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v)
    (hw : RBHolderC γ (rrClosedPatch q₀ r) (n + 1) ℝ (fun q => v q 1)) :
    RBHolderC γ (rrClosedPatch q₀ r) n Covector
      (fun q => fderivWithin ℝ v (rrClosedPatch q₀ r) q (e 1)) := by
  set K := rrClosedPatch q₀ r
  have hSu : UniqueDiffOn ℝ K := rb_uniqueDiffOn_rrClosedPatch hq₀ hr
  have hsym := rb_sym_closedPatch hγ hq₀ hr hdu hv
  obtain ⟨_, hvd, _⟩ := hv
  obtain ⟨_, _, hDw⟩ := hw
  refine (hDw.clm hSu rbColumns).congr (fun q hq => ?_)
  have hd : HasFDerivWithinAt (fun x => v x 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (fderivWithin ℝ v K q)) K q :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt.comp_hasFDerivWithinAt
      q (hvd q hq).hasFDerivWithinAt
  rw [hd.fderivWithin (hSu q hq)]
  ext i
  rw [rbColumns_apply]
  fin_cases i
  · exact (hsym q hq).symm
  · rfl

/-- On the face, strictly inside the ball, the tangential derivative of `u` is that of `ψ`. -/
theorem rb_face_tangential {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    {u ψ : ChartPlane → ℝ} {v : ChartPlane → Covector}
    (hu : ContinuousOn u (rrClosedPatch q₀ r))
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hvc : ContinuousOn v (rrClosedPatch q₀ r))
    (hψ : DifferentiableOn ℝ ψ (rrClosedPatch q₀ r))
    (hface : ∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) {r' : ℝ} (hr' : r' < r) :
    ∀ q ∈ rrClosedPatch q₀ r', q 0 = 0 →
      v q 1 = fderivWithin ℝ ψ (rrClosedPatch q₀ r) q (e 1) := by
  intro q hq hq0
  set K := rrClosedPatch q₀ r
  have hqK : q ∈ K := rrClosedPatch_mono q₀ hr'.le hq
  have hU := rb_hasFDerivWithinAt_of_chartDifferential hq₀ hr hu hdu hvc q hqK
  have hP := (hψ q hqK).hasFDerivWithinAt
  set δ := r - r'
  have hδ : 0 < δ := sub_pos.2 hr'
  set ℓ : ℝ → ChartPlane := fun t => q + t • e 1
  have hℓ : ∀ t, HasDerivAt ℓ (e 1) t := fun t => by
    have := ((hasDerivAt_id t).smul_const (e 1)).const_add q
    rw [one_smul] at this
    exact this
  have hmem : ∀ t ∈ Ioo (-δ) δ, ℓ t ∈ K := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall]
      calc dist (ℓ t) q₀ ≤ dist (ℓ t) q + dist q q₀ := dist_triangle _ _ _
        _ = |t| + dist q q₀ := by rw [rb_dist_shift]
        _ ≤ δ + r' := add_le_add (abs_lt.2 ht).le hq.1
        _ = r := by ring
    · change 0 ≤ (q + t • e 1) 0
      rw [rb_shift_coord, hq0]
  have hface' : ∀ t ∈ Ioo (-δ) δ, u (ℓ t) = ψ (ℓ t) := fun t ht =>
    hface _ (hmem t ht) (by rw [rb_shift_coord, hq0])
  have hℓ0 : ℓ 0 = q := by simp [ℓ]
  have hnhds : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
  have h1 : HasDerivAt (u ∘ ℓ) (rbLin (v q) (e 1)) 0 :=
    (hU.comp_hasDerivWithinAt_of_eq (0 : ℝ) (hℓ 0).hasDerivWithinAt
      (fun t ht => hmem t ht) hℓ0.symm).hasDerivAt hnhds
  have h2 : HasDerivAt (ψ ∘ ℓ) (fderivWithin ℝ ψ K q (e 1)) 0 :=
    (hP.comp_hasDerivWithinAt_of_eq (0 : ℝ) (hℓ 0).hasDerivWithinAt
      (fun t ht => hmem t ht) hℓ0.symm).hasDerivAt hnhds
  have h1' : HasDerivAt (ψ ∘ ℓ) (rbLin (v q) (e 1)) 0 :=
    h1.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun t ht => (hface' t ht).symm)
  rw [← rbLin_apply_basis (v q) 1]
  exact h1'.unique h2

/-- **The tangential derivative of the equation.** -/
theorem rb_equation_tangential_derivative {O : Set ChartPlane} (hO : IsOpen O)
    {a : ChartPlane → Mat₂} {f : ChartPlane → ℝ} {v : ChartPlane → Covector}
    {Da : ChartPlane → Fin 2 → Fin 2 → (ChartPlane →L[ℝ] ℝ)} {Df : ChartPlane → ChartPlane →L[ℝ] ℝ}
    (ha : ∀ x ∈ O, ∀ i j, HasFDerivAt (fun y => a y i j) (Da x i j) x)
    (hf : ∀ x ∈ O, HasFDerivAt f (Df x) x) (hv : ContDiffOn ℝ 2 v O)
    (heq : ∀ x ∈ O, ∑ i, ∑ j, a x i j * fderiv ℝ v x (e i) j = f x) :
    ∀ q ∈ O, ∑ i, ∑ j, a q i j * fderiv ℝ (fun x => fderiv ℝ v x (e 1)) q (e i) j =
      Df q (e 1) - ∑ i, ∑ j, Da q i j (e 1) * fderiv ℝ v q (e i) j := by
  intro q hq
  have hvq : ContDiffAt ℝ 2 v q := hv.contDiffAt (hO.mem_nhds hq)
  have hsym := hvq.isSymmSndFDerivAt (by simp)
  have hD1 : DifferentiableAt ℝ (fderiv ℝ v) q :=
    (hvq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  set D2 := fderiv ℝ (fderiv ℝ v) q
  have hcomp : ∀ i j, HasFDerivAt (fun x => fderiv ℝ v x (e i) j)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
        (ContinuousLinearMap.apply ℝ Covector (e i))).comp D2) q := fun i j =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
      (ContinuousLinearMap.apply ℝ Covector (e i))).hasFDerivAt.comp q hD1.hasFDerivAt
  have hterm : ∀ i j, HasFDerivAt (fun x => a x i j * fderiv ℝ v x (e i) j)
      (a q i j • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
        (ContinuousLinearMap.apply ℝ Covector (e i))).comp D2) +
        fderiv ℝ v q (e i) j • Da q i j) q := fun i j =>
    (ha q hq i j).mul (hcomp i j)
  have hsum := (((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1)))
  have hsum' : HasFDerivAt f
      ((a q 0 0 • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
        (ContinuousLinearMap.apply ℝ Covector (e 0))).comp D2) +
        fderiv ℝ v q (e 0) 0 • Da q 0 0 +
       (a q 0 1 • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (ContinuousLinearMap.apply ℝ Covector (e 0))).comp D2) +
        fderiv ℝ v q (e 0) 1 • Da q 0 1)) +
      ((a q 1 0 • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
        (ContinuousLinearMap.apply ℝ Covector (e 1))).comp D2) +
        fderiv ℝ v q (e 1) 0 • Da q 1 0) +
       (a q 1 1 • (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
        (ContinuousLinearMap.apply ℝ Covector (e 1))).comp D2) +
        fderiv ℝ v q (e 1) 1 • Da q 1 1))) q := by
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hq] with x hx
    have := heq x hx
    simp only [Fin.sum_univ_two] at this
    rw [← this]
    simp only [Pi.add_apply]
  have huniq := congrArg (fun T => T (e 1)) ((hf q hq).unique hsum')
  have hv1 : ∀ i j, fderiv ℝ (fun x => fderiv ℝ v x (e 1)) q (e i) j = D2 (e 1) (e i) j := by
    intro i j
    have h := ((ContinuousLinearMap.apply ℝ Covector (e 1)).hasFDerivAt.comp q
      hD1.hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun x => fderiv ℝ v x (e 1)) q =
        (ContinuousLinearMap.apply ℝ Covector (e 1)).comp D2 := h
    rw [h']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [hsym (e i) (e 1)]
  simp only [Fin.sum_univ_two, hv1]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul] at huniq
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_sym_closedPatch
#print axioms PLaplaceGenus.rb_tangential_column
#print axioms PLaplaceGenus.rb_face_tangential
#print axioms PLaplaceGenus.rb_equation_tangential_derivative
