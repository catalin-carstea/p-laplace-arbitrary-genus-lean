import ReconstructionBootstrapNormal

/-!
# Reconstruction, premise G2: the normal second derivative from the equation

Ingredient (ours, elementary) of `ReconstructionFlatNondivergenceSchauderPremise`
(Gilbarg–Trudinger, Lemma 6.18): if `v = ∇u ∈ C^{1,γ}(K)` solves `∑ᵢⱼ aᵢⱼ ∂ᵢvⱼ = f` on the open
patch, `a, f ∈ C^{n,γ}(K)`, `a₀₀ > 0` on `K`, and the tangential derivative `∂₁v` is
`C^{n,γ}(K)`, then `v ∈ C^{n+1,γ}(K)`:

* `∂₀v₁ = ∂₁v₀` (mixed partial derivatives of `u`, `rb_mixed_partial`);
* `∂₀v₀ = (f - (a₀₁ + a₁₀) ∂₁v₀ - a₁₁ ∂₁v₁) / a₀₀` on the open patch, hence on `K` by continuity.

Also `RBHolderC.inv_nat`: `1/g ∈ C^{n,γ}` when `g ∈ C^{n,γ}` is bounded below by `m > 0`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

namespace RBHolderC

/-- Reciprocals of `C^{n,γ}` functions bounded below by a positive constant. -/
theorem inv_nat {n : ℕ} {S : Set ChartPlane} {γ : ℝ≥0} (hSu : UniqueDiffOn ℝ S)
    (hSc : Convex ℝ S) {D : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1)
    {f : ChartPlane → ℝ} {m : ℝ} (hm : 0 < m) (hfm : ∀ x ∈ S, m ≤ f x)
    (hf : RBHolderC γ S n ℝ f) : RBHolderC γ S n ℝ (fun x => (f x)⁻¹) := by
  induction n generalizing f with
  | zero => exact RBHolderC.inv hm hfm hf
  | succ n ih =>
    have hg := ih hfm (succ hSc hD hγ1 hf)
    obtain ⟨_, hd, h'⟩ := hf
    have hne : ∀ x ∈ S, f x ≠ 0 := fun x hx => (hm.trans_le (hfm x hx)).ne'
    have hder : ∀ x ∈ S, HasFDerivWithinAt (fun y => (f y)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(f x ^ 2)⁻¹)).comp
          (fderivWithin ℝ f S x)) S x := fun x hx =>
      (hasFDerivAt_inv (hne x hx)).comp_hasFDerivWithinAt x (hd x hx).hasFDerivWithinAt
    have hsq : RBHolderC γ S n ℝ (fun x => -((f x)⁻¹ * (f x)⁻¹)) :=
      clm hSu (-ContinuousLinearMap.id ℝ ℝ)
        (bilinear hSu hSc hD hγ1 (ContinuousLinearMap.mul ℝ ℝ) hg hg)
    refine ⟨hg.bdd, fun x hx => (hder x hx).differentiableWithinAt,
      congr (fun x hx => ?_) (bilinear hSu hSc hD hγ1 (ContinuousLinearMap.lsmul ℝ ℝ) hsq h')⟩
    rw [(hder x hx).fderivWithin (hSu x hx)]
    ext y
    simp only [ContinuousLinearMap.lsmul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    simp [sq, smul_eq_mul]
    ring

end RBHolderC

/-- Two functions continuous on the closed patch that agree on the open patch agree on the
closed patch. -/
theorem rb_eqOn_closedPatch {F : Type*} [TopologicalSpace F] [T2Space F] {f g : ChartPlane → F}
    {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    (hf : ContinuousOn f (rrClosedPatch q₀ r)) (hg : ContinuousOn g (rrClosedPatch q₀ r))
    (h : EqOn f g (rrPatch q₀ r)) : EqOn f g (rrClosedPatch q₀ r) :=
  h.of_subset_closure hf hg (rrPatch_subset_rrClosedPatch q₀ r)
    (rb_rrClosedPatch_subset_closure hq₀ hr)

theorem rb_clm_eq_columns (A : ChartPlane →L[ℝ] Covector) :
    A = ContinuousLinearMap.smulRightL ℝ ChartPlane Covector (EuclideanSpace.proj 0) (A (e 0)) +
      ContinuousLinearMap.smulRightL ℝ ChartPlane Covector (EuclideanSpace.proj 1) (A (e 1)) := by
  ext1 y
  conv_lhs => rw [rb_chartPlane_eq_sum y]
  simp

/-- **The normal second derivative from the equation** (ours). -/
theorem rb_normal_from_equation {n : ℕ} {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    {a : ChartPlane → Mat₂} {f u : ChartPlane → ℝ} {v : ChartPlane → Covector}
    (ha : ∀ i j, RBHolderC γ (rrClosedPatch q₀ r) n ℝ (fun q => a q i j))
    (hpos : ∀ q ∈ rrClosedPatch q₀ r, 0 < a q 0 0)
    (hf : RBHolderC γ (rrClosedPatch q₀ r) n ℝ f)
    (hdu : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : RBHolderC γ (rrClosedPatch q₀ r) 1 Covector v)
    (heq : ∀ q ∈ rrPatch q₀ r, ∑ i, ∑ j,
      a q i j * fderiv ℝ v q (EuclideanSpace.basisFun (Fin 2) ℝ i) j = f q)
    (hw : RBHolderC γ (rrClosedPatch q₀ r) n Covector
      (fun q => fderivWithin ℝ v (rrClosedPatch q₀ r) q (e 1))) :
    RBHolderC γ (rrClosedPatch q₀ r) (n + 1) Covector v := by
  set K := rrClosedPatch q₀ r
  set O := rrPatch q₀ r
  have hOK : O ⊆ K := rrPatch_subset_rrClosedPatch q₀ r
  have hO : IsOpen O := isOpen_rrPatch q₀ r
  have hSu : UniqueDiffOn ℝ K := rb_uniqueDiffOn_rrClosedPatch hq₀ hr
  have hSc : Convex ℝ K := rb_convex_rrClosedPatch q₀ r
  have hSD := rb_dist_le_rrClosedPatch (q₀ := q₀) hr
  have hKn : ∀ q ∈ O, K ∈ 𝓝 q := fun q hq => mem_of_superset (hO.mem_nhds hq) hOK
  obtain ⟨hvb, hvd, hDv⟩ := hv
  set Dv := fderivWithin ℝ v K
  have hDvc : ContinuousOn Dv K := by
    obtain ⟨_, C, hC⟩ := hDv
    exact hC.continuousOn hγ
  have hvD : ∀ q ∈ O, HasFDerivAt v (Dv q) q := fun q hq =>
    (hvd q (hOK hq)).hasFDerivWithinAt.hasFDerivAt (hKn q hq)
  -- continuity of the data
  have hcont : ∀ g : ChartPlane → ℝ, RBHolderC γ K n ℝ g → ContinuousOn g K := fun g hg =>
    (hg.contDiffOn hSu hγ).continuousOn
  -- the mixed partial derivatives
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
  have hsym : EqOn (fun q => Dv q (e 1) 0) (fun q => Dv q (e 0) 1) K :=
    rb_eqOn_closedPatch hq₀ hr (hcol _ _) (hcol _ _) hsymO
  -- the normal-normal derivative
  set c1 : ChartPlane → Covector := fun q => Dv q (e 1)
  set N : ChartPlane → ℝ := fun q =>
    (f q - (a q 0 1 + a q 1 0) * c1 q 0 - a q 1 1 * c1 q 1) * (a q 0 0)⁻¹
  have hNO : EqOn (fun q => Dv q (e 0) 0) N O := by
    intro q hq
    have h := heq q hq
    have hs := hsymO hq
    simp only [Fin.sum_univ_two, (hvD q hq).fderiv] at h
    simp only at hs
    have hp := (hpos q (hOK hq)).ne'
    simp only [N, c1]
    rw [eq_mul_inv_iff_mul_eq₀ hp]
    rw [← hs] at h
    linarith
  have hai : ∀ i j, ContinuousOn (fun q => a q i j) K := fun i j => hcont _ (ha i j)
  have hNc : ContinuousOn N K := by
    refine ContinuousOn.mul ?_ ((hai 0 0).inv₀ fun q hq => (hpos q hq).ne')
    exact ((hcont f hf).sub (((hai 0 1).add (hai 1 0)).mul (hcol _ _))).sub
      ((hai 1 1).mul (hcol _ _))
  have hN := rb_eqOn_closedPatch hq₀ hr (hcol _ _) hNc hNO
  -- Hölder regularity of the columns
  have hc1 : RBHolderC γ K n Covector c1 := hw
  have hc1i : ∀ i : Fin 2, RBHolderC γ K n ℝ (fun q => c1 q i) := fun i =>
    hc1.clm hSu (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i)
  have hmul : ∀ g h : ChartPlane → ℝ, RBHolderC γ K n ℝ g → RBHolderC γ K n ℝ h →
      RBHolderC γ K n ℝ (fun q => g q * h q) := fun g h hg hh =>
    RBHolderC.bilinear hSu hSc hSD hγ1 (ContinuousLinearMap.mul ℝ ℝ) hg hh
  obtain ⟨q1, hq1, hmin⟩ := IsCompact.exists_isMinOn (rb_isCompact_rrClosedPatch q₀ r)
    ⟨q₀, mem_closedBall_self hr.le, hq₀⟩ (hai 0 0)
  have hainv : RBHolderC γ K n ℝ (fun q => (a q 0 0)⁻¹) :=
    RBHolderC.inv_nat hSu hSc hSD hγ1 (hpos q1 hq1) (fun q hq => hmin hq) (ha 0 0)
  have hNh : RBHolderC γ K n ℝ N :=
    hmul _ _ (((hf.sub hSu (hmul _ _ ((ha 0 1).add hSu (ha 1 0)) (hc1i 0))).sub hSu
      (hmul _ _ (ha 1 1) (hc1i 1)))) hainv
  set ε0 : Covector := Pi.single 0 1
  set ε1 : Covector := Pi.single 1 1
  have hc0 : RBHolderC γ K n Covector (fun q => Dv q (e 0)) := by
    refine ((hNh.clm hSu (ContinuousLinearMap.toSpanSingleton ℝ ε0)).add hSu
      ((hc1i 0).clm hSu (ContinuousLinearMap.toSpanSingleton ℝ ε1))).congr (fun q hq => ?_)
    have h0 := hN hq
    have h1 := hsym hq
    simp only [EuclideanSpace.basisFun_apply] at h0 h1
    ext i
    fin_cases i
    · simp [ε0, ε1, c1, h0]
    · simp [ε0, ε1, c1, h1]
  refine ⟨hvb, hvd, ?_⟩
  refine ((hc0.clm hSu (ContinuousLinearMap.smulRightL ℝ ChartPlane Covector
      (EuclideanSpace.proj 0))).add hSu
    (hc1.clm hSu (ContinuousLinearMap.smulRightL ℝ ChartPlane Covector
      (EuclideanSpace.proj 1)))).congr (fun q _ => ?_)
  exact (rb_clm_eq_columns (Dv q)).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.RBHolderC.inv_nat
#print axioms PLaplaceGenus.rb_eqOn_closedPatch
#print axioms PLaplaceGenus.rb_clm_eq_columns
#print axioms PLaplaceGenus.rb_normal_from_equation
