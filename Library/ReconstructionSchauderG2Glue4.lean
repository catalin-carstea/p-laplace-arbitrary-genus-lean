import ReconstructionSchauderG2Glue3

/-!
# Reconstruction, premise G2: the localised equation (main statement)

`rb_localized_equation`: for a smooth cutoff `η`, `U = η (u - ψ)` has derivatives `dU`, `D2U`
within the closed patch `K`, with `D2U ∈ C^{0,γ}(K)`, and solves
`contractEllipticJet (rbSym a) D2U = G` on `K` with `G ∈ C^{1,γ}(K)`; `D2U = 0` off the support of
`η`, and `D2U x e₁ eᵢ = ∂ᵢv₁ - ∂₁∂ᵢψ` where `η = 1` near `x`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rb_rrClosedPatch_diam {q₀ : E} {R : ℝ} :
    ∀ x ∈ rrClosedPatch q₀ R, ∀ y ∈ rrClosedPatch q₀ R, dist x y ≤ ((2 * R).toNNReal : ℝ) := by
  intro x hx y hy
  have h1 := mem_closedBall.1 hx.1
  have h2 := mem_closedBall.1 hy.1
  have := dist_triangle_right x y q₀
  exact this.trans ((by linarith : dist x q₀ + dist y q₀ ≤ 2 * R).trans (Real.le_coe_toNNReal _))

/-- Scalar multiples of `C^{k,γ}` functions. -/
theorem rb_RBHolderC_smul {γ : ℝ≥0} {S : Set E} (hSu : UniqueDiffOn ℝ S) (hSc : Convex ℝ S)
    {D : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1) {k : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → ℝ} {f : E → F}
    (hc : RBHolderC γ S k ℝ c) (hf : RBHolderC γ S k F f) :
    RBHolderC γ S k F (fun x => c x • f x) :=
  (RBHolderC.bilinear hSu hSc hD hγ1 (ContinuousLinearMap.lsmul ℝ ℝ) hc hf).congr
    fun x _ => by simp only [ContinuousLinearMap.lsmul_apply]

set_option maxHeartbeats 1000000 in
/-- **The localised equation** (ours). -/
theorem rb_localized_equation {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {q₀ : E} {R : ℝ}
    (hq₀ : 0 ≤ q₀ 0) (hR : 0 < R) {a : E → Mat₂} {f u ψ : E → ℝ} {v : E → Covector}
    (ha : ∀ i j, RBHolderC γ (rrClosedPatch q₀ R) 1 ℝ (fun q => a q i j))
    (hf : RBHolderC γ (rrClosedPatch q₀ R) 1 ℝ f)
    (hψ : ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ R))
    (hu : ContinuousOn u (rrClosedPatch q₀ R))
    (hdu : ∀ q ∈ rrPatch q₀ R, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : RBHolderC γ (rrClosedPatch q₀ R) 1 Covector v)
    (heq : ∀ q ∈ rrPatch q₀ R, ∑ i, ∑ j, a q i j * fderiv ℝ v q (e i) j = f q)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) :
    ∃ (dU : E → E →L[ℝ] ℝ) (D2U : E → E →L[ℝ] E →L[ℝ] ℝ) (G : E → ℝ)
      (DG : E → E →L[ℝ] ℝ) (K0 M0 M1 KG MG : ℝ≥0),
      (∀ x ∈ rrClosedPatch q₀ R, HasFDerivWithinAt (fun y => η y * (u y - ψ y)) (dU x)
        (rrClosedPatch q₀ R) x) ∧
      (∀ x ∈ rrClosedPatch q₀ R, HasFDerivWithinAt dU (D2U x) (rrClosedPatch q₀ R) x) ∧
      HolderOnWith K0 γ D2U (rrClosedPatch q₀ R) ∧
      (∀ x ∈ rrClosedPatch q₀ R, ‖D2U x‖ ≤ M0) ∧ (∀ x ∈ rrClosedPatch q₀ R, ‖dU x‖ ≤ M1) ∧
      (∀ x ∈ rrClosedPatch q₀ R, HasFDerivWithinAt G (DG x) (rrClosedPatch q₀ R) x) ∧
      HolderOnWith KG γ DG (rrClosedPatch q₀ R) ∧ (∀ x ∈ rrClosedPatch q₀ R, ‖DG x‖ ≤ MG) ∧
      (∀ x ∈ rrClosedPatch q₀ R, contractEllipticJet (rbSym (a x)) (D2U x) = G x) ∧
      (∀ x ∈ rrClosedPatch q₀ R, x ∉ tsupport η → D2U x = 0) ∧
      (∀ x ∈ rrClosedPatch q₀ R, (∀ᶠ y in 𝓝 x, η y = 1) → ∀ i, D2U x (e 1) (e i) =
        fderivWithin ℝ v (rrClosedPatch q₀ R) x (e i) 1 -
          fderivWithin ℝ (fderivWithin ℝ ψ (rrClosedPatch q₀ R)) (rrClosedPatch q₀ R) x
            (e 1) (e i)) := by
  obtain ⟨K, hK⟩ : ∃ K, K = rrClosedPatch q₀ R := ⟨_, rfl⟩
  rw [← hK] at ha hf hψ hu hv ⊢
  have hSu : UniqueDiffOn ℝ K := hK ▸ rb_uniqueDiffOn_rrClosedPatch hq₀ hR
  have hSc : Convex ℝ K := hK ▸ rb_convex_rrClosedPatch q₀ R
  have hSk : IsCompact K := hK ▸ rb_isCompact_rrClosedPatch q₀ R
  have hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ ((2 * R).toNNReal : ℝ) := hK ▸ rb_rrClosedPatch_diam
  have hγ1' : γ ≤ 1 := hγ1.le
  have hsm : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (k : ℕ),
      ContDiffOn ℝ ∞ g K → RBHolderC γ K k F g := fun k hg =>
    rb_RBHolderC_of_contDiffOn hSu hSc hSk hD hγ1' k hg
  -- `v` and `u`
  have hv' := hv
  obtain ⟨_, hvd, hDv⟩ := hv'
  have hvD : ∀ x ∈ K, HasFDerivWithinAt v (fderivWithin ℝ v K x) K x := fun x hx =>
    (hvd x hx).hasFDerivWithinAt
  have hvc : ContinuousOn v K := (hv.contDiffOn hSu hγ).continuousOn
  have hU1 : ∀ x ∈ K, HasFDerivWithinAt u (rbLin (v x)) K x := by
    rw [hK] at hu hvc ⊢
    exact rb_hasFDerivWithinAt_of_chartDifferential hq₀ hR hu hdu hvc
  have hu2 : RBHolderC γ K 2 ℝ u := by
    rw [hK] at hu hv ⊢
    exact rb_RBHolderC_two_of_gradient hγ hq₀ hR hu hdu hv
  have hu1 : RBHolderC γ K 1 ℝ u := hu2.succ hSc hD hγ1'
  -- `ψ`
  have hψ1 : ContDiffOn ℝ ∞ (fderivWithin ℝ ψ K) K := hψ.fderivWithin hSu (by simp)
  have hψ2 : ContDiffOn ℝ ∞ (fderivWithin ℝ (fderivWithin ℝ ψ K) K) K :=
    hψ1.fderivWithin hSu (by simp)
  have hψd : ∀ x ∈ K, HasFDerivWithinAt ψ (fderivWithin ℝ ψ K x) K x := fun x hx =>
    (hψ.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hdψd : ∀ x ∈ K, HasFDerivWithinAt (fderivWithin ℝ ψ K)
      (fderivWithin ℝ (fderivWithin ℝ ψ K) K x) K x := fun x hx =>
    (hψ1.differentiableOn (by simp) x hx).hasFDerivWithinAt
  -- `η`
  have hη1 : ContDiff ℝ ∞ (fderiv ℝ η) := hη.fderiv_right (by simp)
  have hη2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ η)) := hη1.fderiv_right (by simp)
  have hηd : ∀ x, HasFDerivAt η (fderiv ℝ η x) x := fun x =>
    (hη.differentiable (by simp) x).hasFDerivAt
  have hdηd : ∀ x, HasFDerivAt (fderiv ℝ η) (fderiv ℝ (fderiv ℝ η) x) x := fun x =>
    (hη1.differentiable (by simp) x).hasFDerivAt
  -- first and second derivatives of `w = u - ψ`
  obtain ⟨Du, hDudef⟩ : ∃ Du : E → E →L[ℝ] ℝ,
      Du = fun x => rbLin (v x) - fderivWithin ℝ ψ K x := ⟨_, rfl⟩
  obtain ⟨D2w, hD2wdef⟩ : ∃ D2w : E → E →L[ℝ] E →L[ℝ] ℝ,
      D2w = fun x => (ContinuousLinearMap.compL ℝ E Covector (E →L[ℝ] ℝ) rbLin) (fderivWithin ℝ v K x) - fderivWithin ℝ (fderivWithin ℝ ψ K) K x :=
    ⟨_, rfl⟩
  have hw : ∀ x ∈ K, HasFDerivWithinAt (fun y => u y - ψ y) (Du x) K x := by
    intro x hx
    rw [hDudef]
    exact (hU1 x hx).sub (hψd x hx)
  have hDu : ∀ x ∈ K, HasFDerivWithinAt Du (D2w x) K x := by
    intro x hx
    have h1 : HasFDerivWithinAt (fun y => rbLin (v y)) ((ContinuousLinearMap.compL ℝ E Covector (E →L[ℝ] ℝ) rbLin) (fderivWithin ℝ v K x)) K x := by
      exact rbLin.hasFDerivAt.comp_hasFDerivWithinAt x (hvD x hx)
    rw [hDudef, hD2wdef]
    exact h1.sub (hdψd x hx)
  have hDuC : RBHolderC γ K 1 (E →L[ℝ] ℝ) Du := by
    rw [hDudef]
    exact (hv.clm hSu rbLin).sub hSu (hsm 1 hψ1)
  have hD2wC : RBHolderC γ K 0 (E →L[ℝ] E →L[ℝ] ℝ) D2w := by
    rw [hD2wdef]
    have h1 := RBHolderC.clm (G := E →L[ℝ] E →L[ℝ] ℝ) hSu
      (ContinuousLinearMap.compL ℝ E Covector (E →L[ℝ] ℝ) rbLin) hDv
    exact h1.sub hSu (hsm 0 hψ2)
  have hwC : RBHolderC γ K 1 ℝ (fun y => u y - ψ y) := hu1.sub hSu (hsm 1 hψ)
  have hηC : ∀ k, RBHolderC γ K k ℝ η := fun k => hsm k hη.contDiffOn
  have hdηC : ∀ k, RBHolderC γ K k (E →L[ℝ] ℝ) (fderiv ℝ η) := fun k => hsm k hη1.contDiffOn
  have hD2ηC : ∀ k, RBHolderC γ K k (E →L[ℝ] E →L[ℝ] ℝ) (fderiv ℝ (fderiv ℝ η)) := fun k =>
    hsm k hη2.contDiffOn
  -- `U = η w`
  obtain ⟨dU, hdUdef⟩ : ∃ dU : E → E →L[ℝ] ℝ,
      dU = fun x => η x • Du x + (u x - ψ x) • fderiv ℝ η x := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : E → E →L[ℝ] E →L[ℝ] ℝ,
      S = fun x => (fderiv ℝ η x).smulRight (Du x) + (Du x).smulRight (fderiv ℝ η x) :=
    ⟨_, rfl⟩
  obtain ⟨D2U, hD2Udef⟩ : ∃ D2U : E → E →L[ℝ] E →L[ℝ] ℝ,
      D2U = fun x => (η x • D2w x + (fderiv ℝ η x).smulRight (Du x)) +
        ((u x - ψ x) • fderiv ℝ (fderiv ℝ η) x + (Du x).smulRight (fderiv ℝ η x)) := ⟨_, rfl⟩
  have hD2US : ∀ x, D2U x = η x • D2w x + S x + (u x - ψ x) • fderiv ℝ (fderiv ℝ η) x := by
    intro x
    rw [hD2Udef, hSdef]
    ext y z
    simp only [add_apply]
    ring
  have hU : ∀ x ∈ K, HasFDerivWithinAt (fun y => η y * (u y - ψ y)) (dU x) K x := by
    intro x hx
    rw [hdUdef]
    exact (hηd x).hasFDerivWithinAt.mul (hw x hx)
  have hdU : ∀ x ∈ K, HasFDerivWithinAt dU (D2U x) K x := by
    intro x hx
    rw [hdUdef, hD2Udef]
    exact ((hηd x).hasFDerivWithinAt.smul (hDu x hx)).add
      ((hw x hx).smul (hdηd x).hasFDerivWithinAt)
  have hSC1 : RBHolderC γ K 1 (E →L[ℝ] E →L[ℝ] ℝ) S := by
    rw [hSdef]
    refine RBHolderC.congr (fun x _ => ?_)
      ((RBHolderC.bilinear (H := E →L[ℝ] E →L[ℝ] ℝ) hSu hSc hD hγ1' (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ))
      (hdηC 1) hDuC).add hSu
      (RBHolderC.bilinear (H := E →L[ℝ] E →L[ℝ] ℝ) hSu hSc hD hγ1' (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ))
        hDuC (hdηC 1)))
    ext y
    simp
  have hD2UC : RBHolderC γ K 0 (E →L[ℝ] E →L[ℝ] ℝ) D2U := by
    have h := ((rb_RBHolderC_smul (F := E →L[ℝ] E →L[ℝ] ℝ) hSu hSc hD hγ1' (hηC 0)
      hD2wC).add hSu (hSC1.succ hSc hD hγ1')).add hSu
      (rb_RBHolderC_smul (F := E →L[ℝ] E →L[ℝ] ℝ) hSu hSc hD hγ1' (hwC.succ hSc hD hγ1')
        (hD2ηC 0))
    exact h.congr fun x _ => (hD2US x).symm
  have hdUC : RBHolderC γ K 0 (E →L[ℝ] ℝ) dU := by
    have h := (RBHolderC.bilinear hSu hSc hD hγ1' (ContinuousLinearMap.lsmul ℝ ℝ) (hηC 0)
      (hDuC.succ hSc hD hγ1')).add hSu
      (RBHolderC.bilinear hSu hSc hD hγ1' (ContinuousLinearMap.lsmul ℝ ℝ)
        (hwC.succ hSc hD hγ1') (hdηC 0))
    exact h.congr fun x _ => by
      simp only [ContinuousLinearMap.lsmul_apply, hdUdef]
  -- the right side
  have haS : ∀ i j, RBHolderC γ K 1 ℝ (fun x => rbSym (a x) i j) := rb_RBHolderC_rbSym hSu ha
  obtain ⟨G, hGdef⟩ : ∃ G : E → ℝ, G = fun x =>
      η x * (f x - contractEllipticJet (rbSym (a x)) (fderivWithin ℝ (fderivWithin ℝ ψ K) K x)) +
        contractEllipticJet (rbSym (a x)) (S x) +
        (u x - ψ x) * contractEllipticJet (rbSym (a x)) (fderiv ℝ (fderiv ℝ η) x) := ⟨_, rfl⟩
  have hGC : RBHolderC γ K 1 ℝ G := by
    have hc1 := rb_contract_RBHolderC hSu hSc hD hγ1' haS (hsm 1 hψ2)
    have hc2 := rb_contract_RBHolderC hSu hSc hD hγ1' haS hSC1
    have hc3 := rb_contract_RBHolderC hSu hSc hD hγ1' haS (hD2ηC 1)
    have h := ((RBHolderC.bilinear hSu hSc hD hγ1' (ContinuousLinearMap.mul ℝ ℝ) (hηC 1)
      (hf.sub hSu hc1)).add hSu hc2).add hSu
      (RBHolderC.bilinear hSu hSc hD hγ1' (ContinuousLinearMap.mul ℝ ℝ) hwC hc3)
    exact h.congr fun x _ => by
      simp only [ContinuousLinearMap.mul_apply', hGdef]
  -- the equation
  have hkey : ∀ x ∈ K, contractEllipticJet (rbSym (a x)) ((ContinuousLinearMap.compL ℝ E Covector (E →L[ℝ] ℝ) rbLin) (fderivWithin ℝ v K x)) = f x := by
    rw [hK]
    rw [hK] at ha hf hv
    exact rb_key_equation hγ hq₀ hR ha hf hdu hv heq
  have hEq : ∀ x ∈ K, contractEllipticJet (rbSym (a x)) (D2U x) = G x := by
    intro x hx
    rw [hD2US x, rb_contract_add, rb_contract_add, rb_contract_smul, rb_contract_smul, hD2wdef]
    simp only
    rw [rb_contract_sub, hkey x hx, hGdef]
  -- constants
  obtain ⟨M0, hM0⟩ := RBHolderC.bdd_nnreal (k := 0) hD2UC
  obtain ⟨⟨_, -⟩, K0, hK0⟩ := hD2UC
  obtain ⟨M1, hM1⟩ := RBHolderC.bdd_nnreal (k := 0) hdUC
  obtain ⟨_, hGd, hDG⟩ := hGC
  obtain ⟨MG, hMG⟩ := RBHolderC.bdd_nnreal (k := 0) hDG
  obtain ⟨_, KG, hKG⟩ := hDG
  refine ⟨dU, D2U, G, fderivWithin ℝ G K, K0, M0, M1, KG, MG, hU, hdU, hK0, hM0, hM1,
    fun x hx => (hGd x hx).hasFDerivWithinAt, hKG, hMG, hEq, ?_, ?_⟩
  · intro x _ hx
    obtain ⟨h0, h1, h2⟩ := rb_cutoff_off_support hx
    rw [hD2Udef]
    ext y z
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h0, h1, h2]
    have z1 : ∀ (y z : E), (0 : E →L[ℝ] E →L[ℝ] ℝ) y z = 0 := fun _ _ => rfl
    have z2 : ∀ y : E, (0 : E →L[ℝ] ℝ) y = 0 := fun _ => rfl
    simp only [z1, z2, smul_eq_mul, mul_zero, zero_mul, add_zero]
  · intro x hx h1 i
    obtain ⟨g0, g1, g2⟩ := rb_cutoff_one h1
    have hsym : fderivWithin ℝ v K x (e 1) 0 = fderivWithin ℝ v K x (e 0) 1 := by
      rw [hK] at hv hx ⊢
      exact rb_sym_closedPatch hγ hq₀ hR hdu hv x hx
    rw [hD2Udef, hD2wdef]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, g0, g1, g2]
    have z1 : ∀ (y z : E), (0 : E →L[ℝ] E →L[ℝ] ℝ) y z = 0 := fun _ _ => rfl
    have z2 : ∀ y : E, (0 : E →L[ℝ] ℝ) y = 0 := fun _ => rfl
    simp only [z1, z2, smul_eq_mul, mul_zero, zero_mul, add_zero, one_mul,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, rbLin_apply_basis]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hsym]
    · rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_localized_equation
