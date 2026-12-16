import Proof.WolffProfileResidualJet

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiff_profileDirection {Y : X → X} {u : X → ℝ}
    (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (profileDirection Y u) :=
  (hu.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hY

private theorem profileDirection_affine (Y : X → X) {u w : X → ℝ}
    (hu : Differentiable ℝ u) (hw : Differentiable ℝ w) (r : ℝ) :
    profileDirection Y (fun y => u y + r * w y) =
      fun y => profileDirection Y u y + r * profileDirection Y w y := by
  funext y
  have h := (hu y).hasFDerivAt.add ((hw y).hasFDerivAt.const_mul r)
  change HasFDerivAt (fun y => u y + r * w y) _ y at h
  simp only [profileDirection, h.fderiv, add_apply, smul_apply, smul_eq_mul]

/-- A frozen wavelength correction adds the corresponding jets. The
wavelength factor is constant for both slow and phase derivatives. -/
theorem profileJetOf_affine (Y : Fin 3 → X → X)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    {u w : X → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (r : ℝ) (x : X) :
    profileJetOf Y (fun y => u y + r * w y) x =
      profileJetOf Y u x + r • profileJetOf Y w x := by
  have h₁ (i : Fin 3) :=
    profileDirection_affine (Y i) (hu.differentiable (by simp)) (hw.differentiable (by simp)) r
  have h₂ (i j : Fin 3) := profileDirection_affine (Y i)
    ((contDiff_profileDirection (hY j) hu).differentiable (by simp))
    ((contDiff_profileDirection (hY j) hw).differentiable (by simp)) r
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    exact congrFun (h₁ i) x
  · funext i j
    change profileDirection (Y i) (profileDirection (Y j) (fun y => u y + r * w y)) x =
      profileDirection (Y i) (profileDirection (Y j) u) x +
        r * profileDirection (Y i) (profileDirection (Y j) w) x
    rw [h₁ j]
    exact congrFun (h₂ i j) x

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A profile computed with a frozen parameter reads the same jet as
the full profile with vector fields tangent to the parameter fibers. -/
theorem profileJetOf_frozen_parameter (Y : Fin 3 → X → X)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (u : B × X → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (z : B × X) :
    profileJetOf Y (fun x => u (z.1,x)) z.2 =
      profileJetOf (fun i w => (0, Y i w.2)) u z := by
  let Z (i : Fin 3) (z : B × X) : B × X := (0, Y i z.2)
  have hZ (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (Z i) :=
    contDiff_const.prodMk ((hY i).comp contDiff_snd)
  have hdiff {g : B × X → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin 3) (z : B × X) :
      profileDirection (Y i) (fun x => g (z.1,x)) z.2 = profileDirection (Z i) g z := by
    let L := (0 : X →L[ℝ] B).prod (ContinuousLinearMap.id ℝ X)
    have hL : HasFDerivAt (fun x : X => (z.1,x)) L z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have h := (hg.differentiable (by simp) (z.1,z.2)).hasFDerivAt
    exact DFunLike.congr_fun (h.comp z.2 hL).fderiv (Y i z.2)
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    exact hdiff hu j z
  · funext i j
    change profileDirection (Y i) (profileDirection (Y j) (fun x => u (z.1,x))) z.2 = _
    have hs : profileDirection (Y j) (fun x => u (z.1,x)) =
        fun x => profileDirection (Z j) u (z.1,x) :=
      funext fun x => hdiff hu j (z.1,x)
    rw [hs]
    exact hdiff (contDiff_profileDirection (hZ j) hu) i z

/-- Taking the directional jet in the second variable preserves joint
smoothness with all frozen parameters. -/
theorem contDiff_joint_profileJetOf (Y : Fin 3 → X → X)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (u : B × X → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : B × X => profileJetOf Y (fun x => u (z.1,x)) z.2) := by
  let Z (i : Fin 3) (z : B × X) : B × X := (0, Y i z.2)
  have hZ (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (Z i) :=
    contDiff_const.prodMk ((hY i).comp contDiff_snd)
  simp_rw [profileJetOf_frozen_parameter Y hY u hu]
  refine hu.prodMk ((contDiff_pi.2 fun i => contDiff_profileDirection (hZ i) hu).prodMk ?_)
  exact contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
    contDiff_profileDirection (hZ i) (contDiff_profileDirection (hZ j) hu)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.profileJetOf_affine
#print axioms PLaplaceGenus.Wolff.contDiff_joint_profileJetOf
