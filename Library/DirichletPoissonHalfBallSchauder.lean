import FlatForcingCorrection
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

open Function Set Metric
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

private theorem holderOnWith_sub_aux
    {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {K L α : ℝ≥0} {f g : X → Y} {s : Set X}
    (hf : HolderOnWith K α f s) (hg : HolderOnWith L α g s) :
    HolderOnWith (K + L) α (fun x => f x - g x) s := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  calc
    dist (f x - g x) (f y - g y) ≤ dist (f x) (f y) + dist (g x) (g y) := by
      simpa only [sub_eq_add_neg, dist_neg_neg] using dist_add_add_le (f x) (-g x) (f y) (-g y)
    _ ≤ K * dist x y ^ (α : ℝ) + L * dist x y ^ (α : ℝ) :=
      add_le_add (hf.dist_le hx hy) (hg.dist_le hx hy)
    _ = ↑(K + L) * dist x y ^ (α : ℝ) := by push_cast; ring

private def planarTrace (S : H) : ℝ :=
  ∑ i : Fin 2, S (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)

private theorem planarTrace_dist_le (A B : H) :
    dist (planarTrace A) (planarTrace B) ≤ 2 * dist A B := by
  let es (i : Fin 2) := EuclideanSpace.single i (1 : ℝ)
  have hnorm (i : Fin 2) : ‖es i‖ = 1 := by simp [es, PiLp.norm_single]
  rw [Real.dist_eq, ← Real.norm_eq_abs, @dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup]
  change ‖(∑ i, A (es i) (es i)) - ∑ i, B (es i) (es i)‖ ≤ 2 * ‖A - B‖
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖A (es i) (es i) - B (es i) (es i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 2, ‖A - B‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := ((A - B) (es i)).le_opNorm (es i)
      have h' := (A - B).le_opNorm (es i)
      rw [hnorm, mul_one] at h h'
      exact h.trans h'
    _ = _ := by simp [two_mul]

private theorem holderWith_planarTrace {S : E → H} {V α : ℝ≥0}
    (hS : HolderWith V α S) : HolderWith (2 * V) α (planarTrace ∘ S) := by
  rw [← holderOnWith_univ]
  apply HolderOnWith.of_dist_le
  intro x _ y _
  calc
    dist (planarTrace (S x)) (planarTrace (S y)) ≤ 2 * dist (S x) (S y) :=
      planarTrace_dist_le (S x) (S y)
    _ ≤ 2 * (V * dist x y ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (hS.dist_le x y) (by norm_num)
    _ = ↑(2 * V) * dist x y ^ (α : ℝ) := by push_cast; ring

private def faceAxis (j : Fin 2) (y : ℝ) : E := y • EuclideanSpace.single j 1

private theorem norm_faceAxis (j : Fin 2) (y : ℝ) : ‖faceAxis j y‖ = |y| := by
  simp [faceAxis, norm_smul, PiLp.norm_single, Real.norm_eq_abs]

private theorem dist_faceAxis (j : Fin 2) (y z : ℝ) :
    dist (faceAxis j y) (faceAxis j z) = dist y z := by
  rw [dist_eq_norm, show faceAxis j y - faceAxis j z = faceAxis j (y - z) from (sub_smul _ _ _).symm,
    norm_faceAxis, Real.dist_eq]

private def clipFace (r y : ℝ) : ℝ := max (-2 * r) (min (2 * r) y)

private theorem lipschitzWith_clipFace (r : ℝ) : LipschitzWith 1 (clipFace r) :=
  (LipschitzWith.id.const_min (2 * r)).const_max (-2 * r)

private theorem abs_clipFace_le {r : ℝ} (hr : 0 ≤ r) (y : ℝ) : |clipFace r y| ≤ 2 * r := by
  apply abs_le.mpr
  constructor
  · change -(2 * r) ≤ max (-2 * r) (min (2 * r) y)
    simpa only [neg_mul] using le_max_left (-2 * r) (min (2 * r) y)
  · change max (-2 * r) (min (2 * r) y) ≤ 2 * r
    exact max_le (by linarith) (min_le_left _ _)

private theorem clipFace_eq_self {r y : ℝ} (hy : |y| ≤ 2 * r) : clipFace r y = y := by
  have h := abs_le.mp hy
  exact congrArg (max (-2 * r)) (min_eq_right h.2) |>.trans (max_eq_right (by linarith [h.1]))

private theorem exists_faceForcing_extension (k j : Fin 2) (hjk : j ≠ k) {r : ℝ} (hr : 0 < r)
    {f : E → ℝ} {K Mf α : ℝ≥0}
    (hf : HolderOnWith K α f (flatPositive (flatCoordinateL k) (ball 0 (4 * r))))
    (hfbd : ∀ x ∈ flatPositive (flatCoordinateL k) (ball 0 (4 * r)), |f x| ≤ Mf) :
    ∃ g : ℝ → ℝ, HolderWith K α g ∧ (∀ y, |g y| ≤ Mf) ∧
      (∀ x ∈ ball (0 : E) (2 * r), x k = 0 → g (x j) = f x) := by
  let F (y : ℝ) := faceAxis j (clipFace r y)
  have hmem (y : ℝ) : F y ∈ flatPositive (flatCoordinateL k) (ball 0 (4 * r)) := by
    constructor
    · rw [mem_ball, dist_zero_right, show F y = faceAxis j (clipFace r y) from rfl, norm_faceAxis]
      exact (abs_clipFace_le hr.le y).trans_lt (by linarith)
    · change 0 ≤ faceAxis j (clipFace r y) k
      simp [faceAxis, hjk.symm]
  refine ⟨f ∘ F, ?_, fun y => hfbd _ (hmem y), ?_⟩
  · rw [← holderOnWith_univ]
    apply HolderOnWith.of_dist_le
    intro y _ z _
    have hd : dist (F y) (F z) ≤ dist y z := by
      change dist (faceAxis j (clipFace r y)) (faceAxis j (clipFace r z)) ≤ _
      rw [dist_faceAxis]
      simpa only [NNReal.coe_one, one_mul] using (lipschitzWith_clipFace r).dist_le_mul y z
    exact (hf.dist_le (hmem y) (hmem z)).trans (by gcongr)
  · intro x hx hx₀
    have hs : |x j| ≤ 2 * r := by
      rw [mem_ball, dist_zero_right] at hx
      exact (PiLp.norm_apply_le (p := 2) x j).trans hx.le
    change f (faceAxis j (clipFace r (x j))) = f x
    rw [clipFace_eq_self hs]
    congr 1
    ext i
    by_cases hi : i = j
    · subst i
      simp [faceAxis]
    · have hik : i = k := by
        fin_cases i <;> fin_cases k <;> fin_cases j <;> first | contradiction | rfl
      subst i
      simp [faceAxis, hi, hx₀]

/-- The planar Dirichlet Schauder estimate for arbitrary Hölder forcing on
a half-ball. The boundary correction removes the forcing trace before
reflecting. The estimate controls the Hessian from the sup bounds of the
solution and forcing and the Hölder seminorm of the forcing. -/
theorem exists_holderOnWith_dirichletPoisson_hessian_flatHalfBall
    (k : Fin 2) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} {Mu Mf K : ℝ≥0}
        {u f : E → ℝ} {d : E → G} {h : E → H}, 0 < r →
      (let U := ball (0 : E) (4 * r)
       let A := flatPositive (flatCoordinateL k) U
       (∀ x ∈ U, x k = 0 → u x = 0) →
       (∀ x ∈ A, |u x| ≤ Mu) →
       (∀ x ∈ A, HasFDerivWithinAt u (d x) A x) →
       (∀ x ∈ A, HasFDerivWithinAt d (h x) A x) →
       (∃ V : ℝ≥0, HolderOnWith V α h A) →
       HolderOnWith K α f A →
       (∀ x ∈ A, |f x| ≤ Mf) →
       (∀ x ∈ A, (∑ i : Fin 2, h x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = f x) →
       HolderOnWith
        (C * (r ^ (-(2 + (α : ℝ))) * (Mu + Mf * (2 * r) ^ 2) + K)).toNNReal α
        h (flatPositive (flatCoordinateL k) (closedBall 0 r))) := by
  let j : Fin 2 := Fin.rev k
  have hjk : j ≠ k := by fin_cases k <;> decide
  obtain ⟨CQ, hQ⟩ := exists_flatForcingCorrection k j hα
  obtain ⟨C0, hC0, hest⟩ := exists_holderOnWith_dirichletLaplacian_hessian_flatHalfBall hα hα1
  let Cf := 2 * (1 + 2 * (CQ : ℝ))
  let C := C0 * Cf + CQ
  have hCf : 1 ≤ Cf := by dsimp [Cf]; linarith [CQ.coe_nonneg]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r Mu Mf K u f d h hr
  dsimp only
  intro hzero hu hd hh hHV hf hfbd hEq
  let U := ball (0 : E) (4 * r)
  let A := flatPositive (flatCoordinateL k) U
  let B := ball (0 : E) (2 * r)
  let P := flatPositive (flatCoordinateL k) B
  have hBU : B ⊆ U := ball_subset_ball (by linarith)
  have hPA : P ⊆ A := fun _ hx => ⟨hBU hx.1, hx.2⟩
  obtain ⟨g, hg, hgbd, hface⟩ := exists_faceForcing_extension k j hjk hr hf hfbd
  obtain ⟨q, dq, Hq, hqd, hdqH, hHq, hqbd, hqzero, htraceq⟩ := hQ hg hgbd
  let v (x : E) := u x - q x
  let dv (x : E) := d x - dq x
  let Hv (x : E) := h x - Hq x
  let F (x : E) := f x - planarTrace (Hq x)
  let Nv : ℝ≥0 := Mu + Mf * (2 * r).toNNReal ^ 2
  have hNv : (Nv : ℝ) = Mu + Mf * (2 * r) ^ 2 := by simp [Nv, hr.le]
  have hvbd (x : E) (hx : x ∈ B) (hk : 0 ≤ x k) : |v x| ≤ Nv := by
    have hnorm : |x k| ≤ 2 * r := by
      rw [mem_ball, dist_zero_right] at hx
      exact (PiLp.norm_apply_le (p := 2) x k).trans hx.le
    rw [hNv]
    calc
      |v x| ≤ |u x| + |q x| := abs_sub _ _
      _ ≤ Mu + Mf * (x k) ^ 2 := add_le_add (hu _ (hPA ⟨hx, hk⟩)) (hqbd _)
      _ ≤ _ := by
        rw [← sq_abs (x k)]
        gcongr
  have hvzero (x : E) (hx : x ∈ B) (hk : x k = 0) : v x = 0 := by
    simp [v, hzero x (hBU hx) hk, hqzero x hk]
  have hvD (x : E) (hx : x ∈ P) : HasFDerivWithinAt v (dv x) P x :=
    ((hd x (hPA hx)).mono hPA).sub (hqd x).hasFDerivWithinAt
  have hvH (x : E) (hx : x ∈ P) : HasFDerivWithinAt dv (Hv x) P x :=
    ((hh x (hPA hx)).mono hPA).sub (hdqH x).hasFDerivWithinAt
  have hvHholder : ∃ V : ℝ≥0, HolderOnWith V α Hv P := by
    obtain ⟨V, hV⟩ := hHV
    exact ⟨_, holderOnWith_sub_aux (hV.mono hPA) (hHq.holderOnWith P)⟩
  have hF : HolderOnWith (K + 2 * (CQ * K)) α F P :=
    holderOnWith_sub_aux (hf.mono hPA) ((holderWith_planarTrace hHq).holderOnWith P)
  have hvEq (x : E) (hx : x ∈ P) :
      (∑ i : Fin 2, Hv x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = F x := by
    simp only [Hv, F, planarTrace, sub_apply, Finset.sum_sub_distrib, hEq x (hPA hx)]
  have hFzero (x : E) (hx : x ∈ B) (hk : x k = 0) : F x = 0 := by
    unfold F planarTrace
    rw [htraceq _ hk, hface x hx hk, sub_self]
  have hvs := hest k hr hvzero hvbd hvD hvH hvHholder hF hvEq hFzero
  let As := flatPositive (flatCoordinateL k) (closedBall 0 r)
  let Cv := (C0 * (r ^ (-(2 + (α : ℝ))) * Nv + 2 * (K + 2 * (CQ * K)))).toNNReal
  have hs : HolderOnWith (Cv + CQ * K) α h As := by
    have hvs' : HolderOnWith Cv α Hv As := hvs
    have hnq : HolderOnWith (CQ * K) α (fun x => -Hq x) As := by
      apply HolderOnWith.of_dist_le
      intro x _ y _
      let e : H ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.neg ℝ
      exact (e.dist_map (Hq x) (Hq y)).le.trans (hHq.dist_le _ _)
    have hs' := holderOnWith_sub_aux hvs' hnq
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    have he (x : E) : Hv x - -Hq x = h x := by
      ext a b
      change h x a b - Hq x a b - -Hq x a b = h x a b
      ring
    simpa only [he] using hs'.dist_le hx hy
  refine hs.mono_const ?_
  apply NNReal.coe_le_coe.mp
  push_cast
  have hr₀ : 0 ≤ r ^ (-(2 + (α : ℝ))) := Real.rpow_nonneg hr.le _
  have hV₀ : 0 ≤ (Nv : ℝ) := Nv.coe_nonneg
  have hvl : 0 ≤ C0 * (r ^ (-(2 + (α : ℝ))) * Nv + 2 * (K + 2 * (CQ * K))) := by positivity
  rw [show (Cv : ℝ) = C0 * (r ^ (-(2 + (α : ℝ))) * Nv + 2 * (K + 2 * (CQ * K))) from
    Real.coe_toNNReal _ hvl, ← hNv]
  rw [Real.coe_toNNReal _ (by positivity)]
  dsimp [C, Cf] at hCf ⊢
  nlinarith [mul_nonneg hC0 (mul_nonneg hr₀ hV₀), mul_nonneg (CQ.coe_nonneg) (mul_nonneg hr₀ hV₀),
    mul_nonneg (sub_nonneg.mpr hCf) (mul_nonneg hC0 (mul_nonneg hr₀ hV₀))]

/-- Extend the forcing trace on an inner flat face to a globally bounded Hölder function. -/
theorem exists_flatFaceForcing_extension (k j : Fin 2) (hjk : j ≠ k) {r : ℝ} (hr : 0 < r)
    {f : E → ℝ} {K Mf α : ℝ≥0}
    (hf : HolderOnWith K α f (flatPositive (flatCoordinateL k) (ball 0 (4 * r))))
    (hfbd : ∀ x ∈ flatPositive (flatCoordinateL k) (ball 0 (4 * r)), |f x| ≤ Mf) :
    ∃ g : ℝ → ℝ, HolderWith K α g ∧ (∀ y, |g y| ≤ Mf) ∧
      (∀ x ∈ ball (0 : E) (2 * r), x k = 0 → g (x j) = f x) :=
  exists_faceForcing_extension k j hjk hr hf hfbd

/-- The trace of a planar Hölder Hessian has the same exponent. -/
theorem holderWith_planarHessianTrace {S : E → H} {V α : ℝ≥0}
    (hS : HolderWith V α S) :
    HolderWith (2 * V) α (fun x => ∑ i : Fin 2,
      S x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) :=
  holderWith_planarTrace hS

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_dirichletPoisson_hessian_flatHalfBall
