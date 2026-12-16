import ReconstructionSchauderG2Core1
import DirichletVariableHalfBallSchauderCenter

/-!
# Reconstruction, premise G2: uniform Hessian bounds for tangential difference quotients

`rb_dq_uniform_hessian` (ours, a standard argument): for a `C²` function `U` vanishing on the
flat face and with Hessian supported in a small ball `B(x₀, ρ)`, solving
`aⁱʲ ∂ᵢ∂ⱼ U = G` with `C^{1,γ}` coefficients and right side, the Hessians of the tangential
difference quotients `V_h = h⁻¹ (U(· + h e₁) - U)` are `γ`-Hölder on the half ball, with a
constant independent of `h`. Ingredients: the variable-coefficient flat-boundary Hessian estimate
`exists_holderOnWith_dirichletVariable_hessian_flatHalfBall_center`, the support of the Hessian
(`rb_holder_extend_zero`) and absorption (`rb_holder_absorb`) for small radii.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rb_holder_mul_real {γ : ℝ≥0} {s : Set E} {f g : E → ℝ} {Kf Kg Mf Mg : ℝ≥0}
    (hf : HolderOnWith Kf γ f s) (hg : HolderOnWith Kg γ g s)
    (hfM : ∀ x ∈ s, |f x| ≤ Mf) (hgM : ∀ x ∈ s, |g x| ≤ Mg) :
    HolderOnWith (Mf * Kg + Kf * Mg) γ (fun x => f x * g x) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  rw [Real.dist_eq]
  have h1 := hf.dist_le hx hy
  have h2 := hg.dist_le hx hy
  rw [Real.dist_eq] at h1 h2
  have hsplit : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [hsplit]
  have hd : 0 ≤ dist x y ^ (γ : ℝ) := by positivity
  calc |f x * (g x - g y) + (f x - f y) * g y|
      ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Mf * (Kg * dist x y ^ (γ : ℝ)) + (Kf * dist x y ^ (γ : ℝ)) * Mg := by
        gcongr
        · exact hfM x hx
        · exact hgM y hy
    _ = (Mf * Kg + Kf * Mg : ℝ≥0) * dist x y ^ (γ : ℝ) := by push_cast; ring

theorem rb_jet_component_le (M : E →L[ℝ] E →L[ℝ] ℝ) (i j : Fin 2) :
    |M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖M‖ := by
  have hn : ∀ k : Fin 2, ‖(EuclideanSpace.single k (1 : ℝ) : E)‖ = 1 := fun k => by
    simp [PiLp.norm_single]
  have h := (M (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)
  have hi := M.le_opNorm (EuclideanSpace.single i 1)
  rw [hn, mul_one] at h hi
  rw [← Real.norm_eq_abs]
  exact h.trans hi

theorem rb_jet_component_dist_le (M N : E →L[ℝ] E →L[ℝ] ℝ) (i j : Fin 2) :
    dist (M (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (N (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) ≤ dist M N := by
  rw [Real.dist_eq, @dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup]
  have := rb_jet_component_le (M - N) i j
  simpa using this

theorem rb_holder_const_mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γ K K' : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith K γ f s) (hK : (K : ℝ) ≤ K') :
    HolderOnWith K' γ f s :=
  HolderOnWith.of_dist_le fun x hx y hy => (h.dist_le hx hy).trans (by gcongr)

/-- The radius condition making the absorption constant at most `1/2`. -/
theorem rb_exists_radius {γ : ℝ≥0} (hγ : 0 < γ) {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → r ^ (γ : ℝ) * Θ ≤ 1 / 2 := by
  refine ⟨(1 / (2 * Θ + 2)) ^ ((γ : ℝ)⁻¹), by positivity, fun r hr hrr => ?_⟩
  have h1 : r ^ (γ : ℝ) ≤ ((1 / (2 * Θ + 2)) ^ ((γ : ℝ)⁻¹)) ^ (γ : ℝ) :=
    Real.rpow_le_rpow hr.le hrr γ.coe_nonneg
  have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ', Real.rpow_one] at h1
  calc r ^ (γ : ℝ) * Θ ≤ 1 / (2 * Θ + 2) * Θ := by gcongr
    _ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- **Uniform Hessian bounds for tangential difference quotients** (ours, standard). -/
theorem rb_dq_uniform_hessian {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam) (Ka : ℝ≥0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (x₀ : E), x₀ 0 = 0 → ∀ (Q : Set E) (h₀ : ℝ), 0 < h₀ →
    (∀ x ∈ flatPositive (flatCoordinateL 0) (ball x₀ (√Lam * (4 * r))), ∀ t ∈ Icc 0 h₀,
      x + t • e 1 ∈ Q) →
    ∀ (a : E → Mat₂) (Da : E → Fin 2 → Fin 2 → (E →L[ℝ] ℝ)) (Ka1 Ma1 : ℝ≥0)
      (U : E → ℝ) (dU : E → E →L[ℝ] ℝ) (D2U : E → E →L[ℝ] E →L[ℝ] ℝ) (K0 M0 M1 : ℝ≥0)
      (G : E → ℝ) (DG : E → E →L[ℝ] ℝ) (KG MG : ℝ≥0) (ρ : ℝ),
    (a x₀).IsHermitian →
    (∀ x : E, lam * ‖x‖ ^ 2 ≤ (a x₀).toQuadraticForm' x) →
    (∀ x : E, (a x₀).toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) →
    (∀ i j, HolderOnWith Ka γ (fun x => a x i j)
      (flatPositive (flatCoordinateL 0) (ball x₀ (√Lam * (4 * r))))) →
    (∀ x ∈ Q, ∀ i j, HasFDerivWithinAt (fun y => a y i j) (Da x i j) Q x) →
    (∀ i j, HolderOnWith Ka1 γ (fun x => Da x i j) Q) →
    (∀ x ∈ Q, ∀ i j, ‖Da x i j‖ ≤ Ma1) →
    (∀ x ∈ Q, HasFDerivWithinAt U (dU x) Q x) →
    (∀ x ∈ Q, HasFDerivWithinAt dU (D2U x) Q x) →
    HolderOnWith K0 γ D2U Q → (∀ x ∈ Q, ‖D2U x‖ ≤ M0) → (∀ x ∈ Q, ‖dU x‖ ≤ M1) →
    (∀ x ∈ Q, x 0 = 0 → U x = 0) →
    0 ≤ ρ → ρ + h₀ ≤ √lam * r →
    (∀ x ∈ Q, ρ ≤ dist x x₀ → D2U x = 0) →
    (∀ x ∈ Q, HasFDerivWithinAt G (DG x) Q x) → HolderOnWith KG γ DG Q →
    (∀ x ∈ Q, ‖DG x‖ ≤ MG) →
    (∀ x ∈ Q, contractEllipticJet (a x) (D2U x) = G x) →
    ∃ B : ℝ≥0, ∀ h ∈ Ioc 0 h₀,
      HolderOnWith B γ (fun x => h⁻¹ • (D2U (x + h • e 1) - D2U x))
        (flatPositive (flatCoordinateL 0) (ball x₀ (√Lam * (4 * r)))) ∧
      ∀ x ∈ flatPositive (flatCoordinateL 0) (ball x₀ (√Lam * (4 * r))),
        ‖h⁻¹ • (D2U (x + h • e 1) - D2U x)‖ ≤ B * (2 * (√lam * r)) ^ (γ : ℝ) := by
  obtain ⟨C, hC, hest⟩ :=
    exists_holderOnWith_dirichletVariable_hessian_flatHalfBall_center 0 hγ hγ1
  set A : ℝ := ((√lam)⁻¹) ^ 2 * C * ((√lam)⁻¹) ^ (γ : ℝ) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set Θ : ℝ := A * 4 * Ka * (4 * (4 * √Lam) ^ (γ : ℝ) * (2 * √lam) ^ (γ : ℝ) +
    ((4 * √Lam) ^ (γ : ℝ) + (2 * √lam) ^ (γ : ℝ)) * √Lam ^ (γ : ℝ)) with hΘdef
  have hΘ : 0 ≤ Θ := by positivity
  obtain ⟨r₀, hr₀, hr₀γ⟩ := rb_exists_radius hγ hΘ
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr₀ x₀ hx₀ Q h₀ hh₀ hshift a Da Ka1 Ma1 U dU D2U K0 M0 M1 G DG KG MG ρ hHerm hlo
    hhi hA hDa hDaH hDaM hU hdU hD2H hD2M hdUM hface hρ0 hρ hsupp hG hDGH hDGM hGeq
  set s := √lam * r with hsdef
  set R := √Lam * (4 * r) with hRdef
  set P := flatPositive (flatCoordinateL 0) (ball x₀ R) with hPdef
  set S' := flatPositive (flatCoordinateL 0) (closedBall x₀ s) with hS'def
  have hlL : lam ≤ Lam := by
    have h1 := (hlo (EuclideanSpace.single 0 1)).trans (hhi (EuclideanSpace.single 0 1))
    have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    rw [hn] at h1
    simpa using h1
  have hsl : √lam ≤ √Lam := Real.sqrt_le_sqrt hlL
  have hsq : 0 < √lam := Real.sqrt_pos.2 hlam
  have hs : 0 < s := by positivity
  have h3s : 3 * s < R := by
    simp only [hsdef, hRdef]
    nlinarith
  have hPc : Convex ℝ P :=
    (convex_ball x₀ R).inter (convex_halfSpace_ge (flatCoordinateL 0).isLinear 0)
  have hPQ : P ⊆ Q := fun x hx => by
    simpa using hshift x hx 0 ⟨le_rfl, hh₀.le⟩
  have hPS' : P ∩ closedBall x₀ s ⊆ S' := fun x hx => ⟨hx.2, hx.1.2⟩
  -- the uniform data
  set Mf : ℝ≥0 := MG + 4 * (Ma1 * M0) with hMfdef
  set Kf : ℝ≥0 := KG + 4 * (Ma1 * K0 + Ka1 * M0) with hKfdef
  set m : ℝ := (2 * s) ^ (γ : ℝ) with hmdef
  have hm0 : 0 ≤ m := by positivity
  set δ : ℝ := Ka * R ^ (γ : ℝ) with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  set c : ℝ := A * (r ^ (-(2 + (γ : ℝ))) * (M1 + Mf * (2 * r) ^ 2) + Kf * √Lam ^ (γ : ℝ))
    with hcdef
  set θ : ℝ := A * (r ^ (-(2 + (γ : ℝ))) * (4 * δ * m * (2 * r) ^ 2) +
    4 * (δ + Ka * m) * √Lam ^ (γ : ℝ)) with hθdef
  have hθΘ : θ = r ^ (γ : ℝ) * Θ := by
    have e1 : R ^ (γ : ℝ) = (4 * √Lam) ^ (γ : ℝ) * r ^ (γ : ℝ) := by
      rw [show R = (4 * √Lam) * r by simp only [hRdef]; ring, Real.mul_rpow (by positivity) hr.le]
    have e2 : (2 * s) ^ (γ : ℝ) = (2 * √lam) ^ (γ : ℝ) * r ^ (γ : ℝ) := by
      rw [show 2 * s = (2 * √lam) * r by simp only [hsdef]; ring,
        Real.mul_rpow (by positivity) hr.le]
    have e3 : r ^ (-(2 + (γ : ℝ))) * (r ^ (γ : ℝ) * r ^ (γ : ℝ) * r ^ 2) = r ^ (γ : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1
      push_cast
      ring
    simp only [hθdef, hδdef, hmdef, hΘdef]
    rw [e1, e2]
    linear_combination (A * 4 * Ka * (4 * √Lam) ^ (γ : ℝ) * (2 * √lam) ^ (γ : ℝ) * 4) * e3
  have hθ1 : θ ≤ 1 / 2 := hθΘ ▸ hr₀γ r hr hrr₀
  have hθ0 : 0 ≤ θ := by positivity
  have hc : 0 ≤ c := by positivity
  refine ⟨(c / (1 - θ)).toNNReal, fun h hh => ?_⟩
  have hh0 : 0 < h := hh.1
  have hsh : ∀ x ∈ P, ∀ t ∈ Icc 0 h, x + t • e 1 ∈ Q := fun x hx t ht =>
    hshift x hx t ⟨ht.1, ht.2.trans hh.2⟩
  have hmap : ∀ x ∈ P, x + h • e 1 ∈ Q := fun x hx => hsh x hx h ⟨hh0.le, le_rfl⟩
  set V : E → ℝ := fun x => h⁻¹ • (U (x + h • e 1) - U x) with hVdef
  set dV : E → E →L[ℝ] ℝ := fun x => h⁻¹ • (dU (x + h • e 1) - dU x) with hdVdef
  set D2V : E → E →L[ℝ] E →L[ℝ] ℝ := fun x => h⁻¹ • (D2U (x + h • e 1) - D2U x) with hD2Vdef
  have hshiftD : ∀ x : E, HasFDerivWithinAt (fun y : E => y + h • e 1)
      (ContinuousLinearMap.id ℝ E) P x := fun x =>
    ((hasFDerivAt_id x).add_const _).hasFDerivWithinAt
  have hVd : ∀ x ∈ P, HasFDerivWithinAt V (dV x) P x := by
    intro x hx
    have h1 : HasFDerivWithinAt (fun y => U (y + h • e 1)) (dU (x + h • e 1)) P x := by
      have := (hU _ (hmap x hx)).comp x (hshiftD x) (fun y hy => hmap y hy)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (h1.sub ((hU x (hPQ hx)).mono hPQ)).const_smul h⁻¹
  have hdVd : ∀ x ∈ P, HasFDerivWithinAt dV (D2V x) P x := by
    intro x hx
    have h1 : HasFDerivWithinAt (fun y => dU (y + h • e 1)) (D2U (x + h • e 1)) P x := by
      have := (hdU _ (hmap x hx)).comp x (hshiftD x) (fun y hy => hmap y hy)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (h1.sub ((hdU x (hPQ hx)).mono hPQ)).const_smul h⁻¹
  have hV0 : ∀ x ∈ ball x₀ R, x 0 = 0 → V x = 0 := by
    intro x hx hx0
    have hxP : x ∈ P := ⟨hx, by simp [flatCoordinateL_apply, hx0]⟩
    have h1 : U x = 0 := hface x (hPQ hxP) hx0
    have h2 : U (x + h • e 1) = 0 := hface _ (hmap x hxP) (by rw [rb_shift_coord, hx0])
    simp only [hVdef, h1, h2, sub_zero, smul_zero]
  have hVM : ∀ x ∈ P, |V x| ≤ M1 := fun x hx => by
    have := rb_dq_bound hU hdUM hh0 (hsh x hx)
    rwa [Real.norm_eq_abs] at this
  -- the right side of the equation for `V`
  have hsingle : ∀ i : Fin 2, (EuclideanSpace.single i (1 : ℝ) : E) = e i := fun i => by
    simp [EuclideanSpace.basisFun_apply]
  obtain ⟨F, hFdef⟩ : ∃ F : E → ℝ, F = fun x => contractEllipticJet (a x) (D2V x) := ⟨_, rfl⟩
  obtain ⟨Gq, hGqdef⟩ : ∃ Gq : E → ℝ, Gq = fun x => h⁻¹ • (G (x + h • e 1) - G x) := ⟨_, rfl⟩
  obtain ⟨aq, haqdef⟩ : ∃ aq : Fin 2 → Fin 2 → E → ℝ,
      aq = fun i j x => h⁻¹ • (a (x + h • e 1) i j - a x i j) := ⟨_, rfl⟩
  obtain ⟨dq, hdqdef⟩ : ∃ dq : Fin 2 → Fin 2 → E → ℝ, dq = fun i j x =>
      D2U (x + h • e 1) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := ⟨_, rfl⟩
  have hFeq : ∀ x ∈ P, F x = Gq x - ((aq 0 0 x * dq 0 0 x + aq 0 1 x * dq 0 1 x) +
      (aq 1 0 x * dq 1 0 x + aq 1 1 x * dq 1 1 x)) := by
    intro x hx
    have h1 := hGeq _ (hmap x hx)
    have h2 := hGeq x (hPQ hx)
    simp only [contractEllipticJet, Fin.sum_univ_two] at h1 h2
    subst hFdef hGqdef haqdef hdqdef
    simp only [hD2Vdef, contractEllipticJet, Fin.sum_univ_two,
      smul_eq_mul, ← h1, ← h2, smul_apply, sub_apply]
    ring
  have hGqH : HolderOnWith KG γ Gq P := HolderOnWith.of_dist_le fun x hx y hy => by
    rw [hGqdef]
    exact rb_dq_holder (g := G) (Dg := DG) hG hDGH hh0 (hsh x hx) (hsh y hy)
  have hGqM : ∀ x ∈ P, |Gq x| ≤ MG := fun x hx => by
    rw [hGqdef, ← Real.norm_eq_abs]
    exact rb_dq_bound (g := G) (Dg := DG) hG hDGM hh0 (hsh x hx)
  have haqH : ∀ i j, HolderOnWith Ka1 γ (aq i j) P := fun i j =>
    HolderOnWith.of_dist_le fun x hx y hy => by
      rw [haqdef]
      exact rb_dq_holder (g := fun y => a y i j) (Dg := fun y => Da y i j)
        (fun z hz => hDa z hz i j) (hDaH i j) hh0 (hsh x hx) (hsh y hy)
  have haqM : ∀ i j, ∀ x ∈ P, |aq i j x| ≤ Ma1 := fun i j x hx => by
    rw [haqdef, ← Real.norm_eq_abs]
    exact rb_dq_bound (g := fun y => a y i j) (Dg := fun y => Da y i j)
      (fun z hz => hDa z hz i j) (fun z hz => hDaM z hz i j) hh0 (hsh x hx)
  have hdqH : ∀ i j, HolderOnWith K0 γ (dq i j) P := fun i j =>
    HolderOnWith.of_dist_le fun x hx y hy => by
      rw [hdqdef]
      refine (rb_jet_component_dist_le _ _ i j).trans ?_
      refine (hD2H.dist_le (hmap x hx) (hmap y hy)).trans_eq ?_
      rw [dist_add_right]
  have hdqM : ∀ i j, ∀ x ∈ P, |dq i j x| ≤ M0 := fun i j x hx => by
    rw [hdqdef]
    exact (rb_jet_component_le _ i j).trans (hD2M _ (hmap x hx))
  have hpH : ∀ i j, HolderOnWith (Ma1 * K0 + Ka1 * M0) γ (fun x => aq i j x * dq i j x) P :=
    fun i j => rb_holder_mul_real (haqH i j) (hdqH i j) (haqM i j) (hdqM i j)
  have hFtH : HolderOnWith (KG + ((Ma1 * K0 + Ka1 * M0 + (Ma1 * K0 + Ka1 * M0)) +
      (Ma1 * K0 + Ka1 * M0 + (Ma1 * K0 + Ka1 * M0)))) γ
      (Gq - (((fun x => aq 0 0 x * dq 0 0 x) + (fun x => aq 0 1 x * dq 0 1 x)) +
        ((fun x => aq 1 0 x * dq 1 0 x) + (fun x => aq 1 1 x * dq 1 1 x)))) P :=
    hGqH.sub (((hpH 0 0).add (hpH 0 1)).add ((hpH 1 0).add (hpH 1 1)))
  have hFH : HolderOnWith Kf γ F P := by
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [hFeq x hx, hFeq y hy]
    refine (hFtH.dist_le hx hy).trans_eq ?_
    simp only [hKfdef]
    push_cast
    ring
  have hFM : ∀ x ∈ P, |F x| ≤ Mf := by
    intro x hx
    rw [hFeq x hx]
    have hp : ∀ i j, |aq i j x * dq i j x| ≤ Ma1 * M0 := fun i j => by
      rw [abs_mul]
      exact mul_le_mul (haqM i j x hx) (hdqM i j x hx) (abs_nonneg _) (by positivity)
    have := hGqM x hx
    simp only [hMfdef]
    push_cast
    have := abs_sub (Gq x) ((aq 0 0 x * dq 0 0 x + aq 0 1 x * dq 0 1 x) +
      (aq 1 0 x * dq 1 0 x + aq 1 1 x * dq 1 1 x))
    have := abs_add_three (aq 0 0 x * dq 0 0 x + aq 0 1 x * dq 0 1 x) (aq 1 0 x * dq 1 0 x)
      (aq 1 1 x * dq 1 1 x)
    have := abs_add_le (aq 0 0 x * dq 0 0 x) (aq 0 1 x * dq 0 1 x)
    have := abs_add_le (aq 1 0 x * dq 1 0 x) (aq 1 1 x * dq 1 1 x)
    have := abs_add_le (aq 0 0 x * dq 0 0 x + aq 0 1 x * dq 0 1 x)
      (aq 1 0 x * dq 1 0 x + aq 1 1 x * dq 1 1 x)
    linarith [hp 0 0, hp 0 1, hp 1 0, hp 1 1]
  -- support of the Hessian of `V` and the resulting sup bound
  have hD2V0 : ∀ x ∈ P, ρ + h₀ ≤ dist x x₀ → D2V x = 0 := by
    intro x hx hd
    have h1 : D2U x = 0 := hsupp x (hPQ hx) (by linarith)
    have h2 : D2U (x + h • e 1) = 0 := by
      refine hsupp _ (hmap x hx) ?_
      have h3 := dist_triangle x (x + h • e 1) x₀
      have h4 : dist x (x + h • e 1) = h := by rw [dist_comm, rb_dist_shift, abs_of_pos hh0]
      linarith [hh.2]
    simp only [hD2Vdef, h1, h2]
    ext y z
    simp
  have hMH : ∀ K : ℝ≥0, HolderOnWith K γ D2V P → ∀ x ∈ P, ‖D2V x‖ ≤ K * m := by
    intro K hK x hx
    by_cases hd : ρ + h₀ ≤ dist x x₀
    · rw [hD2V0 x hx hd, ContinuousLinearMap.opNorm_zero]
      positivity
    replace hd : dist x x₀ < ρ + h₀ := lt_of_not_ge hd
    set z := x + (2 * s) • e 1 with hzdef
    have hxz : dist z x = 2 * s := by rw [hzdef, rb_dist_shift, abs_of_pos (by positivity)]
    have hzP : z ∈ P := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball]
        have := dist_triangle z x x₀
        linarith
      · change 0 ≤ (x + (2 * s) • e 1) 0
        rw [rb_shift_coord]
        exact hx.2
    have hz0 : D2V z = 0 := by
      refine hD2V0 z hzP ?_
      have := dist_triangle z x₀ x
      rw [dist_comm x₀ x] at this
      linarith
    calc ‖D2V x‖ = dist (D2V x) (D2V z) := by
          rw [hz0, @dist_zero_right _
            ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup]
      _ ≤ K * dist x z ^ (γ : ℝ) := hK.dist_le hx hzP
      _ = K * m := by rw [dist_comm, hxz]
  -- an initial Hölder constant
  have hK0' : HolderOnWith (h⁻¹.toNNReal * (2 * K0)) γ D2V P := by
    refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    have h1 := hD2H.dist_le (hmap x hx) (hmap y hy)
    have h2 := hD2H.dist_le (hPQ hx) (hPQ hy)
    rw [dist_add_right] at h1
    simp only [hD2Vdef]
    rw [@dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hh0.le), ←
      @dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup]
    have h3 := dist_sub_sub_le (D2U (x + h • e 1)) (D2U x) (D2U (y + h • e 1)) (D2U y)
    push_cast
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hh0.le)]
    calc h⁻¹ * dist (D2U (x + h • e 1) - D2U x) (D2U (y + h • e 1) - D2U y)
        ≤ h⁻¹ * (K0 * dist x y ^ (γ : ℝ) + K0 * dist x y ^ (γ : ℝ)) := by
          gcongr
          linarith
      _ = h⁻¹ * (2 * K0) * dist x y ^ (γ : ℝ) := by ring
  -- one step of the estimate
  have hstep : ∀ K : ℝ≥0, HolderOnWith K γ D2V P →
      HolderOnWith (c + θ * K).toNNReal γ D2V P := by
    intro K hK
    have hMHK := hMH K hK
    have hMH' : ∀ x ∈ P, ‖D2V x‖ ≤ ((K * m.toNNReal : ℝ≥0) : ℝ) := fun x hx => by
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hm0]
      exact hMHK x hx
    have hE := hest hlam hLam hr x₀ hx₀ (a := a) (Mu := M1) (Mf := Mf) (Kf := Kf) (Ka := Ka)
      (MH := K * m.toNNReal) (KH := K) (u := V) (f := F) (d := dV) (h := D2V)
      hHerm hlo hhi hA hV0 (fun x hx => hVM x hx) hVd hdVd hK hMH' hFH (fun x hx => hFM x hx)
      (fun x _ => by rw [hFdef])
    have hE' := rb_holder_extend_zero (T := P) (S := S') hPc hρ hPS' hD2V0 hE
    refine rb_holder_const_mono hE' ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (le_of_eq ?_).trans (Real.le_coe_toNNReal _)
    simp only [hcdef, hθdef, hδdef, hmdef, hAdef]
    push_cast
    rw [hRdef, hsdef, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ √Lam * (4 * r)),
      Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ (2 * (√lam * r)) ^ (γ : ℝ))]
    ring
  have hfin := rb_holder_absorb hc hθ0 (by linarith) hK0' hstep
  refine ⟨hfin, fun x hx => ?_⟩
  exact hMH _ hfin x hx

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_holder_mul_real
#print axioms PLaplaceGenus.rb_jet_component_dist_le
#print axioms PLaplaceGenus.rb_dq_uniform_hessian
