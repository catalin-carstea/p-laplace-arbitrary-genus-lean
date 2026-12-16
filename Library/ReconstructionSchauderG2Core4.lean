import ReconstructionSchauderG2Core3

/-!
# Reconstruction, premise G2: the tangential `C^{1,γ}` regularity of `∂₁∇U`

* `rb_tangential_core` (ours, standard): the combination of `rb_dq_uniform_hessian` and
  `rb_tangential_hessian_limit`: for a `C²` function `U` on a convex set `Q` vanishing on the face
  `{x₀ = 0}`, with Hessian supported near a face point `x₀`, solving `aⁱʲ∂ᵢ∂ⱼU = G` with `C^{1,γ}`
  data, the derivatives `∂₁∂ᵢU` are `C^{1,γ}` on a half ball at `x₀`;
* `RBHolderC.translate`: the spaces `RBHolderC` are translation invariant;
* `rb_tangential_core_shift`: the same with the face `{x₀ = c}` at any height `c`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology Pointwise

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- **Tangential regularity of the mixed derivatives** (ours, standard). -/
theorem rb_tangential_core {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {lam Lam : ℝ}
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
    ∀ i : Fin 2, RBHolderC γ (rrClosedPatch x₀ (√lam * r)) 1 ℝ (fun x => D2U x (e 1) (e i)) := by
  obtain ⟨r₀, hr₀, hunif⟩ := rb_dq_uniform_hessian hγ hγ1 hlam hLam Ka
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr₀ x₀ hx₀ Q h₀ hh₀ hshift a Da Ka1 Ma1 U dU D2U K0 M0 M1 G DG KG MG ρ hHerm hlo
    hhi hA hDa hDaH hDaM hU hdU hD2H hD2M hdUM hface hρ0 hρ hsupp hG hDGH hDGM hGeq i
  obtain ⟨B, hB⟩ := hunif r hr hrr₀ x₀ hx₀ Q h₀ hh₀ hshift a Da Ka1 Ma1 U dU D2U K0 M0 M1 G DG
    KG MG ρ hHerm hlo hhi hA hDa hDaH hDaM hU hdU hD2H hD2M hdUM hface hρ0 hρ hsupp hG hDGH
    hDGM hGeq
  have hlL : lam ≤ Lam := by
    have h1 := (hlo (EuclideanSpace.single 0 1)).trans (hhi (EuclideanSpace.single 0 1))
    have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ = 1 := by simp [PiLp.norm_single]
    rw [hn] at h1
    simpa using h1
  have hsR : √lam * r < √Lam * (4 * r) := by
    have := Real.sqrt_le_sqrt hlL
    have := Real.sqrt_pos.2 hlam
    nlinarith
  have hSP : rrClosedPatch x₀ (√lam * r) ⊆
      flatPositive (flatCoordinateL 0) (ball x₀ (√Lam * (4 * r))) := fun x hx =>
    ⟨closedBall_subset_ball hsR hx.1, hx.2⟩
  have hPQ : flatPositive (flatCoordinateL 0) (ball x₀ (√Lam * (4 * r))) ⊆ Q := fun x hx => by
    simpa using hshift x hx 0 ⟨le_rfl, hh₀.le⟩
  exact rb_tangential_hessian_limit hγ (by rw [hx₀]) (by positivity) hh₀
    (fun x hx => hshift x (hSP hx)) hdU ((hD2H.continuousOn hγ).mono (hSP.trans hPQ))
    (B' := B * ((2 * (√lam * r)) ^ (γ : ℝ)).toNNReal)
    (fun h hh => ⟨(hB h hh).1.mono hSP, fun x hx => ((hB h hh).2 x (hSP hx)).trans
      (by rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)])⟩) i

/-- **Translation invariance of `RBHolderC`.** -/
theorem RBHolderC.translate {γ : ℝ≥0} {S : Set E} {k : ℕ} {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (v : E) (h : RBHolderC γ S k F (fun x => f (x + v))) :
    RBHolderC γ (v +ᵥ S) k F f := by
  induction k generalizing F f with
  | zero =>
    obtain ⟨⟨M, hM⟩, K, hK⟩ := h
    refine ⟨⟨M, fun y hy => ?_⟩, K, HolderOnWith.of_dist_le fun y hy y' hy' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
      have := hM x hx
      rwa [vadd_eq_add, add_comm]
    · obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
      obtain ⟨x', hx', rfl⟩ := Set.mem_vadd_set.1 hy'
      have := hK.dist_le hx hx'
      simp only [vadd_eq_add]
      rw [add_comm v x, add_comm v x', dist_add_right]
      exact this
  | succ k ih =>
    obtain ⟨⟨M, hM⟩, hd, h'⟩ := h
    refine ⟨⟨M, fun y hy => ?_⟩, fun y hy => ?_, ih ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
      have := hM x hx
      rwa [vadd_eq_add, add_comm]
    · obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.1 hy
      have := (differentiableWithinAt_comp_add_right v).1 (hd x hx)
      rwa [vadd_eq_add, add_comm]
    · refine h'.congr fun x _ => ?_
      exact fderivWithin_comp_add_right v

theorem rb_hasFDerivWithinAt_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {L : E →L[ℝ] F} {Q : Set E} (v : E) {x : E}
    (h : HasFDerivWithinAt g L Q (x + v)) :
    HasFDerivWithinAt (fun y => g (y + v)) L {y | y + v ∈ Q} x := by
  have htr : HasFDerivWithinAt (fun y : E => y + v) (ContinuousLinearMap.id ℝ E)
      {y | y + v ∈ Q} x := ((hasFDerivAt_id x).add_const v).hasFDerivWithinAt
  have := h.comp x htr (fun y hy => hy)
  rwa [ContinuousLinearMap.comp_id] at this

theorem rb_holderOnWith_shift {F : Type*} [PseudoMetricSpace F] {γ K : ℝ≥0} {g : E → F}
    {Q : Set E} (v : E) (h : HolderOnWith K γ g Q) :
    HolderOnWith K γ (fun y => g (y + v)) {y | y + v ∈ Q} :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    have := h.dist_le hx hy
    rwa [dist_add_right] at this

theorem rb_shift_vector_apply (c : ℝ) (x : E) :
    (x + c • (EuclideanSpace.single 0 1 : E)) 0 = x 0 + c := by
  simp

/-- **Tangential regularity of the mixed derivatives, face at any height** (ours, standard). -/
theorem rb_tangential_core_shift {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam) (Ka : ℝ≥0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
    ∀ (x₀ : E) (Q : Set E) (h₀ : ℝ), 0 < h₀ →
    (∀ x ∈ ball x₀ (√Lam * (4 * r)) ∩ {x : E | x₀ 0 ≤ x 0}, ∀ t ∈ Icc 0 h₀,
      x + t • e 1 ∈ Q) →
    ∀ (a : E → Mat₂) (Da : E → Fin 2 → Fin 2 → (E →L[ℝ] ℝ)) (Ka1 Ma1 : ℝ≥0)
      (U : E → ℝ) (dU : E → E →L[ℝ] ℝ) (D2U : E → E →L[ℝ] E →L[ℝ] ℝ) (K0 M0 M1 : ℝ≥0)
      (G : E → ℝ) (DG : E → E →L[ℝ] ℝ) (KG MG : ℝ≥0) (ρ : ℝ),
    (a x₀).IsHermitian →
    (∀ x : E, lam * ‖x‖ ^ 2 ≤ (a x₀).toQuadraticForm' x) →
    (∀ x : E, (a x₀).toQuadraticForm' x ≤ Lam * ‖x‖ ^ 2) →
    (∀ i j, HolderOnWith Ka γ (fun x => a x i j) (ball x₀ (√Lam * (4 * r)) ∩ {x : E | x₀ 0 ≤ x 0})) →
    (∀ x ∈ Q, ∀ i j, HasFDerivWithinAt (fun y => a y i j) (Da x i j) Q x) →
    (∀ i j, HolderOnWith Ka1 γ (fun x => Da x i j) Q) →
    (∀ x ∈ Q, ∀ i j, ‖Da x i j‖ ≤ Ma1) →
    (∀ x ∈ Q, HasFDerivWithinAt U (dU x) Q x) →
    (∀ x ∈ Q, HasFDerivWithinAt dU (D2U x) Q x) →
    HolderOnWith K0 γ D2U Q → (∀ x ∈ Q, ‖D2U x‖ ≤ M0) → (∀ x ∈ Q, ‖dU x‖ ≤ M1) →
    (∀ x ∈ Q, x 0 = x₀ 0 → U x = 0) →
    0 ≤ ρ → ρ + h₀ ≤ √lam * r →
    (∀ x ∈ Q, ρ ≤ dist x x₀ → D2U x = 0) →
    (∀ x ∈ Q, HasFDerivWithinAt G (DG x) Q x) → HolderOnWith KG γ DG Q →
    (∀ x ∈ Q, ‖DG x‖ ≤ MG) →
    (∀ x ∈ Q, contractEllipticJet (a x) (D2U x) = G x) →
    ∀ i : Fin 2, RBHolderC γ (closedBall x₀ (√lam * r) ∩ {x : E | x₀ 0 ≤ x 0}) 1 ℝ
      (fun x => D2U x (e 1) (e i)) := by
  obtain ⟨r₀, hr₀, hcore⟩ := rb_tangential_core hγ hγ1 hlam hLam Ka
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr₀ x₀ Q h₀ hh₀ hshift a Da Ka1 Ma1 U dU D2U K0 M0 M1 G DG KG MG ρ hHerm hlo
    hhi hA hDa hDaH hDaM hU hdU hD2H hD2M hdUM hface hρ0 hρ hsupp hG hDGH hDGM hGeq i
  set v : E := (x₀ 0) • (EuclideanSpace.single 0 1 : E) with hvdef
  set y₀ : E := x₀ - v with hy₀def
  have hy₀v : y₀ + v = x₀ := sub_add_cancel x₀ v
  have hy₀ : y₀ 0 = 0 := by
    have := rb_shift_vector_apply (x₀ 0) y₀
    rw [hy₀v] at this
    linarith
  set Q' : Set E := {y | y + v ∈ Q} with hQ'def
  have hPmap : ∀ x ∈ flatPositive (flatCoordinateL 0) (ball y₀ (√Lam * (4 * r))),
      x + v ∈ ball x₀ (√Lam * (4 * r)) ∩ {x : E | x₀ 0 ≤ x 0} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · rw [mem_ball, ← hy₀v, dist_add_right]
      exact hx.1
    · change x₀ 0 ≤ (x + v) 0
      rw [hvdef, rb_shift_vector_apply]
      have : 0 ≤ x 0 := hx.2
      linarith
  have h := hcore r hr hrr₀ y₀ hy₀ Q' h₀ hh₀
    (fun x hx t ht => by
      change x + t • e 1 + v ∈ Q
      rw [add_right_comm]
      exact hshift _ (hPmap x hx) t ht)
    (fun x => a (x + v)) (fun x => Da (x + v)) Ka1 Ma1 (fun x => U (x + v))
    (fun x => dU (x + v)) (fun x => D2U (x + v)) K0 M0 M1 (fun x => G (x + v))
    (fun x => DG (x + v)) KG MG ρ (by simpa [hy₀v] using hHerm) (by simpa [hy₀v] using hlo)
    (by simpa [hy₀v] using hhi)
    (fun i j => HolderOnWith.of_dist_le fun x hx y hy => by
      have := (hA i j).dist_le (hPmap x hx) (hPmap y hy)
      rwa [dist_add_right] at this)
    (fun x hx i j => rb_hasFDerivWithinAt_shift v (hDa _ hx i j))
    (fun i j => rb_holderOnWith_shift v (hDaH i j)) (fun x hx i j => hDaM _ hx i j)
    (fun x hx => rb_hasFDerivWithinAt_shift v (hU _ hx))
    (fun x hx => rb_hasFDerivWithinAt_shift v (hdU _ hx))
    (rb_holderOnWith_shift v hD2H) (fun x hx => hD2M _ hx) (fun x hx => hdUM _ hx)
    (fun x hx hx0 => hface _ hx (by rw [hvdef, rb_shift_vector_apply, hx0, zero_add]))
    hρ0 hρ (fun x hx hd => hsupp _ hx (by rw [← hy₀v, dist_add_right]; exact hd))
    (fun x hx => rb_hasFDerivWithinAt_shift v (hG _ hx)) (rb_holderOnWith_shift v hDGH)
    (fun x hx => hDGM _ hx) (fun x hx => hGeq _ hx) i
  have ht := RBHolderC.translate (f := fun x => D2U x (e 1) (e i)) v h
  have hset : v +ᵥ rrClosedPatch y₀ (√lam * r) =
      closedBall x₀ (√lam * r) ∩ {x : E | x₀ 0 ≤ x 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · show dist (v + y) x₀ ≤ √lam * r
        rw [add_comm, ← hy₀v, dist_add_right]
        exact hy.1
      · change x₀ 0 ≤ (v + y) 0
        rw [add_comm, hvdef, rb_shift_vector_apply]
        have : 0 ≤ y 0 := hy.2
        linarith
    · intro hx
      refine ⟨x - v, ⟨?_, ?_⟩, show v + (x - v) = x by abel⟩
      · rw [mem_closedBall, hy₀def, dist_sub_right]
        exact hx.1
      · change 0 ≤ (x - v) 0
        have h1 : (x - v) + v = x := sub_add_cancel x v
        have h2 := rb_shift_vector_apply (x₀ 0) (x - v)
        rw [← hvdef, h1] at h2
        have : x₀ 0 ≤ x 0 := hx.2
        linarith
  rwa [hset] at ht

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_tangential_core
#print axioms PLaplaceGenus.RBHolderC.translate
#print axioms PLaplaceGenus.rb_tangential_core_shift
