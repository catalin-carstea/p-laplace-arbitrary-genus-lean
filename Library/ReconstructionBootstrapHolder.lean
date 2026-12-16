import ReconstructionBootstrapPremises
import TauCeti.Topology.MetricSpace.Holder

/-!
# Reconstruction, task 2: calculus of the Hölder spaces `RBHolderC`

Elementary closure properties of the spaces `RBHolderC γ S k F` of
`ReconstructionBootstrapPremises` on a convex bounded set `S` of the chart plane on which
derivatives within `S` are unique, for an exponent `0 < γ ≤ 1`:

* `RBHolderC.bdd`, `RBHolderC.congr`, `RBHolderC.subset`, `RBHolderC.succ`, `RBHolderC.le`,
  `RBHolderC.contDiffOn`;
* `RBHolderC.const`, `RBHolderC.add`, `RBHolderC.clm`, `RBHolderC.bilinear`;
* `RBHolderC.comp_smooth`: `q ↦ Ψ(q, v q)` is `C^{k,γ}` when `v` is `C^{k,γ}` with graph in a
  compact convex set `T` on which `Ψ` is `C^∞`.

These are the ingredients of the Schauder bootstrap (ours): the coefficients
`D_ξ P(q, ∂u(q))` of the classical equation have one derivative less than `∂u`.
-/

noncomputable section

open Set Filter Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

namespace RBHolderC

variable {γ : ℝ≥0} {S : Set ChartPlane}

theorem bdd {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPlane → F}
    (h : RBHolderC γ S k F f) : ∃ M : ℝ, ∀ x ∈ S, ‖f x‖ ≤ M := by
  cases k <;> exact h.1

theorem congr {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ChartPlane → F} (hfg : EqOn f g S) (h : RBHolderC γ S k F f) :
    RBHolderC γ S k F g := by
  induction k generalizing F with
  | zero =>
    obtain ⟨⟨M, hM⟩, K, hK⟩ := h
    refine ⟨⟨M, fun x hx => hfg hx ▸ hM x hx⟩, K, fun x hx y hy => ?_⟩
    rw [← hfg hx, ← hfg hy]
    exact hK x hx y hy
  | succ k ih =>
    obtain ⟨⟨M, hM⟩, hd, h'⟩ := h
    refine ⟨⟨M, fun x hx => hfg hx ▸ hM x hx⟩, fun x hx => (hd x hx).congr
      (fun y hy => (hfg hy).symm) (hfg hx).symm, ih (fun x hx => ?_) h'⟩
    exact fderivWithin_congr (fun y hy => (hfg hy).symm) (hfg hx).symm |>.symm

theorem subset {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ChartPlane → F} {S' : Set ChartPlane} (hS' : S' ⊆ S) (hu' : UniqueDiffOn ℝ S')
    (h : RBHolderC γ S k F f) : RBHolderC γ S' k F f := by
  induction k generalizing F with
  | zero =>
    obtain ⟨⟨M, hM⟩, K, hK⟩ := h
    exact ⟨⟨M, fun x hx => hM x (hS' hx)⟩, K, hK.mono hS'⟩
  | succ k ih =>
    obtain ⟨⟨M, hM⟩, hd, h'⟩ := h
    refine ⟨⟨M, fun x hx => hM x (hS' hx)⟩, fun x hx => (hd x (hS' hx)).mono hS',
      congr (fun x hx => ?_) (ih h')⟩
    exact (fderivWithin_subset hS' (hu' x hx) (hd x (hS' hx))).symm

/-- A Lipschitz bound on a set of diameter at most `D` gives a `γ`-Hölder bound, `γ ≤ 1`. -/
theorem holderOnWith_of_lipschitz {F : Type} [NormedAddCommGroup F] {f : ChartPlane → F}
    {D L : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1)
    (hf : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ L * dist x y) :
    HolderOnWith (L * D ^ ((1 : ℝ≥0) - γ : ℝ)) γ f S := by
  have hL : LipschitzOnWith L f S := LipschitzOnWith.of_dist_le_mul hf
  refine hL.holderOnWith.of_le (fun x hx y hy => ?_) hγ1
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hD x hx y hy)

theorem succ {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPlane → F}
    (hSc : Convex ℝ S) {D : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1)
    (h : RBHolderC γ S (k + 1) F f) : RBHolderC γ S k F f := by
  induction k generalizing F with
  | zero =>
    obtain ⟨hM, hd, ⟨M', hM'⟩, _⟩ := h
    refine ⟨hM, _, holderOnWith_of_lipschitz (L := ⟨max M' 0, le_max_right _ _⟩) hD hγ1
      fun x hx y hy => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact hSc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz).hasFDerivWithinAt)
      (fun z hz => (hM' z hz).trans (le_max_left _ _)) hy hx
  | succ k ih =>
    obtain ⟨hM, hd, h'⟩ := h
    exact ⟨hM, hd, ih h'⟩

theorem le {k m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ChartPlane → F}
    (hSc : Convex ℝ S) {D : ℝ≥0} (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1)
    (hmk : m ≤ k) (h : RBHolderC γ S k F f) : RBHolderC γ S m F f := by
  induction k, hmk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih (succ hSc hD hγ1 h)

theorem contDiffOn {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ChartPlane → F} (hSu : UniqueDiffOn ℝ S) (hγ : 0 < γ) (h : RBHolderC γ S k F f) :
    ContDiffOn ℝ k f S := by
  induction k generalizing F with
  | zero =>
    obtain ⟨_, K, hK⟩ := h
    exact contDiffOn_zero.2 (hK.continuousOn hγ)
  | succ k ih =>
    obtain ⟨_, hd, h'⟩ := h
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hSu]
    exact ⟨hd, by simp, ih h'⟩

theorem const {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    RBHolderC γ S k F (fun _ => c) := by
  induction k generalizing F with
  | zero =>
    exact ⟨⟨‖c‖, fun _ _ => le_rfl⟩, 0, (HolderWith.const (C := 0)).holderOnWith S⟩
  | succ k ih =>
    refine ⟨⟨‖c‖, fun _ _ => le_rfl⟩, fun x _ => differentiableWithinAt_const c,
      congr (fun x _ => ?_) (ih 0)⟩
    exact (fderivWithin_const_apply c).symm

theorem add {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ChartPlane → F}
    (hSu : UniqueDiffOn ℝ S) (hf : RBHolderC γ S k F f) (hg : RBHolderC γ S k F g) :
    RBHolderC γ S k F (fun x => f x + g x) := by
  induction k generalizing F with
  | zero =>
    obtain ⟨⟨M, hM⟩, K, hK⟩ := hf
    obtain ⟨⟨M', hM'⟩, K', hK'⟩ := hg
    exact ⟨⟨M + M', fun x hx => (norm_add_le _ _).trans (add_le_add (hM x hx) (hM' x hx))⟩,
      K + K', hK.add hK'⟩
  | succ k ih =>
    obtain ⟨⟨M, hM⟩, hd, h'⟩ := hf
    obtain ⟨⟨M', hM'⟩, hd', h''⟩ := hg
    refine ⟨⟨M + M', fun x hx => (norm_add_le _ _).trans (add_le_add (hM x hx) (hM' x hx))⟩,
      fun x hx => (hd x hx).add (hd' x hx), congr (fun x hx => ?_) (ih h' h'')⟩
    exact (fderivWithin_add (hSu x hx) (hd x hx) (hd' x hx)).symm

theorem clm {k : ℕ} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ChartPlane → F} (hSu : UniqueDiffOn ℝ S)
    (L : F →L[ℝ] G) (hf : RBHolderC γ S k F f) : RBHolderC γ S k G (fun x => L (f x)) := by
  induction k generalizing F G with
  | zero =>
    obtain ⟨⟨M, hM⟩, K, hK⟩ := hf
    refine ⟨⟨‖L‖ * M, fun x hx => (L.le_opNorm _).trans (by gcongr; exact hM x hx)⟩,
      ‖L‖₊ * K, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
    rw [dist_eq_norm, ← map_sub, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact (L.le_opNorm _).trans (by gcongr; rw [← dist_eq_norm]; exact hK.dist_le hx hy)
  | succ k ih =>
    obtain ⟨⟨M, hM⟩, hd, h'⟩ := hf
    refine ⟨⟨‖L‖ * M, fun x hx => (L.le_opNorm _).trans (by gcongr; exact hM x hx)⟩,
      fun x hx => L.differentiableAt.comp_differentiableWithinAt x (hd x hx),
      congr (fun x hx => ?_) (ih (ContinuousLinearMap.compL ℝ ChartPlane F G L) h')⟩
    exact ((L.hasFDerivAt.comp_hasFDerivWithinAt x (hd x hx).hasFDerivWithinAt).fderivWithin
      (hSu x hx)).symm

theorem bdd_nnreal {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ChartPlane → F} (h : RBHolderC γ S k F f) : ∃ M : ℝ≥0, ∀ x ∈ S, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.bdd
  exact ⟨⟨max M 0, le_max_right _ _⟩, fun x hx => (hM x hx).trans (le_max_left _ _)⟩

theorem bilinear_bound {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ChartPlane → F} {g : ChartPlane → G} (B : F →L[ℝ] G →L[ℝ] H) {M M' : ℝ≥0}
    (hM : ∀ x ∈ S, ‖f x‖ ≤ M) (hM' : ∀ x ∈ S, ‖g x‖ ≤ M') :
    ∃ N : ℝ, ∀ x ∈ S, ‖B (f x) (g x)‖ ≤ N :=
  ⟨‖B‖ * M * M', fun x hx => (B.le_opNorm₂ _ _).trans (by gcongr <;> simp [hM x hx, hM' x hx])⟩

theorem bilinear {k : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ChartPlane → F} {g : ChartPlane → G}
    (hSu : UniqueDiffOn ℝ S) (hSc : Convex ℝ S) {D : ℝ≥0}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1)
    (B : F →L[ℝ] G →L[ℝ] H) (hf : RBHolderC γ S k F f) (hg : RBHolderC γ S k G g) :
    RBHolderC γ S k H (fun x => B (f x) (g x)) := by
  obtain ⟨M, hM⟩ := hf.bdd_nnreal
  obtain ⟨M', hM'⟩ := hg.bdd_nnreal
  induction k generalizing F G H M M' with
  | zero =>
    obtain ⟨_, K, hK⟩ := hf
    obtain ⟨_, K', hK'⟩ := hg
    refine ⟨bilinear_bound B hM hM', ‖B‖₊ * (K * M' + M * K'),
      HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
    have hsplit : B (f x) (g x) - B (f y) (g y) = B (f x - f y) (g x) + B (f y) (g x - g y) := by
      simp only [map_sub, sub_apply]; abel
    rw [dist_eq_norm, hsplit]
    have h1 := (B.le_opNorm₂ (f x - f y) (g x)).trans (mul_le_mul_of_nonneg_left
      (hM' x hx) (by positivity))
    have h2 := (B.le_opNorm₂ (f y) (g x - g y))
    have e1 : ‖f x - f y‖ ≤ K * dist x y ^ (γ : ℝ) := by
      rw [← dist_eq_norm]; exact hK.dist_le hx hy
    have e2 : ‖g x - g y‖ ≤ K' * dist x y ^ (γ : ℝ) := by
      rw [← dist_eq_norm]; exact hK'.dist_le hx hy
    have hd0 : 0 ≤ dist x y ^ (γ : ℝ) := by positivity
    push_cast
    calc ‖B (f x - f y) (g x) + B (f y) (g x - g y)‖
        ≤ ‖B‖ * ‖f x - f y‖ * M' + ‖B‖ * ‖f y‖ * ‖g x - g y‖ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ ‖B‖ * (K * dist x y ^ (γ : ℝ)) * M' + ‖B‖ * M * (K' * dist x y ^ (γ : ℝ)) := by
          gcongr
          exact hM y hy
      _ = ‖B‖ * (K * M' + M * K') * dist x y ^ (γ : ℝ) := by ring
  | succ k ih =>
    have hfk := succ hSc hD hγ1 hf
    have hgk := succ hSc hD hγ1 hg
    obtain ⟨_, hd, h'⟩ := hf
    obtain ⟨_, hd', h''⟩ := hg
    obtain ⟨N, hN⟩ := h'.bdd_nnreal
    obtain ⟨N', hN'⟩ := h''.bdd_nnreal
    refine ⟨bilinear_bound B hM hM', fun x hx => ?_, congr (fun x hx => ?_)
      (add hSu (ih (B.precompR ChartPlane) hfk h'' _ hM _ hN')
        (ih (B.precompL ChartPlane) h' hgk _ hN _ hM'))⟩
    · exact (B.hasFDerivWithinAt_of_bilinear (hd x hx).hasFDerivWithinAt
        (hd' x hx).hasFDerivWithinAt).differentiableWithinAt
    · exact (B.fderivWithin_of_bilinear (hd x hx) (hd' x hx) (hSu x hx)).symm

theorem id_prod_eq (A : ChartPlane →L[ℝ] Covector) :
    (ContinuousLinearMap.id ℝ ChartPlane).prod A =
      ContinuousLinearMap.inl ℝ ChartPlane Covector +
        ContinuousLinearMap.compL ℝ ChartPlane Covector (ChartPlane × Covector)
          (ContinuousLinearMap.inr ℝ ChartPlane Covector) A := by
  ext x <;> simp

/-- **Composition with a smooth function of `(q, v q)`.** -/
theorem comp_smooth {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hSu : UniqueDiffOn ℝ S) (hSc : Convex ℝ S) {D : ℝ≥0}
    (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) (hγ1 : γ ≤ 1)
    {T : Set (ChartPlane × Covector)} (hTc : Convex ℝ T) (hTk : IsCompact T)
    (hTu : UniqueDiffOn ℝ T) {Ψ : ChartPlane × Covector → F} (hΨ : ContDiffOn ℝ ∞ Ψ T)
    {v : ChartPlane → Covector} (hvT : ∀ x ∈ S, (x, v x) ∈ T)
    (hv : RBHolderC γ S k Covector v) : RBHolderC γ S k F (fun x => Ψ (x, v x)) := by
  obtain ⟨M, hM⟩ := hTk.exists_bound_of_continuousOn hΨ.continuousOn
  induction k generalizing F Ψ M with
  | zero =>
    obtain ⟨_, K, hK⟩ := hv
    obtain ⟨L, hL⟩ := hΨ.exists_lipschitzOnWith (by simp) hTc hTk
    have hid : HolderOnWith (1 * D ^ ((1 : ℝ≥0) - γ : ℝ)) γ (fun x => x) S :=
      holderOnWith_of_lipschitz hD hγ1 fun x _ y _ => by simp
    have hpair : HolderOnWith (max (1 * D ^ ((1 : ℝ≥0) - γ : ℝ)) K) γ
        (fun x => (x, v x)) S := fun x hx y hy => by
      rw [Prod.edist_eq]
      refine max_le ((hid x hx y hy).trans ?_) ((hK x hx y hy).trans ?_) <;> gcongr <;>
        simp
    have hcomp := hL.holderOnWith.comp hpair (fun x hx => hvT x hx)
    refine ⟨⟨M, fun x hx => hM _ (hvT x hx)⟩, L * max (1 * D ^ ((1 : ℝ≥0) - γ : ℝ)) K, ?_⟩
    simp only [NNReal.coe_one, NNReal.rpow_one, one_mul] at hcomp ⊢
    exact hcomp
  | succ k ih =>
    have hvk := succ hSc hD hγ1 hv
    obtain ⟨_, hd, h'⟩ := hv
    have hDΨ : ContDiffOn ℝ ∞ (fderivWithin ℝ Ψ T) T := hΨ.fderivWithin hTu (by simp)
    obtain ⟨M', hM'⟩ := hTk.exists_bound_of_continuousOn hDΨ.continuousOn
    have hder (x : ChartPlane) (hx : x ∈ S) : HasFDerivWithinAt (fun x => Ψ (x, v x))
        ((fderivWithin ℝ Ψ T (x, v x)).comp
          ((ContinuousLinearMap.id ℝ ChartPlane).prod (fderivWithin ℝ v S x))) S x :=
      ((hΨ.differentiableOn (by simp) _ (hvT x hx)).hasFDerivWithinAt).comp x
        ((hasFDerivWithinAt_id x S).prodMk (hd x hx).hasFDerivWithinAt)
        (fun y hy => hvT y hy)
    have hfirst : RBHolderC γ S k (ChartPlane × Covector →L[ℝ] F)
        (fun x => fderivWithin ℝ Ψ T (x, v x)) := ih hDΨ hvk M' hM'
    have hsecond : RBHolderC γ S k (ChartPlane →L[ℝ] ChartPlane × Covector)
        (fun x => ContinuousLinearMap.inl ℝ ChartPlane Covector +
          ContinuousLinearMap.compL ℝ ChartPlane Covector (ChartPlane × Covector)
            (ContinuousLinearMap.inr ℝ ChartPlane Covector) (fderivWithin ℝ v S x)) :=
      add hSu (const _) (clm hSu _ h')
    refine ⟨⟨M, fun x hx => hM _ (hvT x hx)⟩, fun x hx => (hder x hx).differentiableWithinAt,
      congr (fun x hx => ?_) (bilinear hSu hSc hD hγ1
        (ContinuousLinearMap.compL ℝ ChartPlane (ChartPlane × Covector) F) hfirst hsecond)⟩
    rw [(hder x hx).fderivWithin (hSu x hx), id_prod_eq]
    rfl

end RBHolderC

end PLaplaceGenus

#print axioms PLaplaceGenus.RBHolderC.subset
#print axioms PLaplaceGenus.RBHolderC.le
#print axioms PLaplaceGenus.RBHolderC.contDiffOn
#print axioms PLaplaceGenus.RBHolderC.bilinear
#print axioms PLaplaceGenus.RBHolderC.comp_smooth
