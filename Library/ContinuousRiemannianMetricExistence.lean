import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

open Bundle ContinuousLinearMap Filter Topology
open scoped Manifold ContDiff

namespace Bundle

section Aux

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private noncomputable def innerR : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ

private theorem innerR_apply (v w : F) : innerR v w = inner ℝ v w := rfl

private noncomputable def sq {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    (C : X →L[ℝ] F) : X →L[ℝ] X →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ C).comp ((innerR (F := F)).comp C)

private theorem sq_apply {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousConstSMul ℝ X]
    (C : X →L[ℝ] F) (v w : X) : sq C v w = inner ℝ (C v) (C w) := rfl

private theorem continuous_sq :
    Continuous (fun C : F →L[ℝ] F => sq C) := by
  have : (fun C : F →L[ℝ] F => sq C) =
      fun C => (flipₗᵢ ℝ F F ℝ) ((((flipₗᵢ ℝ F F ℝ) ((innerR (F := F)).comp C))).comp C) := by
    ext C v w
    rfl
  rw [this]
  have h1 : Continuous fun C : F →L[ℝ] F => (innerR (F := F)).comp C :=
    continuous_const.clm_comp continuous_id
  have h2 : Continuous fun C : F →L[ℝ] F => ((flipₗᵢ ℝ F F ℝ) ((innerR (F := F)).comp C)) :=
    (flipₗᵢ ℝ F F ℝ).continuous.comp h1
  exact (flipₗᵢ ℝ F F ℝ).continuous.comp (h2.clm_comp continuous_id)

variable {B : Type*} [TopologicalSpace B]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

omit [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)] [VectorBundle ℝ F E] in
private theorem coordChangeL_eq (e e' : Trivialization F (π F E)) [e.IsLinear ℝ] [e'.IsLinear ℝ]
    {x : B} (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    e.coordChangeL ℝ e' x = (e'.continuousLinearMapAt ℝ x).comp (e.symmL ℝ x) := by
  ext v
  refine (e.coordChangeL_apply e' hx v).trans ?_
  rw [ContinuousLinearMap.comp_apply, e.symmL_apply hx.1,
    e'.continuousLinearMapAt_apply_of_mem ℝ hx.2]

set_option synthInstance.maxHeartbeats 100000 in
private theorem exists_aux {ι : Type*} [Fintype ι] (c : ι → B) (ρ : ι → B → ℝ)
    (hρc : ∀ i, Continuous (ρ i)) (hρ0 : ∀ i b, 0 ≤ ρ i b)
    (hρs : ∀ i, tsupport (ρ i) ⊆ (trivializationAt F E (c i)).baseSet)
    (hpos : ∀ b, ∃ i, 0 < ρ i b) : Nonempty (ContinuousRiemannianMetric F E) := by
  classical
  let A : ∀ i, ∀ b, E b →L[ℝ] F := fun i b =>
    (trivializationAt F E (c i)).continuousLinearMapAt ℝ b
  let G : ∀ b, E b →L[ℝ] E b →L[ℝ] ℝ := fun b =>
    ∑ i, ρ i b • sq (A i b)
  have hG : ∀ b v w, G b v w = ∑ i, ρ i b * inner ℝ (A i b v) (A i b w) := by
    intro b v w
    simp [G, sq_apply]
  have hmem : ∀ i b, 0 < ρ i b → b ∈ (trivializationAt F E (c i)).baseSet := fun i b h =>
    hρs i (subset_tsupport _ (ne_of_gt h))
  let eqv : ∀ i b, 0 < ρ i b → (E b ≃L[ℝ] F) := fun i b h =>
    (trivializationAt F E (c i)).continuousLinearEquivAt ℝ b (hmem i b h)
  have heqv : ∀ i b (h : 0 < ρ i b) v, eqv i b h v = A i b v := by
    intro i b h v
    simp only [eqv, A]
    rw [Trivialization.coe_continuousLinearEquivAt_eq _ (hmem i b h)]
  refine ⟨{ inner := G, symm := ?_, pos := ?_, isVonNBounded := ?_, continuous := ?_ }⟩
  · intro b v w
    simp only [hG]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  · intro b v hv
    obtain ⟨i, hi⟩ := hpos b
    rw [hG]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [real_inner_self_eq_norm_sq]; exact mul_nonneg (hρ0 _ _) (sq_nonneg _)
    · rw [real_inner_self_eq_norm_sq]
      refine mul_pos hi (pow_pos (norm_pos_iff.2 ?_) 2)
      rw [← heqv i b hi]
      exact (map_ne_zero_iff _ (eqv i b hi).injective).2 hv
  · intro b
    obtain ⟨i, hi⟩ := hpos b
    refine Bornology.IsVonNBounded.subset ?_
      ((NormedSpace.isVonNBounded_ball ℝ F (1 / ρ i b + 1)).image
        ((eqv i b hi).symm : F →L[ℝ] E b))
    rintro v (hv : G b v v < 1)
    refine ⟨eqv i b hi v, ?_, (eqv i b hi).symm_apply_apply v⟩
    rw [mem_ball_zero_iff, heqv i b hi]
    have h1 : ρ i b * ‖A i b v‖ ^ 2 ≤ G b v v := by
      rw [hG]
      calc ρ i b * ‖A i b v‖ ^ 2 = ρ i b * inner ℝ (A i b v) (A i b v) := by
            rw [real_inner_self_eq_norm_sq]
        _ ≤ _ := Finset.single_le_sum (f := fun j => ρ j b * inner ℝ (A j b v) (A j b v))
            (fun j _ => by rw [real_inner_self_eq_norm_sq]; exact mul_nonneg (hρ0 _ _) (sq_nonneg _))
            (Finset.mem_univ i)
    have h2 : ‖A i b v‖ ^ 2 < 1 / ρ i b := by
      rw [lt_div_iff₀ hi]; linarith
    nlinarith [norm_nonneg (A i b v), one_div_pos.2 hi]
  · rw [continuous_iff_continuousAt]
    intro b₀
    rw [continuousAt_hom_bundle]
    refine ⟨continuousAt_id, ?_⟩
    have hb₀ : b₀ ∈ (trivializationAt F E b₀).baseSet := FiberBundle.mem_baseSet_trivializationAt' b₀
    let C : ι → B → (F →L[ℝ] F) := fun i x =>
      (((trivializationAt F E b₀).coordChangeL ℝ (trivializationAt F E (c i)) x : F ≃L[ℝ] F) :
        F →L[ℝ] F)
    have hev : ∀ᶠ x in 𝓝 b₀,
        inCoordinates F E (F →L[ℝ] ℝ) (fun x => E x →L[ℝ] ℝ) b₀ x b₀ x (G x) =
          ∑ i, ρ i x • sq (C i x) := by
      filter_upwards [(trivializationAt F E b₀).open_baseSet.mem_nhds hb₀] with x hx
      ext v w
      rw [inCoordinates_apply_eq₂ hx hx (Set.mem_univ _)]
      simp only [hG, sum_apply, smul_apply, sq_apply,
        smul_eq_mul]
      have hl : ∀ r : ℝ, (trivializationAt ℝ (fun _ : B => ℝ) b₀).linearMapAt ℝ x r = r := by
        intro r; simp
      rw [hl]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hρ : ρ i x = 0
      · simp [hρ]
      · have hxi : x ∈ (trivializationAt F E (c i)).baseSet :=
          hmem i x (lt_of_le_of_ne (hρ0 i x) (Ne.symm hρ))
        have hc : ∀ u : F, (trivializationAt F E b₀).coordChangeL ℝ
            (trivializationAt F E (c i)) x u = A i x ((trivializationAt F E b₀).symm x u) := by
          intro u
          have := congrArg (fun L => L u) (coordChangeL_eq _ _ ⟨hx, hxi⟩)
          simpa [A, Trivialization.symmL_apply _ hx] using this
        simp only [C, ContinuousLinearEquiv.coe_coe, hc]
    refine ContinuousAt.congr ?_ (hev.mono fun x hx => hx.symm)
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hi : b₀ ∈ tsupport (ρ i)
    · have hmem' : b₀ ∈ (trivializationAt F E b₀).baseSet ∩ (trivializationAt F E (c i)).baseSet :=
        ⟨hb₀, hρs i hi⟩
      have hco : ContinuousAt (C i) b₀ :=
        (continuousOn_coordChange (R := ℝ) (trivializationAt F E b₀)
          (trivializationAt F E (c i))).continuousAt
          (IsOpen.mem_nhds ((trivializationAt F E b₀).open_baseSet.inter
            (trivializationAt F E (c i)).open_baseSet) hmem')
      exact (hρc i).continuousAt.smul ((continuous_sq.continuousAt).comp hco)
    · have h0 : ρ i =ᶠ[𝓝 b₀] 0 := notMem_tsupport_iff_eventuallyEq.1 hi
      exact ContinuousAt.congr (continuousAt_const (y := (0 : F →L[ℝ] F →L[ℝ] ℝ)))
        (h0.mono fun x hx => by
          dsimp only
          rw [show ρ i x = 0 from hx]; exact (zero_smul ℝ _).symm)

end Aux

end Bundle

open Bundle in
/-- Every real vector bundle over a compact Hausdorff space, with inner product space model fiber,
admits a continuous Riemannian metric. -/
theorem Bundle.exists_continuousRiemannianMetric
    {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousConstSMul ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] :
    Nonempty (Bundle.ContinuousRiemannianMetric F E) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun b : B => (trivializationAt F E b).baseSet)
    (fun b _ => (trivializationAt F E b).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' b))
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (ι := t) (s := Set.univ)
    isClosed_univ (fun i : t => (trivializationAt F E (i : B)).baseSet)
    (fun i => (trivializationAt F E (i : B)).open_baseSet)
    (fun b _ => by
      obtain ⟨i, hi, hb⟩ := Set.mem_iUnion₂.1 (ht.2 (Set.mem_univ b))
      exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hb⟩)
  exact Bundle.exists_aux (fun i : t => (i : B)) (fun i b => ρ i b) (fun i => (ρ i).continuous)
    (fun i b => ρ.nonneg i b) hρ (fun b => ρ.exists_pos (Set.mem_univ b))

open Bundle in
example {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] :
    Nonempty (Bundle.ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin 2))
      (TangentSpace (𝓡∂ 2) : M → Type _)) :=
  Bundle.exists_continuousRiemannianMetric

#print axioms Bundle.exists_continuousRiemannianMetric
