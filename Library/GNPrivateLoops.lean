import GNPrivateLoopsSpike
import PuncturedDoubleSmoothLoopGenerators
import PeriodPrivatePointSeed

/-!
# Period loops with private points on the punctured double

Each smooth-piece generator `γ i` is replaced by the based loop
`σ i ⬝ (σ i)⁻¹ ⬝ γ i`, where `σ i` is a short smooth spike in a chart at the
base point. The new loop is homotopic to `γ i`, so all homotopy-invariant
periods are unchanged. The midpoint of each spike lies on no other loop,
because the finitely many smooth-piece curves have nowhere dense image in the
two-dimensional surface and distinct spikes point in independent directions.
-/

noncomputable section

open Set Function Filter Metric Topology Module MeasureTheory
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.PeriodTopology

section Generic

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- A smooth-piece path has nowhere dense image in a manifold of dimension at
least two. -/
theorem isNowhereDense_range_of_isConcatSmoothPieces (hE : 1 < finrank ℝ E) {a b : X}
    {p : Path a b} (hp : IsConcatSmoothPieces E p) : IsNowhereDense (range p) := by
  obtain ⟨n, z, h₀, h₁, Q, hQ, rfl⟩ := hp
  have hsub : range ((Path.concat z Q).cast h₀.symm h₁.symm) ⊆ {z 0} ∪ ⋃ k, range (Q k) :=
    range_concat_subset z Q
  refine IsNowhereDense.mono hsub (IsNowhereDense.union ?_ (IsNowhereDense.iUnion fun k => ?_))
  · refine (isClosed_singleton.isNowhereDense_iff).mpr (subset_empty_iff.mp ?_)
    have hc : MDifferentiable 𝓘(ℝ) 𝓘(ℝ,E) (fun _ : ℝ => z 0) :=
      (contMDiff_const (n := 1)).mdifferentiable one_ne_zero
    have h := interior_range_eq_empty_of_mdifferentiable hE hc
    rw [← h]
    exact interior_mono (fun _ hx => ⟨0, hx.symm⟩)
  · refine ((isCompact_range (Q k).continuous).isClosed.isNowhereDense_iff).mpr
      (subset_empty_iff.mp ?_)
    have h := interior_range_eq_empty_of_mdifferentiable hE
      ((hQ k).mdifferentiable (by simp))
    rw [← h]
    exact interior_mono (fun _ ⟨t, ht⟩ => ⟨t, (Path.extend_extends' _ t).trans ht⟩)

omit [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem spike_trans_extend_of_le {x₀ y : X} (σ : Path x₀ y) (γ : Path x₀ x₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (σ.trans (σ.symm.trans γ)).extend t = σ.extend (2 * t) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  have h2 : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [Path.extend_apply _ ht', Path.trans_apply]
  split_ifs with h
  · exact (Path.extend_apply _ h2).symm
  · exact absurd ht.2 h

omit [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem spike_trans_homotopic {x₀ y : X} (σ : Path x₀ y) (γ : Path x₀ x₀) :
    (σ.trans (σ.symm.trans γ)).Homotopic γ :=
  ⟨((Path.Homotopy.transAssoc σ σ.symm γ).symm.trans
    ((Path.Homotopy.reflTransSymm σ).symm.hcomp (Path.Homotopy.refl γ))).trans
      (Path.Homotopy.reflTrans γ)⟩

/-- Smooth-piece based loops can be changed within their homotopy classes so
that each acquires a private, locally injective point at parameter `1/4`.
The inserted spikes are smooth and stay in a prescribed neighborhood of the
base point. -/
theorem exists_privateLoops_of_smoothPieces (hE : 1 < finrank ℝ E) {ι : Type*} [Finite ι]
    {x₀ : X} {N : Set X} (hN : N ∈ 𝓝 x₀) (γ : ι → Path x₀ x₀)
    (hγ : ∀ i, IsConcatSmoothPieces E (γ i)) :
    ∃ (y : ι → X) (σ : ∀ i, Path x₀ (y i)) (ρ : ι → Path x₀ x₀),
      (∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ (σ i).extend) ∧ (∀ i, range (σ i) ⊆ N) ∧
      (∀ i, ρ i = (σ i).trans ((σ i).symm.trans (γ i))) ∧
      (∀ i, (ρ i).Homotopic (γ i)) ∧
      (∀ i, InjOn (ρ i).extend (Icc 0 (1 / 2))) ∧
      (∀ i, (ρ i).extend (1 / 4) = (σ i).extend (1 / 2)) ∧
      ∀ i j, j ≠ i → (ρ i).extend (1 / 4) ∉ range (ρ j) := by
  let B := ⋃ j, range (γ j)
  have hB : IsNowhereDense B :=
    IsNowhereDense.iUnion fun j => isNowhereDense_range_of_isConcatSmoothPieces hE (hγ j)
  obtain ⟨y, σ, hσs, hσN, hσinj, hσB, hσσ⟩ := exists_private_spikes hE (ι := ι) x₀ hN hB
  have hquarter (i : ι) : ((σ i).trans ((σ i).symm.trans (γ i))).extend (1 / 4) =
      (σ i).extend (1 / 2) := by
    rw [spike_trans_extend_of_le _ _ ⟨by norm_num, by norm_num⟩]
    norm_num
  refine ⟨y, σ, fun i => (σ i).trans ((σ i).symm.trans (γ i)), hσs, hσN, fun _ => rfl,
    fun i => spike_trans_homotopic _ _, fun i => ?_, hquarter, fun i j hij => ?_⟩
  · intro s hs s' hs' h
    rw [spike_trans_extend_of_le _ _ hs, spike_trans_extend_of_le _ _ hs'] at h
    have := hσinj i ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ h
    linarith
  · simp only [hquarter, Path.trans_range, Path.symm_range, mem_union, not_or]
    exact ⟨hσσ i j hij, hσσ i j hij, fun h => hσB i (mem_iUnion_of_mem j h)⟩

end Generic

section Caller

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A based loop with range inside `S`, viewed as a cycle of the subspace. -/
def loopCycle (S : Set X) {x₀ : X} (ρ : Path x₀ x₀) (h : range ρ ⊆ S) : Cycle S where
  path := ⟨fun t => ⟨ρ t, h ⟨t, rfl⟩⟩, (ρ.continuous.subtype_mk _)⟩
  closes := Subtype.ext (by simp)

omit [T2Space X] in
theorem range_subset_of_range_extend_subset {x y : X} (p : Path x y) {S : Set X}
    (h : range p.extend ⊆ S) : range p ⊆ S :=
  fun _ ⟨t, ht⟩ => h ⟨t, (Path.extend_extends' p t).trans ht⟩

omit [T2Space X] in
theorem loopCycle_extend (S : Set X) {x₀ : X} (ρ : Path x₀ x₀) (h : range ρ ⊆ S) (t : ℝ) :
    ((loopCycle S ρ h).extend t : X) = ρ.extend t :=
  rfl

/-- Caller: loops with a private locally injective point at parameter `1/4`
feed the exponential period seed on any compact set containing them. -/
theorem exists_exponential_periodSeed_of_privateLoops {ι : Type*} [Fintype ι] {x₀ : X}
    (ρ : ι → Path x₀ x₀) (hinj : ∀ i, InjOn (ρ i).extend (Icc 0 (1 / 2)))
    (hpriv : ∀ i j, j ≠ i → (ρ i).extend (1 / 4) ∉ range (ρ j))
    (S : Set X) (hS : IsCompact S) (hsub : ∀ i, range (ρ i) ⊆ S)
    [MeasurableSpace S] [BorelSpace S]
    (D : ι → C(X, ℂ)) (hn : ∀ i, D i ((ρ i).extend (1 / 4)) ≠ 0) (target : ι → ℂ) :
    ∃ L : C(S, ℂ), ∀ j,
      (∫ x, Complex.exp (L x) * D j x ∂(loopCycle S (ρ j) (hsub j)).parameterMeasure) =
        target j := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let g (i : ι) := loopCycle S (ρ i) (hsub i)
  let D' (i : ι) : C(S, ℂ) := (D i).restrict S
  have h := exists_exponential_periodSeed_of_privatePoints g D' (fun _ => 1 / 4)
    (fun _ => ⟨by norm_num, by norm_num⟩) ?_ ?_ (fun i => hn i) target
  · exact h
  · intro i j hij ⟨t, ht⟩
    apply hpriv i j hij
    refine ⟨t, ?_⟩
    have := congrArg Subtype.val ht
    exact this
  · intro i
    refine ⟨Ioo 0 (1 / 2), isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩, ?_⟩
    intro s hs s' hs' hss
    exact hinj i (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs')
      (congrArg Subtype.val hss)

end Caller

section Surface

universe u

open SurfaceExtension SurfaceDouble

local notation "HS" => (𝓡∂ 2)
local notation "H₂" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- Stage E4. On the actual punctured double, finitely many based loops
generate the fundamental group, are homotopic to smooth-piece generators,
and each carries a private locally injective point at parameter `1/4`, on a
smooth spike inside any prescribed neighborhood of the base point. -/
theorem exists_private_generating_loops_of_puncturedDouble (d : Data M) (b : Boundary M) :
    ∃ (D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)}),
      IsCompact D.core ∧ ConnectedSpace D.core ∧
      range (front d) ⊆ D.core ∧
      range (Subtype.val ∘ retainedCylinder d b) ⊆ D.core ∧
      ∀ x : D.core, ∀ N : Set (Punctured d b), N ∈ 𝓝 (D.includeCore x : Punctured d b) →
        ∃ (ι : Type u) (_ : Fintype ι)
          (γ ρ : ι → Path (X := Punctured d b) (D.includeCore x : Punctured d b)
            (D.includeCore x : Punctured d b))
          (y : ι → Punctured d b)
          (σ : ∀ i, Path (X := Punctured d b) (D.includeCore x : Punctured d b) (y i)),
          (∀ i, IsConcatSmoothPieces (X := Punctured d b) E₂ (γ i)) ∧
          Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ ∧
          Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦ρ i⟧)) = ⊤ ∧
          (∀ i, (ρ i).Homotopic (γ i)) ∧
          (∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E₂) ∞ (σ i).extend) ∧ (∀ i, range (σ i).extend ⊆ N) ∧
          (∀ i, ρ i = (σ i).trans ((σ i).symm.trans (γ i))) ∧
          (∀ i, InjOn (ρ i).extend (Icc 0 (1 / 2))) ∧
          (∀ i, (ρ i).extend (1 / 4) ∈ N) ∧
          ∀ i j, j ≠ i → (ρ i).extend (1 / 4) ∉ range (ρ j).extend := by
  classical
  obtain ⟨D, hc, hconn, hfront, hcollar, hgen⟩ :=
    exists_smoothPiece_generating_loops_of_puncturedDouble d b
  refine ⟨D, hc, hconn, hfront, hcollar, fun x N hN => ?_⟩
  obtain ⟨ι, hι, γ, hγs, hγ⟩ := hgen x
  have hE : 1 < finrank ℝ E₂ := by rw [finrank_euclideanSpace_fin]; norm_num
  let P := Punctured d b
  let : ChartedSpace E₂ P := inferInstanceAs (ChartedSpace E₂ (Punctured d b))
  let : IsManifold (𝓡 2) ∞ P := inferInstanceAs (IsManifold (𝓡 2) ∞ (Punctured d b))
  let : T2Space P := inferInstanceAs (T2Space (Punctured d b))
  let x₀ : P := D.includeCore x
  let γ' : ι → Path x₀ x₀ := γ
  have hN' : N ∈ 𝓝 x₀ := hN
  have hγ' : Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ' i⟧)) = ⊤ := hγ
  obtain ⟨y, σ, ρ, hσs, hσN, hρ, hhom, hinj, hq, hpriv⟩ :=
    exists_privateLoops_of_smoothPieces (X := P) (E := E₂) hE hN' γ' hγs
  have he (i : ι) : FundamentalGroup.fromPath ⟦ρ i⟧ = FundamentalGroup.fromPath ⟦γ' i⟧ :=
    congrArg CategoryTheory.End.of (Path.Homotopic.Quotient.eq.mpr (hhom i))
  refine ⟨ι, Fintype.ofFinite ι, γ, ρ, y, σ, hγs, hγ, ?_, hhom, hσs,
    fun i _ ⟨t, ht⟩ => hσN i ⟨_, ht⟩, hρ, hinj,
    fun i => (hq i).symm ▸ hσN i ⟨⟨1 / 2, by norm_num, by norm_num⟩,
      (Path.extend_extends' (σ i) ⟨1 / 2, by norm_num, by norm_num⟩).symm⟩,
    fun i j hij ⟨t, ht⟩ => hpriv i j hij ⟨_, ht⟩⟩
  change Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦ρ i⟧)) = ⊤
  simpa only [he] using hγ'

/-- Stage E4 caller: the private loops on the punctured double feed the
checked exponential period seed on every compact set containing them. -/
theorem exists_exponential_periodSeed_of_puncturedDouble (d : Data M) (b : Boundary M) :
    ∃ (D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)}),
      IsCompact D.core ∧ ConnectedSpace D.core ∧
      range (front d) ⊆ D.core ∧
      range (Subtype.val ∘ retainedCylinder d b) ⊆ D.core ∧
      ∀ x : D.core, ∀ N : Set (Punctured d b), N ∈ 𝓝 (D.includeCore x : Punctured d b) →
        ∃ (ι : Type u) (_ : Fintype ι)
          (γ ρ : ι → Path (X := Punctured d b) (D.includeCore x : Punctured d b)
            (D.includeCore x : Punctured d b)),
          (∀ i, IsConcatSmoothPieces (X := Punctured d b) E₂ (γ i)) ∧
          Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦ρ i⟧)) = ⊤ ∧
          (∀ i, (ρ i).Homotopic (γ i)) ∧
          (∀ i, (ρ i).extend (1 / 4) ∈ N) ∧
          ∀ (S : Set (Punctured d b)), IsCompact S → ∀ (hsub : ∀ i, range (ρ i).extend ⊆ S)
            [MeasurableSpace S] [BorelSpace S]
            (F : ι → C(Punctured d b, ℂ)), (∀ i, F i ((ρ i).extend (1 / 4)) ≠ 0) →
            ∀ target : ι → ℂ, ∃ L : C(S, ℂ), ∀ j,
              (∫ z, Complex.exp (L z) * F j z
                ∂(loopCycle S (ρ j)
                  (range_subset_of_range_extend_subset (ρ j) (hsub j))).parameterMeasure) =
                target j := by
  obtain ⟨D, hc, hconn, hfront, hcollar, h⟩ :=
    exists_private_generating_loops_of_puncturedDouble d b
  refine ⟨D, hc, hconn, hfront, hcollar, fun x N hN => ?_⟩
  obtain ⟨ι, hι, γ, ρ, y, σ, hγs, -, hρ, hhom, -, -, -, hinj, hN', hpriv⟩ := h x N hN
  refine ⟨ι, hι, γ, ρ, hγs, hρ, hhom, hN', fun S hS hsub _ _ F hn target =>
    exists_exponential_periodSeed_of_privateLoops ρ hinj
      (fun i j hij ⟨t, ht⟩ => hpriv i j hij ⟨t, (Path.extend_extends' _ t).trans ht⟩) S hS
      (fun j => range_subset_of_range_extend_subset (ρ j) (hsub j)) F hn target⟩

end Surface

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_privateLoops_of_smoothPieces
#print axioms PLaplaceGenus.PeriodTopology.exists_exponential_periodSeed_of_privateLoops
#print axioms PLaplaceGenus.PeriodTopology.exists_private_generating_loops_of_puncturedDouble
#print axioms PLaplaceGenus.PeriodTopology.exists_exponential_periodSeed_of_puncturedDouble
