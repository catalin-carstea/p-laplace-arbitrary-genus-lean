import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
noncomputable section
open Set Filter TauCeti Bundle
open scoped Manifold ContDiff BigOperators Topology
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- On a compact oriented surface, a closed smooth one-form has zero integral
on the outward-first oriented boundary. -/
theorem boundaryIntegral_eq_zero_of_closed
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    {φ : RoughForm (𝓡∂ 2) M ℝ 1}
    (hφ : IsSmoothForm (𝓡∂ 2) 1 φ)
    (hc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) φ))
    (hclosed : TauCeti.mextDeriv φ = 0) :
    integralTopForm (boundaryOrientation o) (boundaryRestriction φ) = 0 := by
  have h := integralTopForm_mextDeriv o hφ hc
  rw [hclosed, integralTopForm_zero] at h
  exact h.symm

/-- Stokes reduces a cutoff-form boundary integral to the sum of its finitely
many localized exterior-derivative integrals. -/
theorem boundaryIntegral_eq_sum_localized_derivatives
    {κ : Type*} (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    {φ : RoughForm (𝓡∂ 2) M ℝ 1}
    (hφ : IsSmoothForm (𝓡∂ 2) 1 φ)
    (hc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) φ))
    (s : Finset κ) (β : κ → RoughForm (𝓡∂ 2) M ℝ 2)
    (hβ : ∀ i ∈ s, IntegrableTopForm (β i))
    (hlocal : TauCeti.mextDeriv φ = ∑ i ∈ s, β i) :
    integralTopForm (boundaryOrientation o) (boundaryRestriction φ) =
      ∑ i ∈ s, integralTopForm o (β i) := by
  have h := integralTopForm_mextDeriv o hφ hc
  rw [hlocal, integralTopForm_sum o β s hβ] at h
  exact h.symm

/-- Once each localized integral has been identified with its index, Stokes
sums those indices with the boundary orientation. -/
theorem boundaryWinding_eq_sum_of_localized_indices
    {κ : Type*} (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    {φ : RoughForm (𝓡∂ 2) M ℝ 1}
    (hφ : IsSmoothForm (𝓡∂ 2) 1 φ)
    (hc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) φ))
    (s : Finset κ) (β : κ → RoughForm (𝓡∂ 2) M ℝ 2)
    (hβ : ∀ i ∈ s, IntegrableTopForm (β i))
    (hlocal : TauCeti.mextDeriv φ = ∑ i ∈ s, β i)
    (w : ℝ) (index : κ → ℝ)
    (hboundary : integralTopForm (boundaryOrientation o) (boundaryRestriction φ) = (2 * Real.pi) * w)
    (hindex : ∀ i ∈ s, integralTopForm o (β i) = (2 * Real.pi) * index i) :
    w = ∑ i ∈ s, index i := by
  have h := boundaryIntegral_eq_sum_localized_derivatives o hφ hc s β hβ hlocal
  rw [hboundary] at h
  have hs : (∑ i ∈ s, integralTopForm o (β i)) = (2 * Real.pi) * ∑ i ∈ s, index i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hindex
  rw [hs] at h
  exact mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h

omit [SigmaCompactSpace M] in
/-- A global smooth surface cutoff vanishes near the compact critical set and
is one outside the chosen open union of coordinate disks. -/
theorem exists_smooth_surface_excision_cutoff {K W : Set M}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ ψ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ψ ∧
      (∀ᶠ x in 𝓝ˢ K, ψ x = 0) ∧ (∀ x ∉ W, ψ x = 1) ∧
      (∀ x, ψ x ∈ Icc (0 : ℝ) 1) := by
  obtain ⟨σ, hσ, hσ1, -, hσsupp, hσrange⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset (𝓡∂ 2) hW hKW
  refine ⟨fun x => 1 - σ x, contMDiff_const.sub hσ, ?_, ?_, ?_⟩
  · filter_upwards [hσ1] with x hx
    simp [hx]
  · intro x hx
    have hx' : x ∉ tsupport σ := fun h => hx (hσsupp h)
    simp [image_eq_zero_of_notMem_tsupport hx']
  · intro x
    obtain ⟨h1, h2⟩ := hσrange x
    constructor <;> linarith

omit [SigmaCompactSpace M] [T2Space M] in
/-- Multiplication by a smooth cutoff vanishing near the singular set produces
a globally smooth one-form from a form smooth off that set. -/
theorem smooth_cutoff_form_of_smooth_off {K : Set M}
    (ψ : M → ℝ) (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 ψ)
    (hψ0 : ∀ᶠ x in 𝓝ˢ K, ψ x = 0)
    (α : RoughForm (𝓡∂ 2) M ℝ 1)
    (hα : ∀ x ∉ K, ContMDiffAt (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y => TotalSpace.mk' ((EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y => TangentSpace (𝓡∂ 2) y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) y (α y)) x) :
    IsSmoothForm (𝓡∂ 2) 1 (fun x => ψ x • α x) := by
  rw [isSmoothForm_def]
  intro x
  by_cases hx : x ∈ K
  · have hzero := ((IsSmoothForm.zero (I := 𝓡∂ 2) (F := ℝ) (k := 1) 1).contMDiff x)
    refine hzero.congr_of_eventuallyEq ?_
    filter_upwards [(mem_nhdsSet_iff_forall.mp hψ0) x hx] with y hy
    simp [hy]
  · exact (hψ x).smul_section (hα x hx)

omit [SigmaCompactSpace M] [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The exterior derivative of the cutoff form is supported in the closure
of the selected disk union when the original form is closed off the critical set. -/
theorem cutoff_mextDeriv_tsupport_subset {K W : Set M}
    (hKW : K ⊆ W) (ψ : M → ℝ) (hψ1 : ∀ x ∉ W, ψ x = 1)
    (α : RoughForm (𝓡∂ 2) M ℝ 1)
    (hclosed : ∀ x ∉ K, TauCeti.mextDeriv α x = 0) :
    _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ)
      (TauCeti.mextDeriv (fun x => ψ x • α x)) ⊆ closure W := by
  apply closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hxW
  have hxK : x ∉ K := fun hk => hxW (subset_closure (hKW hk))
  have heq : ∀ᶠ y in 𝓝 x, ψ y • α y = α y := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxW] with y hy
    have hyW : y ∉ W := fun h => hy (subset_closure h)
    simp [hψ1 y hyW]
  have hzero := (mextDeriv_congr_of_eventuallyEq heq).trans (hclosed x hxK)
  exact hx hzero

omit [SigmaCompactSpace M] in
/-- Split a compactly supported continuous top form over finitely many disjoint
open chart windows that cover its support. -/
theorem exists_disjoint_localized_topForms
    {κ : Type*} (s : Finset κ) (K W : κ → Set M)
    (hK : ∀ i, IsCompact (K i)) (hW : ∀ i, IsOpen (W i))
    (hKW : ∀ i, K i ⊆ W i)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (W i) (W j))
    (φ : RoughForm (𝓡∂ 2) M ℝ 2) (hφ : IsSmoothForm (𝓡∂ 2) 0 φ)
    (hφc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) φ))
    (hcover : _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) φ ⊆ ⋃ i ∈ s, K i) :
    ∃ β : κ → RoughForm (𝓡∂ 2) M ℝ 2,
      (∀ i ∈ s, IntegrableTopForm (β i)) ∧
      (∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ W i) ∧
      φ = ∑ i ∈ s, β i := by
  classical
  choose χ hχ hχ1 hχc hχsupp hχrange using fun i =>
    (hK i).exists_contMDiff_one_nhds_tsupport_subset (𝓡∂ 2) (hW i) (hKW i)
  let β (i : κ) : RoughForm (𝓡∂ 2) M ℝ 2 := fun x => χ i x • φ x
  have hb (i : κ) : _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ W i := by
    exact (_root_.tsupport_smul_subset_left (χ i) (show M → (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ from φ)).trans (hχsupp i)
  have hbi (i : κ) : IntegrableTopForm (β i) := by
    have hc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i)) :=
      hφc.of_isClosed_subset (isClosed_tsupport _) (_root_.tsupport_smul_subset_right (χ i)
        (show M → (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ from φ))
    exact (hφ.fun_smul ((hχ i).of_le (by simp))).integrableTopForm hc
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine ⟨β, fun i _ => hbi i, fun i _ => hb i, ?_⟩
  funext x
  by_cases hx : x ∈ _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) φ
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
    have hev : ∀ᶠ y in 𝓝 x, χ i y = 1 := (mem_nhdsSet_iff_forall.mp (hχ1 i)) x hxi
    have hχi : χ i x = 1 := hev.self_of_nhds
    have hother : ∀ j ∈ s, j ≠ i → χ j x = 0 := by
      intro j hj hji
      have hxnot : x ∉ W j := fun hxj => (Set.disjoint_left.mp (hdisj i hi j hj hji.symm)) (hKW i hxi) hxj
      exact image_eq_zero_of_notMem_tsupport (fun h => hxnot (hχsupp j h))
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [β, hχi]
    · intro j hj hji
      simp [β, hother j hj hji]
    · intro hn
      exact (hn hi).elim
  · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [β, hz]

omit [SigmaCompactSpace M] [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- A compact set covered by finitely many disjoint open windows splits into
compact pieces, each lying in its respective window. -/
theorem compact_disjoint_open_cover_pieces
    {κ : Type*} (s : Finset κ) (W : κ → Set M) (hW : ∀ i, IsOpen (W i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (W i) (W j))
    {S : Set M} (hS : IsCompact S) (hcover : S ⊆ ⋃ i ∈ s, W i) :
    ∃ K : κ → Set M, (∀ i, IsCompact (K i)) ∧ (∀ i, K i ⊆ W i) ∧
      S ⊆ ⋃ i ∈ s, K i := by
  classical
  let K (i : κ) : Set M := if i ∈ s then S \ (⋃ j ∈ s.erase i, W j) else ∅
  have hKo (i : κ) : IsOpen (⋃ j ∈ s.erase i, W j) :=
    isOpen_iUnion fun j => isOpen_iUnion fun _ => hW j
  have hKc (i : κ) : IsCompact (K i) := by
    dsimp [K]
    split_ifs
    · exact hS.diff (hKo i)
    · exact isCompact_empty
  have hKsub (i : κ) : K i ⊆ W i := by
    intro x hx
    by_cases hi : i ∈ s
    · have hx' : x ∈ S ∧ x ∉ ⋃ j ∈ s.erase i, W j := by simpa [K, hi] using hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcover hx'.1)
      by_cases hji : j = i
      · simpa [hji] using hxj
      · exact (hx'.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩, hxj⟩)).elim
    · simp [K, hi] at hx
  refine ⟨K, hKc, hKsub, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcover hx)
  refine mem_iUnion₂.mpr ⟨i, hi, ?_⟩
  have hn : x ∉ ⋃ j ∈ s.erase i, W j := by
    intro h
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    exact (Set.disjoint_left.mp (hdisj i hi j hjs hji.symm)) hxi hxj
  simpa [K, hi] using And.intro hx hn

/-- A singular closed form can be cut off near its compact singular set, and
Stokes then splits its boundary integral into actual integrable contributions in
a finite disjoint family of chart windows. -/
theorem exists_surface_excision_stokes_decomposition [CompactSpace M]
    {κ : Type*} (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (s : Finset κ) (V : κ → Set M) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j))
    (hWV : closure W ⊆ ⋃ i ∈ s, V i)
    (α : RoughForm (𝓡∂ 2) M ℝ 1)
    (hα : ∀ x ∉ K, ContMDiffAt (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y => TotalSpace.mk' ((EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y => TangentSpace (𝓡∂ 2) y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) y (α y)) x)
    (hclosed : ∀ x ∉ K, TauCeti.mextDeriv α x = 0) :
    ∃ (ψ : M → ℝ) (β : κ → RoughForm (𝓡∂ 2) M ℝ 2),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ψ ∧ (∀ᶠ x in 𝓝ˢ K, ψ x = 0) ∧
      (∀ x ∉ W, ψ x = 1) ∧
      IsSmoothForm (𝓡∂ 2) 1 (fun x => ψ x • α x) ∧
      (∀ i ∈ s, IntegrableTopForm (β i)) ∧
      (∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ V i) ∧
      TauCeti.mextDeriv (fun x => ψ x • α x) = ∑ i ∈ s, β i ∧
      integralTopForm (boundaryOrientation o) (boundaryRestriction (fun x => ψ x • α x)) =
        ∑ i ∈ s, integralTopForm o (β i) := by
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := exists_smooth_surface_excision_cutoff hK hW hKW
  have hφα := smooth_cutoff_form_of_smooth_off ψ (hψ.of_le (by simp)) hψ0 α hα
  let φ : RoughForm (𝓡∂ 2) M ℝ 1 := fun x => ψ x • α x
  have hc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) φ) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have hdc := φ.isCompact_tsupport_mextDeriv hc
  have hdcover : _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ)
      (TauCeti.mextDeriv φ) ⊆ ⋃ i ∈ s, V i :=
    (cutoff_mextDeriv_tsupport_subset hKW ψ hψ1 α hclosed).trans hWV
  obtain ⟨K', hK'c, hK's, hK'cover⟩ := compact_disjoint_open_cover_pieces s V hV hdisj hdc hdcover
  obtain ⟨β, hβ, hβs, hβsum⟩ := exists_disjoint_localized_topForms s K' V hK'c hV hK's hdisj
    (TauCeti.mextDeriv φ) hφα.continuous_mextDeriv hdc hK'cover
  refine ⟨ψ, β, hψ, hψ0, hψ1, hφα, hβ, hβs, hβsum, ?_⟩
  exact boundaryIntegral_eq_sum_localized_derivatives o hφα hc s β hβ hβsum

set_option linter.unusedSectionVars false in
omit [SigmaCompactSpace M] [T2Space M] in
/-- A cutoff equal to one on the physical boundary preserves the boundary
restriction of the original one-form. -/
theorem boundaryRestriction_cutoff_eq
    (ψ : M → ℝ) (α : RoughForm (𝓡∂ 2) M ℝ 1)
    (hψ : ∀ x ∈ (𝓡∂ 2).boundary M, ψ x = 1) :
    boundaryRestriction (fun x => ψ x • α x) = boundaryRestriction α := by
  funext x
  ext v
  simp [boundaryRestriction_apply, hψ x x.property]

/-- The excision cutoff leaves the actual physical-boundary integral unchanged
when its support windows avoid the boundary. -/
theorem exists_surface_excision_boundary_sum [CompactSpace M]
    {κ : Type*} (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    {K W : Set M} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hWboundary : Disjoint W ((𝓡∂ 2).boundary M))
    (s : Finset κ) (V : κ → Set M) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j))
    (hWV : closure W ⊆ ⋃ i ∈ s, V i)
    (α : RoughForm (𝓡∂ 2) M ℝ 1)
    (hα : ∀ x ∉ K, ContMDiffAt (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y => TotalSpace.mk' ((EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y => TangentSpace (𝓡∂ 2) y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) y (α y)) x)
    (hclosed : ∀ x ∉ K, TauCeti.mextDeriv α x = 0) :
    ∃ β : κ → RoughForm (𝓡∂ 2) M ℝ 2,
      (∀ i ∈ s, IntegrableTopForm (β i)) ∧
      (∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ V i) ∧
      integralTopForm (boundaryOrientation o) (boundaryRestriction α) =
        ∑ i ∈ s, integralTopForm o (β i) := by
  obtain ⟨ψ, β, -, -, hψ1, -, hβ, hβs, -, heq⟩ :=
    exists_surface_excision_stokes_decomposition o hK hW hKW s V hV hdisj hWV α hα hclosed
  have hb : boundaryRestriction (fun x => ψ x • α x) = boundaryRestriction α := by
    apply boundaryRestriction_cutoff_eq
    intro x hx
    exact hψ1 x (fun hxW => (Set.disjoint_left.mp hWboundary) hxW hx)
  rw [hb] at heq
  exact ⟨β, hβ, hβs, heq⟩

omit [SigmaCompactSpace M] [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- On each disjoint window, the localized top form agrees pointwise with
the original top form. -/
theorem localized_topForm_eq_on_window
    {κ : Type*} (s : Finset κ) (V : κ → Set M)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j))
    (η : RoughForm (𝓡∂ 2) M ℝ 2) (β : κ → RoughForm (𝓡∂ 2) M ℝ 2)
    (hβs : ∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ V i)
    (hsum : η = ∑ i ∈ s, β i) {i : κ} (hi : i ∈ s) {x : M} (hx : x ∈ V i) :
    β i x = η x := by
  classical
  have hz : ∀ j ∈ s, j ≠ i → β j x = 0 := by
    intro j hj hji
    have hxj : x ∉ V j := fun hh => (Set.disjoint_left.mp (hdisj i hi j hj hji.symm)) hx hh
    exact image_eq_zero_of_notMem_tsupport (fun hh => hxj (hβs j hj hh))
  rw [hsum]
  simp only [Finset.sum_apply]
  symm
  apply Finset.sum_eq_single i
  · intro j hj hji
    exact hz j hj hji
  · intro hn
    exact (hn hi).elim

omit [SigmaCompactSpace M] [T2Space M] in
/-- On an interior chart point of a localization window, the localized
manifold top form is the ordinary exterior derivative of the chart reading. -/
theorem localized_topForm_inChartAt_eq_extDeriv
    {κ : Type*} (s : Finset κ) (V : κ → Set M)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j))
    (φ : RoughForm (𝓡∂ 2) M ℝ 1) (hφ : IsSmoothForm (𝓡∂ 2) 1 φ)
    (β : κ → RoughForm (𝓡∂ 2) M ℝ 2)
    (hβs : ∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ V i)
    (hsum : mextDeriv φ = ∑ i ∈ s, β i)
    {i : κ} (hi : i ∈ s) (p : M) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ interior (extChartAt (𝓡∂ 2) p).target)
    (hqV : (extChartAt (𝓡∂ 2) p).symm q ∈ V i) :
    (β i).inChartAt p q = extDeriv (φ.inChartAt p) q := by
  have he := localized_topForm_eq_on_window s V hdisj (mextDeriv φ) β hβs hsum hi hqV
  have hh := hφ.inChartAt_mextDeriv_eq_extDeriv p hq
  rw [← hh]
  ext v
  simp only [RoughForm.inChartAt_apply]
  rw [he]

#print axioms boundaryIntegral_eq_zero_of_closed
#print axioms boundaryIntegral_eq_sum_localized_derivatives
#print axioms boundaryWinding_eq_sum_of_localized_indices
#print axioms exists_smooth_surface_excision_cutoff
#print axioms smooth_cutoff_form_of_smooth_off
#print axioms cutoff_mextDeriv_tsupport_subset
#print axioms exists_disjoint_localized_topForms
#print axioms compact_disjoint_open_cover_pieces
#print axioms exists_surface_excision_stokes_decomposition
#print axioms boundaryRestriction_cutoff_eq
#print axioms exists_surface_excision_boundary_sum
#print axioms localized_topForm_eq_on_window
#print axioms localized_topForm_inChartAt_eq_extDeriv
end PLaplaceGenus
