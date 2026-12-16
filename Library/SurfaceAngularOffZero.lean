import SurfaceAngularWindingSum
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
open Bundle TauCeti Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

theorem surfaceAngularForm_smoothAt_of_contMDiffAt {f : M → ℂ}
    {x : M} (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x) (hx : f x ≠ 0) :
    ContMDiffAt (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y => TotalSpace.mk' ((EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) (E := fun y => TangentSpace (𝓡∂ 2) y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) y
        (surfaceAngularForm f y)) x := by
  exact ContMDiffAt.mpullback_form (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℂ)) (f := f)
    (x := x) (m := 1) (n := 2) («ω» := angularFormAsRough)
    (planarAngularForm_smoothSectionAt hx) hf (by norm_num)

theorem surfaceAngularForm_closedAt_of_contMDiffAt {f : M → ℂ}
    {x : M} (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x) (hx : f x ≠ 0) :
    mextDeriv (surfaceAngularForm f) x = 0 := by
  have h := mpullback_mextDeriv_at (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℂ)) (f := f)
    (x := x) (φ := angularFormAsRough) hf (planarAngularForm_smoothSectionAt hx)
  have hz : mextDeriv angularFormAsRough (f x) = 0 := by
    rw [mextDeriv_eq_extDeriv]
    exact planarAngularForm_extDeriv_eq_zero hx
  ext v
  change mextDeriv (mpullback (𝓡∂ 2) 𝓘(ℝ, ℂ) f angularFormAsRough) x v = 0
  rw [← h]
  simp [mpullback_apply, hz]

theorem surfaceAngularForm_excision_local_readings_offZero [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    {κ : Type*} (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (f : M → ℂ) (hf : ∀ x, f x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hfin : {x | f x = 0}.Finite)
    {W : Set M} (hW : IsOpen W) (hzeros : {x | f x = 0} ⊆ W)
    (hWboundary : Disjoint W ((𝓡∂ 2).boundary M))
    (s : Finset κ) (V : κ → Set M) (hV : ∀ i, IsOpen (V i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (V i) (V j))
    (hWV : closure W ⊆ ⋃ i ∈ s, V i) :
    ∃ (ψ : M → ℝ) (β : κ → RoughForm (𝓡∂ 2) M ℝ 2),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ψ ∧
      (∀ᶠ x in 𝓝ˢ {x | f x = 0}, ψ x = 0) ∧ (∀ x ∉ W, ψ x = 1) ∧
      (∀ i ∈ s, IntegrableTopForm (β i)) ∧
      (∀ i ∈ s, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ V i) ∧
      (∀ i ∈ s, ∀ x ∈ V i, β i x = mextDeriv (fun x => ψ x • surfaceAngularForm f x) x) ∧
      integralTopForm (boundaryOrientation o) (boundaryRestriction (surfaceAngularForm f)) =
        ∑ i ∈ s, integralTopForm o (β i) := by
  have hK : IsCompact {x | f x = 0} := hfin.isCompact
  have hα : ∀ x ∉ {x | f x = 0}, ContMDiffAt (𝓡∂ 2)
      ((𝓡∂ 2).prod 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y => TotalSpace.mk' ((EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ)
        (E := fun y => TangentSpace (𝓡∂ 2) y [⋀^Fin 1]→L[ℝ] Bundle.Trivial M ℝ y) y
        (surfaceAngularForm f y)) x := fun x hx => surfaceAngularForm_smoothAt_of_contMDiffAt (hf x hx) hx
  have hclosed : ∀ x ∉ {x | f x = 0}, mextDeriv (surfaceAngularForm f) x = 0 :=
    fun x hx => surfaceAngularForm_closedAt_of_contMDiffAt (hf x hx) hx
  obtain ⟨ψ, β, hψ, hψ0, hψ1, -, hβ, hβs, hβsum, hsum⟩ :=
    exists_surface_excision_stokes_decomposition o hK hW hzeros s V hV hdisj hWV
      (surfaceAngularForm f) hα hclosed
  have hb : boundaryRestriction (fun x => ψ x • surfaceAngularForm f x) =
      boundaryRestriction (surfaceAngularForm f) := by
    apply boundaryRestriction_cutoff_eq
    intro x hx
    exact hψ1 x (fun hxW => (Set.disjoint_left.mp hWboundary) hxW hx)
  rw [hb] at hsum
  refine ⟨ψ, β, hψ, hψ0, hψ1, hβ, hβs, ?_, hsum⟩
  intro i hi x hx
  exact localized_topForm_eq_on_window s V hdisj _ β hβs hβsum hi hx


theorem surfaceAngularForm_inChartAt_of_contMDiffAt {f : M → ℂ}
    (p : M) {q : EuclideanSpace ℝ (Fin 2)}
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f ((extChartAt (𝓡∂ 2) p).symm q))
    (hq : q ∈ interior (extChartAt (𝓡∂ 2) p).target) :
    (surfaceAngularForm f).inChartAt p q =
      (planarAngularForm (f ((extChartAt (𝓡∂ 2) p).symm q))).compContinuousLinearMap
        (fderiv ℝ (f ∘ (extChartAt (𝓡∂ 2) p).symm) q) := by
  have ht := interior_subset hq
  have hs : range (𝓡∂ 2) ∈ 𝓝 q :=
    mem_of_superset (isOpen_interior.mem_nhds hq) (interior_subset.trans (extChartAt_target_subset_range p))
  have h := RoughForm.inChartAt_mpullback_eq_compContinuousLinearMap
    (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℂ)) angularFormAsRough p (f ((extChartAt (𝓡∂ 2) p).symm q)) ht
    (hf.mdifferentiableAt (by norm_num)) (mem_extChartAt_source _)
  rw [RoughForm.inChartAt_modelSpace] at h
  simpa only [surfaceAngularForm, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id_eq, Function.id_comp, fderivWithin_of_mem_nhds hs, angularFormAsRough] using h


theorem surfaceAngularCutoff_inChartAt_extDeriv_offZero {f : M → ℂ}
    (ψ : M → ℝ)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun x => ψ x • surfaceAngularForm f x))
    (p : M) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ interior (extChartAt (𝓡∂ 2) p).target)
    (hf : ∀ᶠ y in 𝓝 q, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f ((extChartAt (𝓡∂ 2) p).symm y)) :
    (mextDeriv (fun x => ψ x • surfaceAngularForm f x)).inChartAt p q =
      extDeriv (fun y => ψ ((extChartAt (𝓡∂ 2) p).symm y) •
        (planarAngularForm (f ((extChartAt (𝓡∂ 2) p).symm y))).compContinuousLinearMap
          (fderiv ℝ (f ∘ (extChartAt (𝓡∂ 2) p).symm) y)) q := by
  rw [hφ.inChartAt_mextDeriv_eq_extDeriv p hq]
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [isOpen_interior.mem_nhds hq, hf] with y hy hfy
  rw [RoughForm.inChartAt_fun_smul, surfaceAngularForm_inChartAt_of_contMDiffAt p hfy hy]


theorem surfaceAngularForm_boundary_integrable_offZero [T2Space M] [CompactSpace M]
    (f : M → ℂ) (hf : ∀ x, f x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hfin : {x | f x = 0}.Finite)
    {W : Set M} (hW : IsOpen W) (hzeros : {x | f x = 0} ⊆ W)
    (hWboundary : Disjoint W ((𝓡∂ 2).boundary M)) :
    IntegrableTopForm (boundaryRestriction (surfaceAngularForm f)) := by
  let K : Set M := {x | f x = 0}
  have hK : IsCompact K := hfin.isCompact
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := exists_smooth_surface_excision_cutoff hK hW hzeros
  have hcut := smooth_cutoff_form_of_smooth_off ψ (hψ.of_le (by simp)) hψ0 (surfaceAngularForm f)
    (fun x hx => surfaceAngularForm_smoothAt_of_contMDiffAt (hf x hx) hx)
  let φ : RoughForm (𝓡∂ 2) M ℝ 1 := fun x => ψ x • surfaceAngularForm f x
  have hc : IsCompact (_root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 1]→L[ℝ] ℝ) φ) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _)
  have he : boundaryRestriction φ = boundaryRestriction (surfaceAngularForm f) := by
    apply boundaryRestriction_cutoff_eq
    intro x hx
    exact hψ1 x (fun hxW => (Set.disjoint_left.mp hWboundary) hxW hx)
  let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 1 ((𝓡∂ 2).boundary M) :=
    isManifold_boundary M
  rw [← he]
  exact hcut.boundaryRestriction.integrableTopForm (isCompact_tsupport_boundaryRestriction hc)
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis


#print axioms surfaceAngularForm_boundary_integrable_offZero
#print axioms surfaceAngularCutoff_inChartAt_extDeriv_offZero
#print axioms surfaceAngularForm_inChartAt_of_contMDiffAt
#print axioms surfaceAngularForm_excision_local_readings_offZero
#print axioms surfaceAngularForm_smoothAt_of_contMDiffAt
#print axioms surfaceAngularForm_closedAt_of_contMDiffAt
end PLaplaceGenus
