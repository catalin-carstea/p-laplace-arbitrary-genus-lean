import SurfacePushInLocal
import SurfacePushInHolomorphic

/-!
# The push-in preserves orientation

For an oriented cover `c` (`OrientedSurfaceCover c`), the time-`τ` map of the inward flow is
orientation preserving in the chart readings of `c` (`SurfaceOrientationPreserving c ψ`).

* `det_fderiv_flow_pos` : the time-`t` map of a smooth plane flow has positive Jacobian
  determinant (continuity in `t`, invertibility and the value `1` at `t = 0`).
* For a fixed chart `a` of the maximal atlas, the sign of the Jacobian of the transition from
  `a` to the charts of `c` is locally constant on `source a ∩ interior M`; the flow line
  `t ↦ Fl x t`, `t ∈ [0, τ]`, stays in `source a ∩ interior M`, so the sign at `x` and at `ψ x`
  agree. With the chain rule `ψ = a⁻¹ ∘ Φ(·, τ) ∘ a` this gives the positivity.
* `exists_inward_embedding_oriented` : the push-in embedding, orientation preserving for every
  oriented cover.
-/

open Set Filter Function Topology Matrix
open scoped Manifold ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus.SurfacePushIn

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Plane flows -/

theorem euclideanJacobian_id : euclideanJacobian (ContinuousLinearMap.id ℝ E2) = 1 := by
  show LinearMap.toMatrix _ _ ((ContinuousLinearMap.id ℝ E2) : E2 →ₗ[ℝ] E2) = 1
  rw [ContinuousLinearMap.coe_id, LinearMap.toMatrix_id]

theorem det_euclideanJacobian_ne_zero_of_bijective {A : E2 →L[ℝ] E2} (hA : Bijective A) :
    (euclideanJacobian A).det ≠ 0 := by
  rw [euclideanJacobian, LinearMap.det_toMatrix]
  let e : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofBijective (A : E2 →ₗ[ℝ] E2) hA
  have he : (e : E2 →ₗ[ℝ] E2) = (A : E2 →ₗ[ℝ] E2) := rfl
  rw [← he]
  exact (LinearEquiv.isUnit_det' e).ne_zero

/-- The time-`t` map of a smooth plane flow has positive Jacobian determinant. -/
theorem det_fderiv_flow_pos {Φ : E2 → ℝ → E2}
    (hΦ : ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2)) (hΦ0 : ∀ x, Φ x 0 = x)
    (hΦadd : ∀ x t u, Φ x (t + u) = Φ (Φ x t) u) {τ : ℝ} (hτ : 0 ≤ τ) (q : E2) :
    0 < (euclideanJacobian (fderiv ℝ (fun y => Φ y τ) q)).det := by
  set Φ' : E2 × ℝ → E2 := fun z => Φ z.1 z.2
  have hfd : ∀ t, fderiv ℝ (fun y => Φ y t) q =
      (fderiv ℝ Φ' (q, t)).comp (ContinuousLinearMap.inl ℝ E2 ℝ) := by
    intro t
    have h1 := ((hΦ.differentiable (by simp)) (q, t)).hasFDerivAt
    exact (h1.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q t)).fderiv
  set f : ℝ → ℝ := fun t => (euclideanJacobian (fderiv ℝ (fun y => Φ y t) q)).det with hfdef
  have hfc : Continuous f := by
    have h : f = fun t => (euclideanJacobian
        ((fderiv ℝ Φ' (q, t)).comp (ContinuousLinearMap.inl ℝ E2 ℝ))).det := by
      funext t
      show (euclideanJacobian (fderiv ℝ (fun y => Φ y t) q)).det = _
      rw [hfd t]
    rw [h]
    refine continuous_det_euclideanJacobian.comp ?_
    exact (((hΦ.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const)
  have hf0 : f 0 = 1 := by
    have : (fun y => Φ y 0) = id := funext hΦ0
    show (euclideanJacobian (fderiv ℝ (fun y => Φ y 0) q)).det = 1
    rw [this, fderiv_id, euclideanJacobian_id, det_one]
  have hne : ∀ t, f t ≠ 0 := fun t =>
    det_euclideanJacobian_ne_zero_of_bijective
      (SurfaceInwardCollar.bijective_fderiv_flow hΦ hΦ0 hΦadd t q)
  by_contra hneg
  rw [not_lt] at hneg
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hτ hfc.continuousOn
    (show (0 : ℝ) ∈ Icc (f τ) (f 0) by rw [hf0]; exact ⟨hneg, zero_le_one⟩)
  exact hne t ht

/-! ### Transitions between extended charts -/

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

theorem extend_mem_interior_range {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) {y : M} (hy : y ∈ e.source)
    (hint : y ∈ (𝓡∂ 2).interior M) : e.extend (𝓡∂ 2) y ∈ interior (range (𝓡∂ 2)) :=
  e.interior_extend_target_subset_interior_range
    (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hy).1 hint)

theorem contDiffAt_extend_transition {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (he' : e' ∈ atlas (EuclideanHalfSpace 2) M)
    {y : M} (hy : y ∈ e.source) (hy' : y ∈ e'.source) (hint : y ∈ (𝓡∂ 2).interior M) :
    ContDiffAt ℝ ∞ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm) (e.extend (𝓡∂ 2) y) := by
  have hcd := (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (n := ∞) he)
    (IsManifold.subset_maximalAtlas (n := ∞) he')
  have hs : ((𝓡∂ 2).extendCoordChange e e').source ∈ 𝓝 (e.extend (𝓡∂ 2) y) := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact e.extend_image_nhds_mem_nhds_of_mem_interior_range hy
      (extend_mem_interior_range he hy hint)
      ((e.open_source.inter e'.open_source).mem_nhds ⟨hy, hy'⟩)
  exact hcd.contDiffAt hs

theorem jacobian_transition_mul_inv {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (he' : e' ∈ atlas (EuclideanHalfSpace 2) M)
    {y : M} (hy : y ∈ e.source) (hy' : y ∈ e'.source) (hint : y ∈ (𝓡∂ 2).interior M) :
    euclideanJacobian (fderiv ℝ (e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm)
        (e.extend (𝓡∂ 2) y)) *
      euclideanJacobian (fderiv ℝ (e.extend (𝓡∂ 2) ∘ (e'.extend (𝓡∂ 2)).symm)
        (e'.extend (𝓡∂ 2) y)) = 1 := by
  set g := e'.extend (𝓡∂ 2) ∘ (e.extend (𝓡∂ 2)).symm
  set h := e.extend (𝓡∂ 2) ∘ (e'.extend (𝓡∂ 2)).symm
  have hgd : DifferentiableAt ℝ g (e.extend (𝓡∂ 2) y) :=
    (contDiffAt_extend_transition he he' hy hy' hint).differentiableAt (by simp)
  have hhd : DifferentiableAt ℝ h (e'.extend (𝓡∂ 2) y) :=
    (contDiffAt_extend_transition he' he hy' hy hint).differentiableAt (by simp)
  have hhy : h (e'.extend (𝓡∂ 2) y) = e.extend (𝓡∂ 2) y := by
    simp only [h, Function.comp_apply, e'.extend_left_inv hy']
  have htgt : (e'.extend (𝓡∂ 2)).target ∈ 𝓝 (e'.extend (𝓡∂ 2) y) :=
    mem_interior_iff_mem_nhds.1
      (((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he' hy').1 hint)
  have hsrc : {w | (e'.extend (𝓡∂ 2)).symm w ∈ e.source} ∈ 𝓝 (e'.extend (𝓡∂ 2) y) :=
    (e'.continuousAt_extend_symm hy').preimage_mem_nhds
      (by rw [e'.extend_left_inv hy']; exact e.open_source.mem_nhds hy)
  have hev : g ∘ h =ᶠ[𝓝 (e'.extend (𝓡∂ 2) y)] id := by
    filter_upwards [htgt, hsrc] with w hw1 hw2
    simp only [g, h, Function.comp_apply, id]
    rw [e.extend_left_inv hw2]
    exact (e'.extend (𝓡∂ 2)).right_inv hw1
  have hfd := fderiv_comp (e'.extend (𝓡∂ 2) y) (hhy ▸ hgd) hhd
  rw [hev.fderiv_eq, fderiv_id, hhy] at hfd
  rw [← euclideanJacobian_comp, ← hfd, euclideanJacobian_id]

/-! ### The sign of the transition to a fixed chart -/

/-- The Jacobian determinant of the transition from the chart `e` to the chart `c k`, at `y`. -/
def transitionSign (c : ι → RelativelyCompactSurfaceChart M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (k : ι) (y : M) : ℝ :=
  (euclideanJacobian (fderiv ℝ ((c k).coordinates ∘ (e.extend (𝓡∂ 2)).symm)
    (e.extend (𝓡∂ 2) y))).det

theorem transitionSign_mul_inv (hA : OrientedSurfaceCover c)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {k : ι} {y : M} (hy : y ∈ e.source) (hk : y ∈ (c k).chart.source)
    (hint : y ∈ (𝓡∂ 2).interior M) :
    transitionSign c e k y * (euclideanJacobian (fderiv ℝ (e.extend (𝓡∂ 2) ∘ (c k).coordinates.symm)
      ((c k).coordinates y))).det = 1 := by
  rw [transitionSign, ← det_mul]
  rw [jacobian_transition_mul_inv he (hA.mem_atlas k) hy hk hint, det_one]

theorem transitionSign_ne_zero (hA : OrientedSurfaceCover c)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {k : ι} {y : M} (hy : y ∈ e.source) (hk : y ∈ (c k).chart.source)
    (hint : y ∈ (𝓡∂ 2).interior M) : transitionSign c e k y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (transitionSign_mul_inv hA he hy hk hint)

/-- Changing the chart of `c` multiplies the sign by a positive factor. -/
theorem transitionSign_change (hA : OrientedSurfaceCover c)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {k k' : ι} {y : M} (hy : y ∈ e.source) (hk : y ∈ (c k).source) (hk' : y ∈ (c k').source)
    (hint : y ∈ (𝓡∂ 2).interior M) :
    ∃ r > 0, transitionSign c e k' y = r * transitionSign c e k y := by
  have hkc := (c k).source_subset hk
  have hkc' := (c k').source_subset hk'
  set E := e.extend (𝓡∂ 2)
  set τk := (c k).coordinates ∘ E.symm
  set T : ChartPlane → ChartPlane := ((c k).coordinateChange (c k') : ChartPlane → ChartPlane)
  have hτd : DifferentiableAt ℝ τk (E y) :=
    (contDiffAt_extend_transition he (hA.mem_atlas k) hy hkc hint).differentiableAt (by simp)
  have hτy : τk (E y) = (c k).coordinates y := by
    simp only [τk, E, Function.comp_apply, e.extend_left_inv hy]
  have hTd : DifferentiableAt ℝ T (τk (E y)) := by
    rw [hτy]
    exact (contDiffAt_extend_transition (hA.mem_atlas k) (hA.mem_atlas k') hkc hkc' hint).differentiableAt
      (by simp)
  have hev : (c k').coordinates ∘ E.symm =ᶠ[𝓝 (E y)] T ∘ τk := by
    filter_upwards [(e.continuousAt_extend_symm hy).preimage_mem_nhds
      (by rw [e.extend_left_inv hy]; exact (c k).chart.open_source.mem_nhds hkc)] with v hv
    show (c k').coordinates (E.symm v) =
      (c k').coordinates ((c k).coordinates.symm ((c k).coordinates (E.symm v)))
    rw [(c k).chart.extend_left_inv hv]
  have hpos : 0 < (euclideanJacobian (fderiv ℝ T ((c k).coordinates y))).det :=
    overlap_jacobian_det_pos hA.mem_atlas hA.orient ⟨y, ⟨⟨hk, hk'⟩, hint⟩, rfl⟩
  refine ⟨_, hpos, ?_⟩
  rw [transitionSign, transitionSign, hev.fderiv_eq, fderiv_comp (E y) hTd hτd,
    euclideanJacobian_comp, det_mul, hτy]

theorem continuousAt_transitionSign {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (hA : OrientedSurfaceCover c) (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {k : ι} {y : M} (hy : y ∈ e.source) (hk : y ∈ (c k).chart.source)
    (hint : y ∈ (𝓡∂ 2).interior M) : ContinuousAt (transitionSign c e k) y := by
  have hcd := contDiffAt_extend_transition he (hA.mem_atlas k) hy hk hint
  have hf : ContinuousAt (fderiv ℝ ((c k).coordinates ∘ (e.extend (𝓡∂ 2)).symm))
      (e.extend (𝓡∂ 2) y) := (hcd.fderiv_right (m := 0) (by simp)).continuousAt
  exact continuous_det_euclideanJacobian.continuousAt.comp
    (hf.comp (e.continuousAt_extend hy))

/-! ### Orientation of the push-in -/

/-- **The time-`τ` map of a flow with a local plane-flow structure preserves orientation.** -/
theorem orientationPreserving_of_flow (hA : OrientedSurfaceCover c) {ψ : M → M} {τ : ℝ}
    (hτ : 0 < τ) {Fl : M → ℝ → M} (hψ : ∀ x, Fl x τ = ψ x) (hFl0 : ∀ x, Fl x 0 = x)
    (hFlint : ∀ x, ∀ t ∈ Ioc 0 τ, Fl x t ∈ (𝓡∂ 2).interior M)
    (hloc : ∀ x, ∃ a : M, ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
      (∀ q, Φ q 0 = q) ∧ (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ N ⊆ (extChartAt (𝓡∂ 2) a).source ∧
      ∀ y ∈ N, ∀ t ∈ Icc 0 τ,
        Φ (extChartAt (𝓡∂ 2) a y) t ∈ (extChartAt (𝓡∂ 2) a).target ∧
        Fl y t = (extChartAt (𝓡∂ 2) a).symm (Φ (extChartAt (𝓡∂ 2) a y) t)) :
    SurfaceOrientationPreserving c ψ := by
  intro i j x hx hψx hxint
  obtain ⟨a, Φ, hΦ, hΦ0, hΦadd, N, hNo, hxN, hNs, hN⟩ := hloc x
  set e₀ := chartAt (EuclideanHalfSpace 2) a with he₀def
  have he₀ : e₀ ∈ atlas (EuclideanHalfSpace 2) M := chart_mem_atlas _ a
  set E := e₀.extend (𝓡∂ 2) with hE
  have hNs' : N ⊆ e₀.source := fun y hy => by
    have := hNs hy; rwa [extChartAt_source] at this
  have hN' : ∀ y ∈ N, ∀ t ∈ Icc 0 τ, Φ (E y) t ∈ E.target ∧ Fl y t = E.symm (Φ (E y) t) := hN
  have hint : IsOpen ((𝓡∂ 2).interior M) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  set S := e₀.source ∩ (𝓡∂ 2).interior M with hS
  set P := {y | y ∈ S ∧ ∃ k, y ∈ (c k).source ∧ 0 < transitionSign c e₀ k y} with hP
  set Q := {y | y ∈ S ∧ ∃ k, y ∈ (c k).source ∧ transitionSign c e₀ k y < 0} with hQ
  have hPo : IsOpen P := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro y ⟨hyS, k, hk, hpos⟩
    have hc := continuousAt_transitionSign hA he₀ hyS.1 ((c k).source_subset hk) hyS.2
    filter_upwards [(e₀.open_source.inter hint).mem_nhds hyS,
      (c k).isOpen_source.mem_nhds hk, hc.eventually (lt_mem_nhds hpos)] with y' h1 h2 h3
    exact ⟨h1, k, h2, h3⟩
  have hQo : IsOpen Q := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro y ⟨hyS, k, hk, hneg⟩
    have hc := continuousAt_transitionSign hA he₀ hyS.1 ((c k).source_subset hk) hyS.2
    filter_upwards [(e₀.open_source.inter hint).mem_nhds hyS,
      (c k).isOpen_source.mem_nhds hk, hc.eventually (gt_mem_nhds hneg)] with y' h1 h2 h3
    exact ⟨h1, k, h2, h3⟩
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro y ⟨hyS, k, hk, hpos⟩ ⟨-, k', hk', hneg⟩
    obtain ⟨r, hr, hrk⟩ := transitionSign_change hA he₀ hyS.1 hk hk' hyS.2
    rw [hrk] at hneg
    exact absurd hneg (not_lt.2 (mul_pos hr hpos).le)
  have hSPQ : S ⊆ P ∪ Q := by
    intro y hyS
    obtain ⟨k, hk⟩ := hA.cover y hyS.2
    rcases lt_or_gt_of_ne (transitionSign_ne_zero hA he₀ hyS.1 ((c k).source_subset hk) hyS.2)
      with h | h
    · exact Or.inr ⟨hyS, k, hk, h⟩
    · exact Or.inl ⟨hyS, k, hk, h⟩
  -- the flow line
  let γ : ℝ → M := fun t => E.symm (Φ (E x) t)
  have hγ : ∀ t ∈ Icc 0 τ, γ t = Fl x t := fun t ht => ((hN' x hxN t ht).2).symm
  have hγc : ContinuousOn γ (Icc 0 τ) := by
    refine (e₀.continuousOn_extend_symm (I := 𝓡∂ 2)).comp ?_ (fun t ht => (hN' x hxN t ht).1)
    exact (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hγS : γ '' Icc 0 τ ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, ?_⟩
    · have := E.map_target (hN' x hxN t ht).1
      rwa [hE, e₀.extend_source] at this
    · rw [hγ t ht]
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hFl0]; exact hxint
      · exact hFlint x t ⟨h, ht.2⟩
  have hγ0 : γ 0 = x := by rw [hγ 0 ⟨le_rfl, hτ.le⟩, hFl0]
  have hγτ : γ τ = ψ x := by rw [hγ τ ⟨hτ.le, le_rfl⟩, hψ]
  have hpre : IsPreconnected (γ '' Icc 0 τ) := isPreconnected_Icc.image γ hγc
  have hxim : x ∈ γ '' Icc 0 τ := ⟨0, ⟨le_rfl, hτ.le⟩, hγ0⟩
  have hψim : ψ x ∈ γ '' Icc 0 τ := ⟨τ, ⟨hτ.le, le_rfl⟩, hγτ⟩
  have hxS : x ∈ S := hγS hxim
  have hψS : ψ x ∈ S := hγS hψim
  have key : (x ∈ P ∧ ψ x ∈ P) ∨ (x ∈ Q ∧ ψ x ∈ Q) := by
    rcases hSPQ hxS with hxP | hxQ
    · exact Or.inl ⟨hxP, hpre.subset_left_of_subset_union hPo hQo hPQ (hγS.trans hSPQ)
        ⟨x, hxim, hxP⟩ hψim⟩
    · refine Or.inr ⟨hxQ, ?_⟩
      have := hpre.subset_left_of_subset_union hQo hPo hPQ.symm
        (hγS.trans (by rw [union_comm]; exact hSPQ)) ⟨x, hxim, hxQ⟩
      exact this hψim
  -- the chain rule `ψ = E⁻¹ ∘ Φ(·, τ) ∘ E` near `x`
  have hxc := (c i).source_subset hx
  have hψxc := (c j).source_subset hψx
  set w₀ := (c i).coordinates x with hw₀
  set σ := E ∘ (c i).coordinates.symm with hσ
  set Φτ : E2 → E2 := fun q => Φ q τ with hΦτ
  set τj := (c j).coordinates ∘ E.symm with hτj
  have hsx : (c i).coordinates.symm w₀ = x := (c i).chart.extend_left_inv hxc
  have hσw : σ w₀ = E x := by simp only [hσ, Function.comp_apply, hsx]
  have hΦx : Φτ (E x) = E (ψ x) := by
    obtain ⟨htg, heq⟩ := hN' x hxN τ ⟨hτ.le, le_rfl⟩
    rw [← hψ, heq]
    exact (E.right_inv htg).symm
  have hev : (c j).coordinates ∘ ψ ∘ (c i).coordinates.symm =ᶠ[𝓝 w₀] τj ∘ Φτ ∘ σ := by
    filter_upwards [((c i).chart.continuousAt_extend_symm hxc).preimage_mem_nhds
      (by rw [hsx]; exact hNo.mem_nhds hxN)] with w hw
    simp only [Function.comp_apply, hτj, hΦτ, hσ]
    rw [← hψ, (hN' _ hw τ ⟨hτ.le, le_rfl⟩).2]
  have hψe₀ : ψ x ∈ e₀.source := hψS.1
  have hσd : DifferentiableAt ℝ σ w₀ :=
    (contDiffAt_extend_transition (hA.mem_atlas i) he₀ hxc (hNs' hxN) hxint).differentiableAt
      (by simp)
  have hΦd : DifferentiableAt ℝ Φτ (σ w₀) :=
    ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _
  have hτd : DifferentiableAt ℝ τj (Φτ (σ w₀)) := by
    rw [hσw, hΦx]
    exact (contDiffAt_extend_transition he₀ (hA.mem_atlas j) hψe₀ hψxc hψS.2).differentiableAt
      (by simp)
  have hJ : surfaceMapJacobian c ψ i j x = euclideanJacobian (fderiv ℝ τj (E (ψ x))) *
      euclideanJacobian (fderiv ℝ Φτ (E x)) * euclideanJacobian (fderiv ℝ σ w₀) := by
    unfold surfaceMapJacobian
    rw [hev.fderiv_eq, fderiv_comp w₀ hτd (hΦd.comp w₀ hσd), fderiv_comp w₀ hΦd hσd,
      euclideanJacobian_comp, euclideanJacobian_comp, Function.comp_apply, hσw, hΦx,
      Matrix.mul_assoc]
  have hρj : (euclideanJacobian (fderiv ℝ τj (E (ψ x)))).det = transitionSign c e₀ j (ψ x) := rfl
  have hinv := transitionSign_mul_inv hA he₀ (hNs' hxN) hxc hxint
  have hdΦ : 0 < (euclideanJacobian (fderiv ℝ Φτ (E x))).det :=
    det_fderiv_flow_pos hΦ hΦ0 hΦadd hτ.le _
  rw [hJ, det_mul, det_mul, hρj]
  set dσ := (euclideanJacobian (fderiv ℝ σ w₀)).det
  change transitionSign c e₀ i x * dσ = 1 at hinv
  rcases key with ⟨⟨-, k, hk, hkpos⟩, ⟨-, k', hk', hk'pos⟩⟩ | ⟨⟨-, k, hk, hkneg⟩, ⟨-, k', hk', hk'neg⟩⟩
  · obtain ⟨r, hr, hri⟩ := transitionSign_change hA he₀ (hNs' hxN) hk hx hxint
    obtain ⟨r', hr', hrj⟩ := transitionSign_change hA he₀ hψe₀ hk' hψx hψS.2
    have hi : 0 < transitionSign c e₀ i x := by rw [hri]; exact mul_pos hr hkpos
    have hσpos : 0 < dσ := pos_of_mul_pos_right (hinv ▸ one_pos) hi.le
    rw [hrj]
    exact mul_pos (mul_pos (mul_pos hr' hk'pos) hdΦ) hσpos
  · obtain ⟨r, hr, hri⟩ := transitionSign_change hA he₀ (hNs' hxN) hk hx hxint
    obtain ⟨r', hr', hrj⟩ := transitionSign_change hA he₀ hψe₀ hk' hψx hψS.2
    have hi : transitionSign c e₀ i x < 0 := by rw [hri]; exact mul_neg_of_pos_of_neg hr hkneg
    have hσneg : dσ < 0 := by
      by_contra h
      rw [not_lt] at h
      have := mul_nonpos_of_nonpos_of_nonneg hi.le h
      rw [hinv] at this
      exact absurd this (not_le.2 one_pos)
    rw [hrj]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr' hk'neg) hdΦ)
      hσneg

/-- **The oriented push-in.** A compact Hausdorff surface with boundary has a smooth injective
self-map into its interior with bijective differential everywhere, orientation preserving for
every oriented cover. -/
theorem exists_inward_embedding_oriented [CompactSpace M] :
    ∃ ψ : M → M, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ ∧ Injective ψ ∧
      (∀ x, ψ x ∈ (𝓡∂ 2).interior M) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) ∧
      ∀ {ι : Type*} (c : ι → RelativelyCompactSurfaceChart M), OrientedSurfaceCover c →
        SurfaceOrientationPreserving c ψ := by
  obtain ⟨ψ, hψ, hinj, hint, hbij, τ, hτ, Fl, hFlψ, hFl0, hFlint, hloc⟩ :=
    SurfaceInwardCollar.exists_inward_flow_embedding (M := M)
  exact ⟨ψ, hψ, hinj, hint, hbij, fun c hA =>
    orientationPreserving_of_flow hA hτ hFlψ hFl0 hFlint hloc⟩

end PLaplaceGenus.SurfacePushIn

#print axioms PLaplaceGenus.SurfacePushIn.det_fderiv_flow_pos
#print axioms PLaplaceGenus.SurfacePushIn.orientationPreserving_of_flow
#print axioms PLaplaceGenus.SurfacePushIn.exists_inward_embedding_oriented
