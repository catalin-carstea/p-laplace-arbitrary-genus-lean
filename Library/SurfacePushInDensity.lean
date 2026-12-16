import SurfacePushInTopology
import ConformalOpen
import SurfacePulledCoeffRegular

/-!
# Pushing a conformal density forward along the inward push-in

Let `ψ : M → M` be smooth and injective, with image in the interior and bijective differential
everywhere (`SurfaceInwardCollar.exists_inward_embedding`), and orientation preserving in the
chart readings of `c`. Put `U = ψ '' interior M`, an open subset of the interior.

* `densityPush J A = (det J)⁻¹ • J A Jᵀ` and its algebra.
* `pushCoeff c ψ N j q` : the pushed coefficient in chart `j` at `q`, read through a chart `i`
  around the preimage `x = ψ⁻¹ (chart_j⁻¹ q)`: `densityPush (J_ψ(i, j, x)) (N_i (chart_i x))`.
  `pushCoeff_eq` : the value does not depend on the chart `i` nor on the choice.
* `pushCoeff_contDiffAt` : smoothness, by the inverse function theorem for the chart reading
  of `ψ`.
* `pushDensity` : the pushed density as an `OpenConformalDensity c (pushOpens ψ)`.
-/

open Set Filter Matrix TopologicalSpace Function
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

/-! ### Algebra of the density push -/

/-- The push of a density reading `A` along a Jacobian `J`: `(det J)⁻¹ • J A Jᵀ`. -/
def densityPush (J A : Mat₂) : Mat₂ := J.det⁻¹ • (J * A * Jᵀ)

theorem densityPush_mul (K J A : Mat₂) :
    densityPush (K * J) A = densityPush K (densityPush J A) := by
  simp only [densityPush, Matrix.det_mul, mul_inv, Matrix.transpose_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

theorem det_densityPush {J : Mat₂} (hJ : J.det ≠ 0) (A : Mat₂) :
    (densityPush J A).det = A.det := by
  simp only [densityPush, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin]
  field_simp

theorem posDef_densityPush {J A : Mat₂} (hJ : 0 < J.det) (hA : A.PosDef) :
    (densityPush J A).PosDef := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.ne'
  have hK : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).2 hu
  have hP : (J * A * Jᵀ).PosDef := by
    have := hA.conjTranspose_mul_mul_same (B := Jᵀ) ?_
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    · rw [Matrix.mulVec_injective_iff_isUnit]
      exact (Matrix.isUnit_transpose J).2 hK
  exact hP.smul (inv_pos.2 hJ)

theorem densityPush_eq_one_iff_push {P A : Mat₂} :
    P.det⁻¹ • (P * A * Pᵀ) = densityPush P A := rfl

/-! ### Holomorphy of an isothermal map -/

/-- **Isothermal coordinates turn a density-pushing map into a holomorphic one.** If `F` pushes
the reading `A₁` at `w` to the reading `A₂` at `F w`, with positive Jacobian, and `e₁`, `e₂` are
isothermal for `A₁`, `A₂` at `w`, `F w`, then `e₂ ∘ F ∘ e₁⁻¹` (in complex coordinates) is complex
differentiable at `e₁ w`. -/
theorem differentiableAt_isothermal_map {e₁ e₂ : ℂ ≃ₜ ℂ} (he₁ : Differentiable ℝ e₁)
    (he₂ : Differentiable ℝ e₂) {F : ChartPlane → ChartPlane} {A₁ A₂ : Mat₂} {w : ChartPlane}
    (hF : DifferentiableAt ℝ F w) (hJ : 0 < (euclideanJacobian (fderiv ℝ F w)).det)
    (h₁ : let P := complexRealJacobian (fderiv ℝ e₁ (chartComplexIso w))
      0 < P.det ∧ P.det⁻¹ • (P * A₁ * Pᵀ) = 1)
    (h₂ : let P := complexRealJacobian (fderiv ℝ e₂ (chartComplexIso (F w)))
      0 < P.det ∧ P.det⁻¹ • (P * A₂ * Pᵀ) = 1)
    (hlaw : A₂ = densityPush (euclideanJacobian (fderiv ℝ F w)) A₁) :
    DifferentiableAt ℂ (fun z => e₂ (chartComplexIso (F (chartComplexIso.symm (e₁.symm z)))))
      (e₁ (chartComplexIso w)) := by
  let φ := chartComplexIso
  set z := e₁ (φ w) with hz
  obtain ⟨hP₁, hP₁A⟩ := h₁
  obtain ⟨hP₂, hP₂A⟩ := h₂
  have hφw : e₁.symm z = φ w := e₁.symm_apply_apply _
  have hww : φ.symm (φ w) = w := φ.symm_apply_apply w
  have hD₁ : LinearMap.det ((fderiv ℝ e₁ (φ w) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
    exact hP₁.ne'
  let L₁ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₁).toContinuousLinearEquiv
  have hL₁ : (L₁ : ℂ →L[ℝ] ℂ) = fderiv ℝ e₁ (φ w) := rfl
  have he₁w : HasFDerivAt e₁ (L₁ : ℂ →L[ℝ] ℂ) (e₁.symm z) := by
    rw [hφw, hL₁]; exact (he₁ _).hasFDerivAt
  have hinv : HasFDerivAt e₁.symm (L₁.symm : ℂ →L[ℝ] ℂ) z :=
    HasFDerivAt.of_local_left_inverse e₁.symm.continuous.continuousAt he₁w
      (Filter.Eventually.of_forall fun y => e₁.apply_symm_apply y)
  have hφs : HasFDerivAt φ.symm (φ.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane)
      (e₁.symm z) := φ.symm.toContinuousLinearEquiv.hasFDerivAt
  have hT : HasFDerivAt F (fderiv ℝ F w) (φ.symm (e₁.symm z)) := by
    rw [hφw, hww]; exact hF.hasFDerivAt
  have hφ := φ.toContinuousLinearEquiv.hasFDerivAt (x := F (φ.symm (e₁.symm z)))
  have he₂' := (he₂ (φ (F (φ.symm (e₁.symm z))))).hasFDerivAt
  have hτ := he₂'.comp z (hφ.comp z (hT.comp z (hφs.comp z hinv)))
  have hK : complexRealJacobian (L₁.symm : ℂ →L[ℝ] ℂ) =
      (complexRealJacobian (fderiv ℝ e₁ (φ w)))⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← hL₁, ← complexRealJacobian_comp, L₁.coe_comp_coe_symm, complexRealJacobian_id]
  have hFw : φ.symm (e₁.symm z) = w := by rw [hφw, hww]
  have hD : complexRealJacobian
      ((fderiv ℝ e₂ (φ (F (φ.symm (e₁.symm z))))).comp
        ((φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).comp
          ((fderiv ℝ F w).comp
            ((φ.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).comp
              (L₁.symm : ℂ →L[ℝ] ℂ))))) =
      complexRealJacobian (fderiv ℝ e₂ (φ (F w))) *
        euclideanJacobian (fderiv ℝ F w) *
        (complexRealJacobian (fderiv ℝ e₁ (φ w)))⁻¹ := by
    rw [hFw, ← complexRealJacobian_chartComplexIso_conj, ← hK, ← complexRealJacobian_comp,
      ← complexRealJacobian_comp]
    rfl
  obtain ⟨hdet, hpush⟩ := push_push_eq_one hP₁ hJ hP₂ hP₁A hlaw hP₂A
  rw [← hD] at hdet hpush
  let K := ContinuousLinearMap.complexOfReal _ (complexLinear_of_identityDensity_push hdet hpush)
  exact (hasFDerivAt_of_restrictScalars ℝ hτ (f' := K) rfl).differentiableAt

/-! ### The pushed coefficients -/

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- The push-in open set `ψ '' interior M`. -/
def pushOpens (ψ : M → M) (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) : Opens M :=
  ⟨ψ '' (𝓡∂ 2).interior M, SurfacePushIn.isOpen_image_of_subset_interior (hψ.of_le (by simp))
    (fun x _ => hbij x) SurfacePushIn.isOpen_surfaceInterior subset_rfl⟩

@[simp] theorem coe_pushOpens (ψ : M → M) (hψ) (hbij) :
    ((pushOpens ψ hψ hbij : Opens M) : Set M) = ψ '' (𝓡∂ 2).interior M := rfl

theorem pushOpens_subset_interior {ψ : M → M} (hψ) (hbij) (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M) :
    ((pushOpens ψ hψ hbij : Opens M) : Set M) ⊆ (𝓡∂ 2).interior M := by
  rintro _ ⟨x, -, rfl⟩
  exact hint x

open Classical in
/-- The pushed coefficient in chart `j` at `q`: read through a chosen chart `i` around a chosen
preimage `x` of `chart_j⁻¹ q`. -/
def pushCoeff (c : ι → RelativelyCompactSurfaceChart M) (ψ : M → M)
    (N : InteriorConformalDensity c) (j : ι) (q : ChartPlane) : Mat₂ :=
  if h : ∃ x : M, ∃ i : ι, ψ x = (c j).coordinates.symm q ∧ x ∈ (c i).source then
    densityPush (surfaceMapJacobian c ψ h.choose_spec.choose j h.choose)
      (N.coeff h.choose_spec.choose ((c h.choose_spec.choose).coordinates h.choose))
  else 0

theorem coordinates_mem_domain (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {i : ι} {x : M} (hx : x ∈ (c i).source) (hxint : x ∈ (𝓡∂ 2).interior M) :
    (c i).coordinates x ∈ ((c i).domain : Set ChartPlane) := by
  rw [← (c i).coordinates_image_source_interior (hc i)]
  exact ⟨x, ⟨hx, hxint⟩, rfl⟩

theorem coordinateChange_coordinates {i i' : ι} {x : M} (hx : x ∈ (c i).source) :
    (c i).coordinateChange (c i') ((c i).coordinates x) = (c i').coordinates x := by
  change (c i').coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
  rw [(c i).chart.extend_left_inv ((c i).source_subset hx)]

/-- **Chart independence of the pushed coefficient.** -/
theorem pushCoeff_eq (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 ψ) (hinj : Injective ψ) (N : InteriorConformalDensity c)
    {i j : ι} {q : ChartPlane} {x : M} (hxq : ψ x = (c j).coordinates.symm q)
    (hx : x ∈ (c i).source) (hxint : x ∈ (𝓡∂ 2).interior M) (hψx : ψ x ∈ (c j).source) :
    pushCoeff c ψ N j q =
      densityPush (surfaceMapJacobian c ψ i j x) (N.coeff i ((c i).coordinates x)) := by
  have h : ∃ x : M, ∃ i : ι, ψ x = (c j).coordinates.symm q ∧ x ∈ (c i).source :=
    ⟨x, i, hxq, hx⟩
  have key : ∀ (x' : M) (i' : ι), ψ x' = (c j).coordinates.symm q → x' ∈ (c i').source →
      densityPush (surfaceMapJacobian c ψ i' j x') (N.coeff i' ((c i').coordinates x')) =
        densityPush (surfaceMapJacobian c ψ i j x) (N.coeff i ((c i).coordinates x)) := by
    intro x' i' h1 h2
    have hxe : x' = x := hinj (h1.trans hxq.symm)
    subst hxe
    have hov : (c i).coordinates x' ∈ (c i).overlapInterior (c i') :=
      ⟨x', ⟨⟨hx, h2⟩, hxint⟩, rfl⟩
    have hch := N.change_coordinates i i' _ hov
    rw [coordinateChange_coordinates hx] at hch
    rw [hch, surfaceMapJacobian_chain_source hc hψ hx h2 hψx hxint, densityPush_mul]
    rfl
  unfold pushCoeff
  simp only [h, dite_true]
  apply key
  · exact h.choose_spec.choose_spec.1
  · exact h.choose_spec.choose_spec.2

/-- The point of `M` behind a chart point of the push-in domain. -/
theorem exists_of_mem_pushDomain {ψ : M → M} {hψ} {hbij} {j : ι} {q : ChartPlane}
    (hq : q ∈ (c j).openDomain (pushOpens ψ hψ hbij)) :
    ∃ x, x ∈ (𝓡∂ 2).interior M ∧ ψ x = (c j).coordinates.symm q ∧ ψ x ∈ (c j).source ∧
      (c j).coordinates (ψ x) = q := by
  obtain ⟨⟨hs, ⟨x, hxint, hxy⟩⟩, hq'⟩ := (c j).coordinates_symm_mem_of_mem_openDomain hq
  refine ⟨x, hxint, hxy, hxy ▸ hs, ?_⟩
  rw [hxy]; exact hq'

/-- **Smoothness of the pushed coefficients.** Near `q₀`, the pushed coefficient is read through
a fixed chart `i` along the smooth local inverse of the chart reading of `ψ`. -/
theorem pushCoeff_contDiffAt (hA : OrientedSurfaceCover c) {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c) {j : ι}
    {q₀ : ChartPlane} (hq₀ : q₀ ∈ (c j).openDomain (pushOpens ψ hψ hbij)) (k l : Fin 2) :
    ContDiffAt ℝ ∞ (fun q => pushCoeff c ψ N j q k l) q₀ := by
  have hc := hA.mem_atlas
  have hψ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 ψ := hψ.of_le (by simp)
  obtain ⟨x₀, hx₀int, -, hψx₀, hq₀'⟩ := exists_of_mem_pushDomain hq₀
  obtain ⟨i, hi⟩ := hA.cover x₀ hx₀int
  have hxc : x₀ ∈ (c i).chart.source := (c i).source_subset hi
  have hψxc : ψ x₀ ∈ (c j).chart.source := (c j).source_subset hψx₀
  set F := (c j).coordinates ∘ ψ ∘ (c i).coordinates.symm with hFdef
  set z₀ := (c i).coordinates x₀ with hz₀
  have hz₀dom : z₀ ∈ ((c i).domain : Set ChartPlane) := coordinates_mem_domain hc hi hx₀int
  have hdomnhds : ((c i).domain : Set ChartPlane) ∈ 𝓝 z₀ := (c i).domain.isOpen.mem_nhds hz₀dom
  have hr : range (𝓡∂ 2) ∈ 𝓝 z₀ := mem_of_superset hdomnhds (domain_subset_range hc i)
  have hFc : ContDiffAt ℝ ∞ F z₀ :=
    ((contMDiffAt_iff_chartReading (hc i) (hc j) hxc hψxc).1 (hψ x₀)).2.contDiffAt hr
  have hsx₀ : (c i).coordinates.symm z₀ = x₀ := (c i).chart.extend_left_inv hxc
  have hFz₀ : F z₀ = q₀ := by
    simp only [hFdef, Function.comp_apply, hsx₀]; exact hq₀'
  have hJpos : 0 < (euclideanJacobian (fderiv ℝ F z₀)).det := hor i j x₀ hi hψx₀ hx₀int
  have hdet : LinearMap.det ((fderiv ℝ F z₀ : ChartPlane →L[ℝ] ChartPlane) :
      ChartPlane →ₗ[ℝ] ChartPlane) ≠ 0 := by
    have := hJpos.ne'
    rwa [euclideanJacobian, LinearMap.det_toMatrix] at this
  let f' : ChartPlane ≃L[ℝ] ChartPlane :=
    (LinearMap.equivOfDetNeZero _ hdet).toContinuousLinearEquiv
  have hf' : HasFDerivAt F (f' : ChartPlane →L[ℝ] ChartPlane) z₀ :=
    (hFc.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set L := hFc.localInverse hf' hn with hLdef
  have hLc : ContDiffAt ℝ ∞ L (F z₀) := hFc.to_localInverse hf' hn
  have hright : ∀ᶠ q in 𝓝 (F z₀), F (L q) = q :=
    (hFc.hasStrictFDerivAt hf' hn).eventually_right_inverse
  have hLz : L (F z₀) = z₀ := hFc.localInverse_apply_image hf' hn
  have hS : ((c i).domain : Set ChartPlane) ∩ {w | ψ ((c i).coordinates.symm w) ∈ (c j).source}
      ∈ 𝓝 z₀ := by
    refine inter_mem hdomnhds ?_
    have hcont : ContinuousAt (ψ ∘ (c i).coordinates.symm) z₀ :=
      hψ.continuous.continuousAt.comp ((c i).chart.continuousAt_extend_symm hxc)
    have hval : (ψ ∘ (c i).coordinates.symm) z₀ = ψ x₀ := by
      simp only [Function.comp_apply, hsx₀]
    exact hcont.preimage_mem_nhds (by rw [hval]; exact (c j).isOpen_source.mem_nhds hψx₀)
  have hev : ∀ᶠ q in 𝓝 (F z₀), L q ∈
      ((c i).domain : Set ChartPlane) ∩ {w | ψ ((c i).coordinates.symm w) ∈ (c j).source} :=
    hLc.continuousAt.preimage_mem_nhds (by rw [hLz]; exact hS)
  have heq : (fun q => pushCoeff c ψ N j q) =ᶠ[𝓝 (F z₀)]
      fun q => densityPush (euclideanJacobian (fderiv ℝ F (L q))) (N.coeff i (L q)) := by
    filter_upwards [hright, hev] with q hq1 hq2
    have hw : L q ∈ (c i).coordinates '' ((c i).source ∩ (𝓡∂ 2).interior M) := by
      rw [(c i).coordinates_image_source_interior (hc i)]; exact hq2.1
    obtain ⟨x', ⟨hx's, hx'int⟩, hx'w⟩ := hw
    have hsx : (c i).coordinates.symm (L q) = x' := by
      rw [← hx'w]; exact (c i).chart.extend_left_inv ((c i).source_subset hx's)
    have hψx' : ψ x' ∈ (c j).source := by
      have := hq2.2
      simp only [mem_ofPred_eq, hsx] at this
      exact this
    have hFw : F (L q) = (c j).coordinates (ψ x') := by
      simp only [hFdef, Function.comp_apply, hsx]
    have hxq : ψ x' = (c j).coordinates.symm q := by
      rw [← hq1, hFw]
      exact ((c j).chart.extend_left_inv ((c j).source_subset hψx')).symm
    rw [pushCoeff_eq hc hψ1 hinj N hxq hx's hx'int hψx', ← hx'w]
    rfl
  -- entrywise smoothness of the fixed-chart reading
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) (L (F z₀)) := by
    rw [hLz]; exact hFc.fderiv_right (m := ∞) (by simp)
  have hJ : EntrySmoothAt (fun q => euclideanJacobian (fderiv ℝ F (L q))) univ (F z₀) := by
    intro m l'
    let Λ : (ChartPlane →L[ℝ] ChartPlane) →L[ℝ] ℝ :=
      (EuclideanSpace.proj m : ChartPlane →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ ChartPlane (EuclideanSpace.basisFun (Fin 2) ℝ l'))
    have h := (Λ.contDiff.contDiffAt.comp _ (hd.comp (F z₀) hLc)).contDiffWithinAt (s := univ)
    refine h.congr (fun q _ => ?_) ?_
    · simp only [euclideanJacobian_apply]; rfl
    · simp only [euclideanJacobian_apply]; rfl
  have hNA : EntrySmoothAt (fun q => N.coeff i (L q)) univ (F z₀) := by
    intro m l'
    have hN : ContDiffAt ℝ ∞ (fun w => N.coeff i w m l') (L (F z₀)) := by
      rw [hLz]; exact (N.contDiffOn i m l').contDiffAt hdomnhds
    exact (hN.comp (F z₀) hLc).contDiffWithinAt
  have hdet0 : (euclideanJacobian (fderiv ℝ F (L (F z₀)))).det ≠ 0 := by
    rw [hLz]; exact hJpos.ne'
  have hR : EntrySmoothAt
      (fun q => densityPush (euclideanJacobian (fderiv ℝ F (L q))) (N.coeff i (L q))) univ
      (F z₀) := by
    unfold densityPush
    exact EntrySmoothAt.smul (hJ.det.inv hdet0) ((hJ.mul hNA).mul hJ.transpose)
  have hRk := contDiffWithinAt_univ.1 (hR k l)
  rw [← hFz₀]
  refine hRk.congr_of_eventuallyEq ?_
  filter_upwards [heq] with q hq
  rw [hq]

/-- **The pushed density.** For an orientation preserving push-in `ψ`, the push of an interior
conformal density of `M` is a conformal density on the open set `ψ '' interior M`. -/
def pushDensity (hA : OrientedSurfaceCover c) {ψ : M → M}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c) :
    OpenConformalDensity c (pushOpens ψ hψ hbij) where
  subset_interior := pushOpens_subset_interior hψ hbij hint
  coeff := pushCoeff c ψ N
  contDiffOn j k l q hq :=
    (pushCoeff_contDiffAt hA hψ hinj hbij hor N hq k l).contDiffWithinAt
  posDef j q hq := by
    obtain ⟨x, hxint, hxq, hψx, -⟩ := exists_of_mem_pushDomain hq
    obtain ⟨i, hi⟩ := hA.cover x hxint
    rw [pushCoeff_eq hA.mem_atlas (hψ.of_le (by simp)) hinj N hxq hi hxint hψx]
    exact posDef_densityPush (hor i j x hi hψx hxint)
      (N.posDef i _ (coordinates_mem_domain hA.mem_atlas hi hxint))
  det_eq_one j q hq := by
    obtain ⟨x, hxint, hxq, hψx, -⟩ := exists_of_mem_pushDomain hq
    obtain ⟨i, hi⟩ := hA.cover x hxint
    rw [pushCoeff_eq hA.mem_atlas (hψ.of_le (by simp)) hinj N hxq hi hxint hψx,
      det_densityPush (hor i j x hi hψx hxint).ne']
    exact N.det_eq_one i _ (coordinates_mem_domain hA.mem_atlas hi hxint)
  change_coordinates j j' q hq hqU := by
    dsimp only
    obtain ⟨x, hxint, hxq, hψx, hxq'⟩ := exists_of_mem_pushDomain hqU
    obtain ⟨y, ⟨⟨hyj, hyj'⟩, hyint⟩, rfl⟩ := hq
    obtain ⟨i, hi⟩ := hA.cover x hxint
    have hyx : ψ x = y := by
      rw [hxq]; exact (c j).chart.extend_left_inv ((c j).source_subset hyj)
    subst hyx
    have hψ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 ψ := hψ.of_le (by simp)
    have hT : (c j).coordinateChange (c j') ((c j).coordinates (ψ x)) =
        (c j').coordinates (ψ x) := coordinateChange_coordinates hyj
    have hxq'' : ψ x = (c j').coordinates.symm ((c j).coordinateChange (c j')
        ((c j).coordinates (ψ x))) := by
      rw [hT]; exact ((c j').chart.extend_left_inv ((c j').source_subset hyj')).symm
    rw [pushCoeff_eq hA.mem_atlas hψ1 hinj N hxq'' hi hxint hyj',
      pushCoeff_eq hA.mem_atlas hψ1 hinj N hxq hi hxint hyj,
      surfaceMapJacobian_chain hA.mem_atlas hψ1 hi hyj hyj' hxint hyint, densityPush_mul]
    rfl

theorem pushDensity_coeff (hA : OrientedSurfaceCover c) {ψ : M → M} (hψ) (hinj) (hint) (hbij)
    (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c) :
    (pushDensity hA (ψ := ψ) hψ hinj hint hbij hor N).coeff = pushCoeff c ψ N := rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.differentiableAt_isothermal_map
#print axioms PLaplaceGenus.pushCoeff_eq
#print axioms PLaplaceGenus.pushCoeff_contDiffAt
#print axioms PLaplaceGenus.pushDensity
