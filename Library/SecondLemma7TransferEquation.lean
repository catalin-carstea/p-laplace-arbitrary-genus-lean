import SecondLemma7TransferHarmonicProof

/-!
# Lemma 7 for surface 2: the conductivity equation of the transported solution

If `s` and `u` are smooth over an open `N ⊇ MY`, `s ∘ R.emb = (det C₂)^{1/4}` in the surface
charts and `u ∘ R.emb = v` for a smooth real `C₂`-solution `v`, then `div (s² ∇u) = 0` in the
charts of `Y` over `interior MY`: in an isothermal chart `D` of the conformal interior this is
the Liouville relation (`liouville_relation_isothermal`), and the relation
`Δ(s u) = (Δs) u` is carried to the charts of `Y` by the holomorphic transition
(`dz_dzbar_comp_holomorphic`), where `weighted_eq_zero_of_liouville` gives the equation.

* `laplacian_comp_holomorphic_real` : `Δ(f ∘ T) = |T'|² (Δf) ∘ T` for holomorphic `T`.
* `eventually_isothermal_transition` : the transition from a chart of `Y` to an isothermal chart.
* `sqConductivityExpr_eq_zero_of_transport` : the equation.
* `SecondLemma7SolutionTransferExt` (residual) : the solution transfer with the equation
  replaced by the transport conditions `s ∘ R.emb = (det C₂)^{1/4}`, `u ∘ R.emb = v`.
* `secondLemma7SolutionTransferLocal_of_ext`, `secondLemma7ImmersionTransfer_of_ext`,
  `secondLemma7ChartPremise_of_ext`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology Laplacian ComplexConjugate

namespace PLaplaceGenus

/-- **Conformal covariance of the Laplacian (real functions).** -/
theorem laplacian_comp_holomorphic_real {f : ℂ → ℝ} {T : ℂ → ℂ} {z₀ : ℂ}
    (hT : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ T z) (hf : ContDiffAt ℝ 2 f (T z₀)) :
    Δ (f ∘ T) z₀ = ‖deriv T z₀‖ ^ 2 * Δ f (T z₀) := by
  have hTa := analyticAt_of_eventually_differentiableAt hT
  have hTc : ContDiffAt ℝ 2 T z₀ := hTa.contDiffAt.restrict_scalars ℝ
  set F : ℂ → ℂ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ f
  have hF : ContDiffAt ℝ 2 F (T z₀) := Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf
  have hFT : ContDiffAt ℝ 2 (F ∘ T) z₀ := hF.comp z₀ hTc
  have hfT : ContDiffAt ℝ 2 (f ∘ T) z₀ := hf.comp z₀ hTc
  have h1 := dz_dzbar_comp_holomorphic hT hF
  have h2 : Δ (F ∘ T) z₀ = (deriv T z₀ * conj (deriv T z₀)) * Δ F (T z₀) := by
    rw [← four_dz_dzbar_eq_laplacian hFT, ← four_dz_dzbar_eq_laplacian hF, h1]; ring
  have e1 : F ∘ T = (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ (f ∘ T) := rfl
  rw [e1, hfT.laplacian_CLM_comp_left, hf.laplacian_CLM_comp_left, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h2
  simp only [Function.comp_apply, Complex.ofRealCLM_apply] at h2
  exact_mod_cast h2

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- The isothermal coordinate of an isothermal chart datum, as a function on `M`. -/
def isothermalCoord {N : InteriorConformalDensity c} (D : IsothermalChartData N) (y : M) : ℂ :=
  D.map (chartComplexIso ((c D.idx).coordinates y))

/-- **The transition from a chart of `Y` to an isothermal chart.** Near `chart i (R.emb x)`
(`x` in the source of the isothermal chart datum `D`) every chart point is the image of a point
of the source of `D`, and the transition `T = R.ext (isothermalCoord D) ∘ (chart i)⁻¹` is
holomorphic. -/
theorem eventually_isothermal_transition {hA : OrientedSurfaceCover c}
    {N : InteriorConformalDensity c} (R : EnlargedConformalRealization hA N)
    (D : IsothermalChartData N) {x : M} (hxD : x ∈ D.chartSource) {i : R.κ}
    (hi : R.emb x ∈ (R.F.chart i).source) :
    ∀ᶠ z in 𝓝 (R.F.chart i (R.emb x)), z ∈ (R.F.chart i).target ∧
      ∃ x' ∈ D.chartSource, (R.F.chart i).symm z = R.emb x' ∧
        DifferentiableAt ℂ (R.ext (isothermalCoord D) ∘ (R.F.chart i).symm) z := by
  have hne : Nonempty (surfaceInteriorOpens M) := ⟨⟨x, hxD.1.2⟩⟩
  set e := R.F.chart i
  have hhol : ∀ x' (hx' : x' ∈ D.chartSource), R.F.HolAt (R.ext (isothermalCoord D)) (R.emb x') := by
    intro x' hx'
    refine (R.holAt_ext_iff _ x' hx'.1.2).2 ?_
    have hfun : (fun y : ConformalInterior hA N => isothermalCoord D y.val) =
        ⇑(ConformalInterior.isothermalChart hA N D hne) := by
      funext y; rw [ConformalInterior.isothermalChart_apply]; rfl
    rw [hfun]
    have hat : ConformalInterior.isothermalChart hA N D hne ∈ atlas ℂ (ConformalInterior hA N) :=
      ⟨D, hne, rfl⟩
    refine mdifferentiableAt_atlas hat ?_
    rw [ConformalInterior.isothermalChart_source]
    exact hx'
  have hDo : IsOpen D.chartSource := (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).open_source
  obtain ⟨t, ht, hte⟩ := R.isEmbedding.isInducing.isOpen_iff.1 hDo
  set U : Set R.Y := t ∩ interior (range R.emb) ∩ e.source
  have hUo : IsOpen U := (ht.inter isOpen_interior).inter e.open_source
  have hxU : R.emb x ∈ U :=
    ⟨⟨by rw [← mem_preimage, hte]; exact hxD, (R.mem_interior_iff x).1 hxD.1.2⟩, hi⟩
  set V : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm hUo
  have hz₀V : e (R.emb x) ∈ V :=
    ⟨e.map_source hi, by simp only [mem_preimage, e.left_inv hi]; exact hxU⟩
  filter_upwards [hVo.mem_nhds hz₀V] with z hz
  obtain ⟨⟨hpt, hpi⟩, -⟩ := hz.2
  obtain ⟨x', hx'z⟩ := interior_subset hpi
  have hx' : x' ∈ D.chartSource := by
    rw [← hte, mem_preimage, hx'z]; exact hpt
  refine ⟨hz.1, x', hx', hx'z.symm, ?_⟩
  have hsrc : R.emb x' ∈ e.source := by rw [hx'z]; exact e.map_target hz.1
  have h1 := hhol x' hx' i hsrc
  rwa [hx'z, e.right_inv hz.1] at h1

/-- **The equation of the transported solution over `interior MY`.** For any `s, u` on `Y` with
`s ∘ R.emb = (det C₂)^{1/4}` in the surface charts and `u ∘ R.emb = v` (`v` a smooth real
`C₂`-solution), `div (s² ∇u) = 0` holds in the charts of `Y` at every point over
`interior MY` (there `s, u` are determined near the point and smooth). -/
theorem sqConductivityExpr_eq_zero_of_transport [Fintype ι] (hA : OrientedSurfaceCover c)
    (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c)
    (R : EnlargedConformalRealization hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient))
    {s u : R.Y → ℝ}
    (hsk : ∀ k, ∀ q ∈ (c k).domain,
      s (R.emb ((c k).coordinates.symm q)) = √(√(C₂.coeff k q).det))
    {v : M → ℝ} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v)
    (hdiv : ∀ k', ∀ q ∈ (c k').domain,
      chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector v (c k') x) q = 0)
    (huv : ∀ x, u (R.emb x) = v x) :
    ∀ i, ∀ z ∈ R.F.openSlice (interior (range R.emb)) i, R.F.sqConductivityExpr s u i z = 0 := by
  have hc := hA.mem_atlas
  intro i z hz
  obtain ⟨x, hx, hxz⟩ := R.exists_of_mem_interior hz.2
  have hi : R.emb x ∈ (R.F.chart i).source := by rw [hxz]; exact (R.F.chart i).map_target hz.1
  have hzx : z = R.F.chart i (R.emb x) := by rw [hxz]; exact ((R.F.chart i).right_inv hz.1).symm
  set D := ConformalInterior.chartData hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient)
    (ConformalInterior.mk x hx)
  have hxD : x ∈ D.chartSource := ConformalInterior.mem_chartData_source hA _ _
  set k := D.idx
  set A : ChartPlane → Mat₂ := C₂.coeff k
  set T : ℂ → ℂ := R.ext (isothermalCoord D) ∘ (R.F.chart i).symm with hTdef
  have hev := eventually_isothermal_transition R D hxD hi
  rw [← hzx] at hev
  have hT : ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ T z' := hev.mono fun z' h => h.2.choose_spec.2.2
  -- the transported functions in the isothermal coordinate
  set sc : ℂ → ℝ := fun w => √(√(A (chartComplexIso.symm (D.map.symm w))).det) with hscdef
  set uc : ℂ → ℝ := fun w => v ((c k).coordinates.symm (chartComplexIso.symm (D.map.symm w)))
    with hucdef
  have hdomq : ∀ x' ∈ D.chartSource, (c k).coordinates x' ∈ (c k).domain := by
    intro x' hx'
    have := D.ball_subset _ hx'.2
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  have hsT : R.F.chartRead s i =ᶠ[𝓝 z] sc ∘ T := by
    filter_upwards [hev] with z' hz'
    obtain ⟨-, x', hx', hx'z, -⟩ := hz'
    have hTz : T z' = isothermalCoord D x' := by
      simp only [hTdef, Function.comp_apply, hx'z, EnlargedConformalRealization.ext_emb]
    simp only [HolChartFamily.chartRead, Function.comp_apply, hTz, hx'z, hscdef, isothermalCoord,
      Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hsk k _ (hdomq x' hx'), coordinates_symm_coordinates (c := c) hx'.1.1]
  have huT : R.F.chartRead u i =ᶠ[𝓝 z] uc ∘ T := by
    filter_upwards [hev] with z' hz'
    obtain ⟨-, x', hx', hx'z, -⟩ := hz'
    have hTz : T z' = isothermalCoord D x' := by
      simp only [hTdef, Function.comp_apply, hx'z, EnlargedConformalRealization.ext_emb]
    simp only [HolChartFamily.chartRead, Function.comp_apply, hTz, hx'z, hucdef, isothermalCoord,
      Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, huv]
    rw [coordinates_symm_coordinates (c := c) hx'.1.1]
  -- the Liouville relation in the isothermal coordinate
  set q₀ := (c k).coordinates x
  have hTz : T z = D.map (chartComplexIso q₀) := by
    simp only [hTdef, Function.comp_apply, ← hxz, EnlargedConformalRealization.ext_emb]; rfl
  set U : Set ChartPlane := chartComplexIso ⁻¹' ball D.center D.radius
  have hUo : IsOpen U := isOpen_ball.preimage chartComplexIso.continuous
  have hUd : U ⊆ ((c k).domain : Set ChartPlane) := fun y hy => by
    have := D.ball_subset _ hy
    rwa [LinearIsometryEquiv.symm_apply_apply] at this
  have hUK : U ⊆ (c k).coordinateClosure := fun y hy =>
    (c k).domain_subset_coordinateClosure (hc k) (hUd hy)
  have hq₀ : q₀ ∈ U := hxD.2
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hAc : ∀ a b, ContDiffOn ℝ 2 (fun y => A y a b) U := fun a b =>
    ((h₂ k a b).mono hUK).of_le h2le
  have hApos : ∀ y ∈ U, (A y).PosDef := fun y hy => C₂.posDef k y (hUK hy)
  have hed : Differentiable ℝ D.map := D.contDiff_map.differentiable (by norm_num)
  have heU : ContDiffOn ℝ 2 (fun y => D.map (chartComplexIso y)) U :=
    (D.contDiffOn_map.comp chartComplexIso.contDiff.contDiffOn (fun y hy => hy)).of_le h2le
  have hNiso : ∀ y ∈ U, let P := complexRealJacobian (fderiv ℝ D.map (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (A y) * Pᵀ) = 1 :=
    fun y hy => D.isothermal_coord hy
  have hvU : ContDiffOn ℝ 2 (v ∘ (c k).coordinates.symm) U := fun y hy =>
    ((contDiffAt_coordinateReading hc hv (hUd hy)).of_le h2le).contDiffWithinAt
  have hdivq : coordinateDivergence (fun y => WithLp.toLp 2 (A y *ᵥ
      fun j => fderiv ℝ (v ∘ (c k).coordinates.symm) y (EuclideanSpace.basisFun (Fin 2) ℝ j)))
      q₀ = 0 := by
    rw [← chartDivergence_mulVec_chartGrad_eq, ← hdiv k q₀ (hUd hq₀)]
    apply chartDivergence_congr
    filter_upwards [(c k).domain.isOpen.mem_nhds (hUd hq₀)] with y hy
    rw [surfaceChartCovector_eq_chartGrad hc hv hy]
  have hL := liouville_relation_isothermal hUo hAc hApos hed heU hNiso hvU hq₀ hdivq
  have hdet : ∀ y ∈ U, (complexRealJacobian (fderiv ℝ D.map (chartComplexIso y))).det ≠ 0 :=
    fun y hy => (hNiso y hy).1.ne'
  have hΦo : IsOpen ((fun y => D.map (chartComplexIso y)) '' U) := isOpen_image_reading D.map hUo
  have hmem : T z ∈ (fun y => D.map (chartComplexIso y)) '' U := ⟨q₀, hq₀, hTz.symm⟩
  have hsc : ContDiffAt ℝ 2 sc (T z) :=
    (contDiffOn_comp_psi hUo hed heU hdet
      (((contDiffOn_quarterDet C₂ h₂ k).mono hUK).of_le h2le)).contDiffAt (hΦo.mem_nhds hmem)
  have huc : ContDiffAt ℝ 2 uc (T z) :=
    (contDiffOn_comp_psi hUo hed heU hdet hvU).contDiffAt (hΦo.mem_nhds hmem)
  have hsuc : ContDiffAt ℝ 2 (fun w => sc w * uc w) (T z) := hsc.mul huc
  rw [← hTz] at hL
  -- transport by `T`
  have hTa := analyticAt_of_eventually_differentiableAt hT
  have hTc : ContDiffAt ℝ 2 T z := hTa.contDiffAt.restrict_scalars ℝ
  have hsY : ContDiffAt ℝ 2 (sc ∘ T) z := hsc.comp z hTc
  have huY : ContDiffAt ℝ 2 (uc ∘ T) z := huc.comp z hTc
  have hLY : Δ (fun w => (sc ∘ T) w * (uc ∘ T) w) z = Δ (sc ∘ T) z * (uc ∘ T) z := by
    have e1 : (fun w => (sc ∘ T) w * (uc ∘ T) w) = (fun w => sc w * uc w) ∘ T := rfl
    rw [e1, laplacian_comp_holomorphic_real hT hsuc, laplacian_comp_holomorphic_real hT hsc]
    have hL' : Δ (fun w => sc w * uc w) (T z) = Δ sc (T z) * uc (T z) := hL
    rw [hL']
    simp only [Function.comp_apply]
    ring
  have hw := weighted_eq_zero_of_liouville hsY huY hLY
  -- back to the chart readings
  have hsR : ContDiffAt ℝ 2 (R.F.chartRead s i) z := hsY.congr_of_eventuallyEq hsT
  have huR : ContDiffAt ℝ 2 (R.F.chartRead u i) z := huY.congr_of_eventuallyEq huT
  rw [← hsT.eq_of_nhds, ← hsT.fderiv_eq, ← huT.fderiv_eq,
    ← (InnerProductSpace.laplacian_congr_nhds huT).eq_of_nhds] at hw
  have hΔc : Δ (fun w => (R.F.chartRead u i w : ℂ)) z = (Δ (R.F.chartRead u i) z : ℂ) := by
    have e1 : (fun w => (R.F.chartRead u i w : ℂ)) =
        (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ R.F.chartRead u i := rfl
    rw [e1, huR.laplacian_CLM_comp_left]; rfl
  have hDc : ∀ w : ℂ, fderiv ℝ (fun w => (R.F.chartRead u i w : ℂ)) z w =
      (fderiv ℝ (R.F.chartRead u i) z w : ℂ) := by
    intro w
    have h1 : HasFDerivAt (fun w => (R.F.chartRead u i w : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (R.F.chartRead u i) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (huR.differentiableAt (by norm_num)).hasFDerivAt
    rw [h1.fderiv]; rfl
  unfold HolChartFamily.sqConductivityExpr
  rw [hΔc, hDc, hDc]
  exact_mod_cast hw

open HolChartFamily in
/-- **Residual hypothesis (solution transfer: extension and comparison).** For every smoothly
immersed realization `R` of the interior conformal structure of `C₂`: an open `N ⊇ MY` and
`s > 0` smooth over `N` extending `(det C₂)^{1/4}` (`s ∘ R.emb ∘ coords⁻¹ = (det C₂)^{1/4}` on the
chart domains) such that for every metric weight `G` (smooth and positive near the core slices of
`MY`) there are comparison functions `θ k, θ' k`, continuous on the closed chart cores, such that
every smooth real `C₂`-solution `v` has an extension `u` (`u ∘ R.emb = v`) smooth over `N` with
`‖dv‖ ≤ θ k · |s du|_g ∘ R.emb` on the closed chart cores and `|s du|_g ∘ R.emb ≤ θ' k · ‖dv‖` at
the inner face points. (The conductivity equation of `u` is proved,
`sqConductivityExpr_eq_zero_of_transport`.) -/
def SecondLemma7SolutionTransferExt (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∃ N : Set R.Y, IsOpen N ∧ range R.emb ⊆ N ∧
        ∃ s : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) ∧
          (∀ p ∈ N, 0 < s p) ∧
          (∀ k, ∀ q ∈ (c k).domain,
            s (R.emb ((c k).coordinates.symm q)) = √(√(C₂.coeff k q).det)) ∧
        ∀ (G : R.κ → ℂ → ℝ) (O : R.κ → Set ℂ), WeightLaw R.F G → (∀ i, IsOpen (O i)) →
          (∀ i, R.F.coreSlice (range R.emb) i ⊆ O i) → (∀ i, ContDiffOn ℝ ∞ (G i) (O i)) →
          (∀ i, ∀ z ∈ O i, 0 < G i z) →
        ∃ θ θ' : ι → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ k, ContinuousOn (θ k) (c k).coordinateClosure) ∧
          (∀ k, ContinuousOn (θ' k) (c k).coordinateClosure) ∧
        ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
        (∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector v (c k') x) q = 0) →
        ∃ u : R.Y → ℝ, ChartSmoothOn R.F N u ∧ (∀ x, u (R.emb x) = v x) ∧
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤
              θ k q * R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            R.F.weightedFieldNorm s u G
                (R.emb ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              θ' k (chartProductCoordinates.symm (0, y)) *
                ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

/-- **The pointwise solution transfer from extension and comparison.** -/
theorem secondLemma7SolutionTransferLocal_of_ext [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (hS : SecondLemma7SolutionTransferExt c) :
    SecondLemma7SolutionTransferLocal c := by
  intro hA hcover hbd C₂ h₂ R hE
  obtain ⟨N, hN, hMN, s, hs, hs0, hsk, hrest⟩ := hS hA hcover hbd C₂ h₂ R hE
  refine ⟨N, hN, hMN, s, hs, hs0, fun G O hG hO hMO hGs hG0 => ?_⟩
  obtain ⟨θ, θ', hθ, hθ', hsol⟩ := hrest G O hG hO hMO hGs hG0
  refine ⟨θ, θ', hθ, hθ', fun v hv hdiv => ?_⟩
  obtain ⟨u, hu, huv, hle, hge⟩ := hsol v hv hdiv
  exact ⟨u, hu, sqConductivityExpr_eq_zero_of_transport hA C₂ h₂ R hsk hv hdiv huv, hle, hge⟩

/-- **`SecondLemma7ImmersionTransfer` from extension and comparison.** -/
theorem secondLemma7ImmersionTransfer_of_ext [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (hS : SecondLemma7SolutionTransferExt c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_solutionTransfer (secondLemma7SolutionTransferLocal_of_ext hS)

/-- **`SecondLemma7ChartPremise` from extension and comparison.** -/
theorem secondLemma7ChartPremise_of_ext [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (hS : SecondLemma7SolutionTransferExt c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_solutionTransfer (secondLemma7SolutionTransferLocal_of_ext hS)

end PLaplaceGenus

#print axioms PLaplaceGenus.laplacian_comp_holomorphic_real
#print axioms PLaplaceGenus.eventually_isothermal_transition
#print axioms PLaplaceGenus.sqConductivityExpr_eq_zero_of_transport
#print axioms PLaplaceGenus.secondLemma7SolutionTransferLocal_of_ext
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_ext
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_ext
