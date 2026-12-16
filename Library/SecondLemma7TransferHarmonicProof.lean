import SecondLemma7TransferIsothermal

/-!
# Lemma 7 for surface 2: the harmonic transfer, proved

At an interior point `x` of `M` take the isothermal chart datum `D` of the conformal interior at
`x`. The function `G = D.map ∘ chartComplexIso ∘ coords` is the isothermal chart itself, hence
holomorphic for the interior conformal structure; by `holAt_iff` its transport `R.ext G` is
holomorphic on `Y` near `R.emb x`, so `T = R.ext G ∘ (chart i)⁻¹` is holomorphic near
`chart i (R.emb x)`. Near that point the reading of `R.extR h` is `hD ∘ T` with `hD` the
isothermal reading of `h`, whose Laplacian vanishes (`laplacian_isothermalReading_eq_zero`);
`∂∂̄` is conformally covariant (`dz_dzbar_comp_holomorphic`), so the reading has vanishing
Laplacian.

* `laplacian_chartRead_extR_eq_zero`.
* `secondLemma7HarmonicLaplaceTransfer_holds : SecondLemma7HarmonicLaplaceTransfer c`.
* `secondLemma7HarmonicReadingTransfer_holds : SecondLemma7HarmonicReadingTransfer c`.
* `secondLemma7ImmersionTransfer_of_solutionTransfer`,
  `secondLemma7ChartPremise_of_solutionTransfer` : the composites from the remaining residual
  `SecondLemma7SolutionTransferLocal c` alone.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology Laplacian ComplexConjugate

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **The Laplacian of the chart reading of a transported `C₂`-harmonic function vanishes at
interior points.** -/
theorem laplacian_chartRead_extR_eq_zero (hA : OrientedSurfaceCover c)
    (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c)
    (R : EnlargedConformalRealization hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient))
    {h : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hhh : IsChartHarmonic c C₂ h)
    {i : R.κ} {x : M} (hx : x ∈ (𝓡∂ 2).interior M) (hi : R.emb x ∈ (R.F.chart i).source) :
    Δ (fun z => R.extR h ((R.F.chart i).symm z)) (R.F.chart i (R.emb x)) = 0 := by
  set D : IsothermalChartData (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) :=
    ConformalInterior.chartData hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) (ConformalInterior.mk x hx)
  have hxD : x ∈ D.chartSource := ConformalInterior.mem_chartData_source hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) _
  have hne : Nonempty (surfaceInteriorOpens M) := ⟨⟨x, hx⟩⟩
  set G : M → ℂ := fun y => D.map (chartComplexIso ((c D.idx).coordinates y)) with hGdef
  set f : R.Y → ℂ := R.ext G
  set e := R.F.chart i
  set z₀ := e (R.emb x)
  -- `f` is holomorphic at the images of the points of the chart source of `D`
  have hhol : ∀ x' (hx' : x' ∈ D.chartSource), R.F.HolAt f (R.emb x') := by
    intro x' hx'
    have hx'i : x' ∈ (𝓡∂ 2).interior M := hx'.1.2
    refine (R.holAt_ext_iff G x' hx'i).2 ?_
    have hfun : (fun y : ConformalInterior hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) => G y.val) =
        ⇑(ConformalInterior.isothermalChart hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) D hne) := by
      funext y; rw [ConformalInterior.isothermalChart_apply]
    rw [hfun]
    have hat : ConformalInterior.isothermalChart hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) D hne ∈
        atlas ℂ (ConformalInterior hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient)) := ⟨D, hne, rfl⟩
    refine mdifferentiableAt_atlas hat ?_
    rw [ConformalInterior.isothermalChart_source]
    exact hx'
  -- a neighbourhood of `R.emb x` in `Y` meeting `range R.emb` only over `D.chartSource`
  have hDo : IsOpen D.chartSource := (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).open_source
  obtain ⟨t, ht, hte⟩ := R.isEmbedding.isInducing.isOpen_iff.1 hDo
  set U : Set R.Y := t ∩ interior (range R.emb) ∩ e.source
  have hUo : IsOpen U := (ht.inter isOpen_interior).inter e.open_source
  have hxU : R.emb x ∈ U :=
    ⟨⟨by rw [← mem_preimage, hte]; exact hxD, (R.mem_interior_iff x).1 hx⟩, hi⟩
  have hU : ∀ p ∈ U, ∃ x' ∈ D.chartSource, R.emb x' = p := by
    rintro p ⟨⟨hpt, hpi⟩, -⟩
    obtain ⟨x', rfl⟩ := interior_subset hpi
    exact ⟨x', by rw [← hte]; exact hpt, rfl⟩
  set V : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hVo : IsOpen V := e.isOpen_inter_preimage_symm hUo
  have hz₀V : z₀ ∈ V := ⟨e.map_source hi, by simp only [mem_preimage, z₀, e.left_inv hi]; exact hxU⟩
  have hVn : V ∈ 𝓝 z₀ := hVo.mem_nhds hz₀V
  set T : ℂ → ℂ := f ∘ e.symm with hTdef
  -- `T` is holomorphic near `z₀`
  have hT : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ T z := by
    filter_upwards [hVn] with z hz
    obtain ⟨x', hx', hx'z⟩ := hU _ hz.2
    have hsrc : R.emb x' ∈ e.source := by rw [hx'z]; exact e.map_target hz.1
    have h1 := hhol x' hx' i hsrc
    rwa [hx'z, e.right_inv hz.1] at h1
  have hTa : AnalyticAt ℂ T z₀ := analyticAt_of_eventually_differentiableAt hT
  -- the reading is `hD ∘ T` near `z₀`
  have hread : (fun z => R.extR h (e.symm z)) =ᶠ[𝓝 z₀] isothermalReading D h ∘ T := by
    filter_upwards [hVn] with z hz
    obtain ⟨x', hx', hx'z⟩ := hU _ hz.2
    have hTz : T z = G x' := by
      simp only [hTdef, Function.comp_apply, f, ← hx'z, EnlargedConformalRealization.ext_emb]
    simp only [Function.comp_apply, hTz, ← hx'z, EnlargedConformalRealization.extR_emb,
      isothermalReading, hGdef, Homeomorph.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
    rw [coordinates_symm_coordinates (c := c) hx'.1.1]
  have hTz₀ : T z₀ = G x := by
    simp only [hTdef, Function.comp_apply, z₀, e.left_inv hi, f,
      EnlargedConformalRealization.ext_emb]
  have hball : D.map.symm (T z₀) ∈ ball D.center D.radius := by
    rw [hTz₀]; simp only [hGdef, Homeomorph.symm_apply_apply]; exact hxD.2
  -- the computation
  have hC2 : ContDiffAt ℝ 2 (isothermalReading D h) (T z₀) :=
    contDiffAt_isothermalReading hA.mem_atlas D hh hball
  have hΔ0 : Δ (isothermalReading D h) (T z₀) = 0 :=
    laplacian_isothermalReading_eq_zero hA C₂ h₂ D hh hhh hball
  have hTc : ContDiffAt ℝ 2 T z₀ := hTa.contDiffAt.restrict_scalars ℝ
  have hcomp : ContDiffAt ℝ 2 (isothermalReading D h ∘ T) z₀ := hC2.comp z₀ hTc
  set Uc : ℂ → ℂ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ isothermalReading D h
  have hUc : ContDiffAt ℝ 2 Uc (T z₀) := Complex.ofRealCLM.contDiff.contDiffAt.comp _ hC2
  have hUT : ContDiffAt ℝ 2 (Uc ∘ T) z₀ := hUc.comp z₀ hTc
  have hdd : dz (dzbar Uc) (T z₀) = 0 := by
    have h4 := four_dz_dzbar_eq_laplacian hUc
    rw [hC2.laplacian_CLM_comp_left] at h4
    simp only [Function.comp_apply, hΔ0, map_zero] at h4
    simpa using h4
  have hcov := dz_dzbar_comp_holomorphic hT hUc
  rw [hdd, mul_zero] at hcov
  have hΔc : Δ (Uc ∘ T) z₀ = 0 := by
    rw [← four_dz_dzbar_eq_laplacian hUT, hcov, mul_zero]
  have hΔr : Δ (isothermalReading D h ∘ T) z₀ = 0 := by
    have e1 : Uc ∘ T = (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘ (isothermalReading D h ∘ T) := rfl
    rw [e1, hcomp.laplacian_CLM_comp_left] at hΔc
    simpa using hΔc
  rw [(InnerProductSpace.laplacian_congr_nhds hread).eq_of_nhds]
  exact hΔr

/-- **The Laplacian harmonic transfer holds.** -/
theorem secondLemma7HarmonicLaplaceTransfer_holds [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] : SecondLemma7HarmonicLaplaceTransfer c := by
  intro hA _ _ C₂ h₂ R _ h hh hhh i x hx hi
  exact laplacian_chartRead_extR_eq_zero hA C₂ h₂ R hh hhh hx hi

/-- **The harmonic reading transfer holds.** -/
theorem secondLemma7HarmonicReadingTransfer_holds [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] : SecondLemma7HarmonicReadingTransfer c :=
  secondLemma7HarmonicReadingTransfer_of_point
    (secondLemma7HarmonicPointTransfer_of_laplace secondLemma7HarmonicLaplaceTransfer_holds)

/-- **`SecondLemma7ImmersionTransfer` from the pointwise solution transfer alone.** -/
theorem secondLemma7ImmersionTransfer_of_solutionTransfer [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_laplace secondLemma7HarmonicLaplaceTransfer_holds hS

/-- **`SecondLemma7ChartPremise` from the pointwise solution transfer alone.** -/
theorem secondLemma7ChartPremise_of_solutionTransfer [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_laplace secondLemma7HarmonicLaplaceTransfer_holds hS

end PLaplaceGenus

#print axioms PLaplaceGenus.laplacian_chartRead_extR_eq_zero
#print axioms PLaplaceGenus.secondLemma7HarmonicReadingTransfer_holds
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_solutionTransfer
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_solutionTransfer
