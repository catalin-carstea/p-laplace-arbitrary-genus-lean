import HolomorphicTraceAnalyticData

/-!
# Lemma 9, linked assembly: surface-2 analytic data with `Re H = g`

`secondSurfaceAnalyticData_of_isothermal_re` : `secondSurfaceAnalyticData_of_isothermal`
(`HolomorphicTraceAnalyticData`, same construction) also exporting that the real part of the
holomorphic `H` is `g` on the strip rectangle, as needed for the weight `e^{-εt Re H}` of the
linked strip bound.
-/

noncomputable section
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- **Construction of the surface-2 analytic data, exporting `Re H = g` on the strip rectangle.**
The proof is that of `secondSurfaceAnalyticData_of_isothermal`; the holomorphic `H` is
`G + i h` read through `Φ₂⁻¹`, with `G` the glued reading of `g`. -/
theorem secondSurfaceAnalyticData_of_isothermal_re (k : ι) (C₂ : SurfaceConductivityDensity c)
    (h₂ : C₂.IsSmooth c) {g : M → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    (hgh : IsChartHarmonic c C₂ g) {U : Set E} {e : ℂ ≃ₜ ℂ} (hU : IsOpen U)
    (he : ContDiff ℝ 1 e) (hsm : ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U)
    (hiso : ∀ q ∈ U ∩ (c k).coordinateClosure, SecondIsothermalAt C₂ k e q)
    {a b : ℝ} (hwin : Icc a b ⊆ stripWindow (c k)) (hfU : ∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U)
    {γ₂ : ℝ → ℂ} {s₂ : ℝ → ℝ} {u₂ w₂ : ℝ → ℝ → M → ℝ}
    (hγ₂ : ∀ x, γ₂ x = e (chartComplexIso (stripToFace (x, 0))))
    (hs₂ : ∀ x, s₂ x = √(√(C₂.coeff k (stripToFace (x, 0))).det))
    (hu₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₂ ε t))
    (hw₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ ε t))
    (hdivu₂ : ∀ ε t, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector (u₂ ε t) (c k) x) q = 0)
    (hdivw₂ : ∀ ε t, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector (w₂ ε t) (c k) x) q = 0) :
    ∃ A : SecondSurfaceAnalyticData (c k) (fun q => normalizedDensity (C₂.coeff k q)) g a b
      (fun y => e (chartComplexIso y)) γ₂ s₂ u₂ w₂,
      ∀ p ∈ Icc a b ×ˢ Icc 0 A.η₀, (A.H (e (chartComplexIso (stripToFace p)))).re =
        g ((c k).coordinates.symm (stripToFace p)) := by
  set K := (c k).coordinateClosure with hK
  set Φ : E → ℂ := fun y => e (chartComplexIso y) with hΦ
  set ψ : ℂ → E := fun z => chartComplexIso.symm (e.symm z) with hψ
  have hψΦ : ∀ y, ψ (Φ y) = y := fun y => by simp [hψ, hΦ]
  have hψc : Continuous ψ := chartComplexIso.symm.continuous.comp e.symm.continuous
  have hed : Differentiable ℝ e := he.differentiable one_ne_zero
  have hqK : ∀ x ∈ Icc a b, stripToFace (x, 0) ∈ K := fun x hx =>
    face_mem_coordinateClosure k (hwin hx)
  have hdomK : ((c k).domain : Set E) ⊆ K := (c k).domain_subset_coordinateClosure (hc k)
  have hdetJ : ∀ q ∈ U ∩ K, 0 < (complexRealJacobian (fderiv ℝ e (chartComplexIso q))).det :=
    fun q hq => by
      have h := (hiso q hq).2.1
      rwa [chartComplexJacobian_isothermalReadingDeriv] at h
  obtain ⟨S', hS', hS'b, hSS', B, hB, hBU, hBball, hBdet, hBd, hBS, hη⟩ :=
    exists_analytic_workingSet hc k he hU hwin hfU
      (fun x hx => (hdetJ _ ⟨hfU x hx, hqK x hx⟩).ne')
  have hBK : ∀ q ∈ B, 0 ≤ q 0 → q ∈ K := fun q hq h0 =>
    mem_coordinateClosure_of_mem_ball k (hBball q hq) h0
  -- flux components and their global extensions
  set Fl : Fin 2 → E → ℝ := fun i q =>
    (normalizedDensity (C₂.coeff k q) *ᵥ surfaceChartCovector g (c k) q) i with hFl
  obtain ⟨N0, hN0, δ0, hδ0, hN0F⟩ := exists_contDiff_coreExtension_uniform hc k
    (contDiffOn_normalizedFlux hc C₂ h₂ k hg 0) hS' hS'b
  obtain ⟨N1, hN1, δ1, hδ1, hN1F⟩ := exists_contDiff_coreExtension_uniform hc k
    (contDiffOn_normalizedFlux hc C₂ h₂ k hg 1) hS' hS'b
  obtain ⟨η₀, hη₀, hη₀δ, hRB⟩ := hη (min δ0 δ1) (lt_min hδ0 hδ1)
  have hNag : ∀ q ∈ B, 0 ≤ q 0 → q 0 < min δ0 δ1 → N0 q = Fl 0 q ∧ N1 q = Fl 1 q := by
    intro q hq h0 hlt
    obtain ⟨s, hs, hds⟩ := hBS q hq h0
    have hqK' := hBK q hq h0
    exact ⟨hN0F q ⟨mem_thickening_iff.2 ⟨s, hs, hds.trans_lt (hlt.trans_le (min_le_left _ _))⟩,
      hqK'⟩, hN1F q ⟨mem_thickening_iff.2 ⟨s, hs, hds.trans_lt (hlt.trans_le (min_le_right _ _))⟩,
      hqK'⟩⟩
  -- glued readings on `B`
  obtain ⟨G, hG, hGF⟩ := exists_contDiffOn_glued_reading hc k hS' hS'b hB hBd hBS
    (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hg k)
  obtain ⟨Sq, hSq, hSqF⟩ := exists_contDiffOn_glued_reading hc k hS' hS'b hB hBd hBS
    (contDiffOn_quarterDet C₂ h₂ k)
  choose Uu hUu hUuF using fun ε t => exists_contDiffOn_glued_reading hc k hS' hS'b hB hBd hBS
    (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc (hu₂ ε t) k)
  choose Ww hWw hWwF using fun ε t => exists_contDiffOn_glued_reading hc k hS' hS'b hB hBd hBS
    (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc (hw₂ ε t) k)
  -- the strip forms and the primitive
  set θx : ℝ × ℝ → ℝ := fun p => -N0 (stripToFace p) with hθxdef
  set θy : ℝ × ℝ → ℝ := fun p => -N1 (stripToFace p) with hθydef
  have hS : ContDiff ℝ ∞ (fun p : ℝ × ℝ => stripToFace p) := stripCLM.contDiff
  have hθx : ContDiff ℝ ∞ θx := (hN0.comp hS).neg
  have hθy : ContDiff ℝ ∞ θy := (hN1.comp hS).neg
  have hθxd : ∀ p v, fderiv ℝ θx p v = -fderiv ℝ N0 (stripToFace p) (stripCLM v) := by
    intro p v
    have h : HasFDerivAt θx (-((fderiv ℝ N0 (stripToFace p)).comp stripCLM)) p :=
      ((hN0.differentiable (by simp) (stripToFace p)).hasFDerivAt.comp p
        stripCLM.hasFDerivAt).neg
    rw [h.fderiv]; rfl
  have hθyd : ∀ p v, fderiv ℝ θy p v = -fderiv ℝ N1 (stripToFace p) (stripCLM v) := by
    intro p v
    have h : HasFDerivAt θy (-((fderiv ℝ N1 (stripToFace p)).comp stripCLM)) p :=
      ((hN1.differentiable (by simp) (stripToFace p)).hasFDerivAt.comp p
        stripCLM.hasFDerivAt).neg
    rw [h.fderiv]; rfl
  set h := stripPrimitive θx θy with hhdef
  have hsingle : EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) = -EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  -- closedness of the strip form in the interior
  have hRmem : ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, stripToFace p ∈ B ∧ 0 ≤ (stripToFace p) 0 ∧
      (stripToFace p) 0 < min δ0 δ1 := by
    intro p hp
    refine ⟨hRB p hp, ?_, ?_⟩
    · simpa using hp.2.1
    · simpa using hp.2.2.trans_lt hη₀δ
  have hclosed : ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, ∀ s ∈ Ioc 0 p.2,
      fderiv ℝ θx (p.1, s) (0, 1) = fderiv ℝ θy (p.1, s) (1, 0) := by
    intro p hp s hs
    have hps : (p.1, s) ∈ Icc a b ×ˢ Icc 0 η₀ := ⟨hp.1, hs.1.le, hs.2.trans hp.2.2⟩
    obtain ⟨hqB, -, hqδ⟩ := hRmem _ hps
    set q := stripToFace (p.1, s)
    have hq0 : 0 < q 0 := by simpa [q] using hs.1
    have hqd : q ∈ (c k).domain := hBd q hqB hq0
    have hopen : IsOpen (B ∩ ((c k).domain : Set E) ∩ {y : E | y 0 < min δ0 δ1}) :=
      (hB.inter (c k).domain.isOpen).inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).continuous continuous_const)
    have hev : ∀ᶠ y in 𝓝 q, N0 y = Fl 0 y ∧ N1 y = Fl 1 y := by
      filter_upwards [hopen.mem_nhds ⟨⟨hqB, hqd⟩, hqδ⟩] with y hy
      exact hNag y hy.1.1 (le_of_lt hy.1.2.2) hy.2
    have hev0 : Fl 0 =ᶠ[𝓝 q] N0 := hev.mono fun y hy => hy.1.symm
    have hev1 : Fl 1 =ᶠ[𝓝 q] N1 := hev.mono fun y hy => hy.2.symm
    have hharm := hgh k q hqd
    rw [chartDivergence, Fin.sum_univ_two] at hharm
    change fderiv ℝ (Fl 0) q (EuclideanSpace.single 0 1) +
      fderiv ℝ (Fl 1) q (EuclideanSpace.single 1 1) = 0 at hharm
    rw [hev0.fderiv_eq, hev1.fderiv_eq] at hharm
    rw [hθxd, hθyd, stripCLM_zero_one, stripCLM_one_zero, hsingle, map_neg]
    linarith
  -- the working open set of the complex plane and transport
  set V : Set ℂ := Φ '' B with hVdef
  have hV : IsOpen V := isOpen_image_reading e hB
  have hΦB : ContDiffOn ℝ ∞ Φ B := hsm.mono hBU
  have htr : ∀ {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F},
      ContDiffOn ℝ ∞ f B → ContDiffOn ℝ n (fun z => f (ψ z)) V := by
    intro n F _ _ f hf
    have h := contDiffOn_comp_psi hB hed hΦB hBdet hf
    exact h.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  have hZV : ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, Φ (stripToFace p) ∈ V := fun p hp =>
    ⟨stripToFace p, hRB p hp, rfl⟩
  -- the holomorphic function
  set Hq : E → ℂ := fun q => (G q : ℂ) + I * (h (faceToStrip q) : ℂ) with hHqdef
  have hHq : ContDiffOn ℝ ∞ Hq B := by
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn hG).add ?_
    refine contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ?_)
    exact ((contDiff_stripPrimitive hθx hθy).comp contDiff_faceToStrip).contDiffOn
  set H : ℂ → ℂ := fun z => Hq (ψ z) with hHdef
  have hH : ContDiffOn ℝ 1 H V := htr hHq
  set sR : ℂ → ℝ := fun z => Sq (ψ z) with hsRdef
  have hsR : ContDiffOn ℝ 1 sR V := htr hSq
  set v : ℝ → ℝ → ℂ → ℂ := fun ε t z => (Uu ε t (ψ z) : ℂ) + I * (Ww ε t (ψ z) : ℂ) with hvdef
  have hv : ∀ ε t, ContDiffOn ℝ 2 (v ε t) V := by
    intro ε t
    have h1 : ContDiffOn ℝ ∞ (fun q => (Uu ε t q : ℂ) + I * (Ww ε t q : ℂ)) B :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hUu ε t)).add
        (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hWw ε t)))
    exact htr h1
  have hhface : ∀ x, h (x, 0) = stripBoundaryPrimitive θx x := by
    intro x; simp [hhdef, stripPrimitive]
  refine ⟨{
    η₀ := η₀
    hη₀ := hη₀
    ht := stripBoundaryPrimitive θx
    hht := (contDiff_stripBoundaryPrimitive hθx).of_le (by norm_cast)
    hstar := ?_
    V := V
    hV := hV
    hRV := hZV
    H := H
    hH := hH
    hHz := ?_
    sR := sR
    hsR := hsR
    v := v
    hv := hv
    hvread := ?_
    hs0 := ?_
    hdiv := ?_
    hsγ := ?_
    hHγ := ?_ }, ?_⟩
  · -- hstar
    intro x hx
    have hfB := hRB (x, 0) ⟨hx, le_rfl, hη₀.le⟩
    obtain ⟨h0, -⟩ := hNag _ hfB (by simp) (by simpa using lt_min hδ0 hδ1)
    have hd := hasDerivAt_stripBoundaryPrimitive hθx.continuous x
    convert hd using 1
    rw [faceTangentPairing_chartHodgeStar]
    simp only [hθxdef, h0, hFl]
  · -- hHz
    intro p hp
    obtain ⟨hqB, hq0, hqδ⟩ := hRmem p hp
    set q := stripToFace p with hqdef
    have hqK' : q ∈ K := hBK q hqB hq0
    have hisoq := hiso q ⟨hBU hqB, hqK'⟩
    set L0 := isothermalReadingDeriv e q
    set L : ℝ × ℝ →L[ℝ] ℂ := L0.comp stripCLM with hLdef
    have hZ : HasFDerivAt (fun p => Φ (stripToFace p)) L p := hasFDerivAt_comp_stripToFace hisoq.1
    have hHd : DifferentiableAt ℝ H (Φ q) :=
      ((hH.contDiffAt (hV.mem_nhds (hZV p hp))).differentiableAt one_ne_zero)
    have hcomp := hHd.hasFDerivAt.comp p hZ
    -- the derivative of `H ∘ Z` computed directly
    have hGd : DifferentiableAt ℝ G q :=
      (hG.contDiffAt (hB.mem_nhds hqB)).differentiableAt (by simp)
    have hhd : DifferentiableAt ℝ h p :=
      (contDiff_stripPrimitive hθx hθy).differentiable (by simp) p
    have hHZ : (fun p => H (Φ (stripToFace p))) =
        fun p => (G (stripToFace p) : ℂ) + I * (h p : ℂ) := by
      funext p'; simp [hHdef, hψΦ, hHqdef]
    have hΛ : HasFDerivAt (fun p => (G (stripToFace p) : ℂ) + I * (h p : ℂ))
        (Complex.ofRealCLM.comp ((fderiv ℝ G q).comp stripCLM) +
          (I • Complex.ofRealCLM).comp (fderiv ℝ h p)) p := by
      have h1 : HasFDerivAt (fun p => (G (stripToFace p) : ℂ))
          (Complex.ofRealCLM.comp ((fderiv ℝ G q).comp stripCLM)) p :=
        Complex.ofRealCLM.hasFDerivAt.comp p (hGd.hasFDerivAt.comp p stripCLM.hasFDerivAt)
      have h2 : HasFDerivAt (fun p => I * (h p : ℂ)) ((I • Complex.ofRealCLM).comp (fderiv ℝ h p))
          p := by
        have := (I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt.comp p hhd.hasFDerivAt
        convert this using 1
        funext p'; simp
      exact h1.add h2
    have hcomp' : HasFDerivAt (fun p => (G (stripToFace p) : ℂ) + I * (h p : ℂ))
        ((fderiv ℝ H (Φ q)).comp L) p := by
      rw [← hHZ]; exact hcomp
    have hEq := hcomp'.unique hΛ
    have hDL : ∀ w, fderiv ℝ H (Φ q) (L w) =
        (Complex.ofRealCLM.comp ((fderiv ℝ G q).comp stripCLM) +
          (I • Complex.ofRealCLM).comp (fderiv ℝ h p)) w := fun w => by
      rw [← hEq]; rfl
    have hsurj : Surjective L := by
      intro z
      obtain ⟨y, hy⟩ := surjective_of_chartComplexJacobian_det_ne_zero hisoq.2.1.ne' z
      refine ⟨faceToStrip y, ?_⟩
      rw [hLdef, ContinuousLinearMap.comp_apply, stripCLM_apply, stripToFace_faceToStrip]
      exact hy
    have hL10 : L (1, 0) = -L0 (EuclideanSpace.single 1 1) := by
      simp [hLdef, stripCLM_one_zero, hsingle]
    have hL01 : L (0, 1) = L0 (EuclideanSpace.single 0 1) := by
      simp [hLdef, stripCLM_zero_one]
    have hX : L (1, 0) ≠ 0 := by
      rw [hL10, neg_ne_zero]
      exact apply_single_one_ne_zero_of_det hisoq.2.1.ne' 1 one_ne_zero
    refine dzbar_eq_zero_of_proportional hsurj hX hDL ?_
    -- the proportionality relation
    obtain ⟨hdx0, hdy0⟩ := hasFDerivAt_stripPrimitive hθx hθy hp.2.1 (hclosed p hp)
    have hdx : fderiv ℝ h p (1, 0) = θx p := hdx0
    have hdy : fderiv ℝ h p (0, 1) = θy p := hdy0
    obtain ⟨hn0, hn1⟩ := hNag q hqB hq0 hqδ
    -- the chart covector is the derivative of `G`
    have hcov : surfaceChartCovector g (c k) q = fun l => fderiv ℝ G q (EuclideanSpace.single l 1) := by
      rw [surfaceChartCovector_eq_fderivWithin hc hg k hqK']
      funext l
      have hw : HasFDerivWithinAt (g ∘ (c k).coordinates.symm) (fderiv ℝ G q) K q := by
        refine hGd.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (hB.mem_nhds hqB), self_mem_nhdsWithin] with y hyB hyK
          exact (hGF y ⟨hyB, hyK⟩).symm
        · exact (hGF q ⟨hqB, hqK'⟩).symm
      rw [hw.fderivWithin (uniqueDiffOn_coordinateClosure hc k q hqK')]
    have hn0' : N0 (stripToFace p) = (normalizedDensity (C₂.coeff k q) *ᵥ
        fun l => fderiv ℝ G q (EuclideanSpace.single l 1)) 0 := by
      rw [← hcov]; exact hn0
    have hn1' : N1 (stripToFace p) = (normalizedDensity (C₂.coeff k q) *ᵥ
        fun l => fderiv ℝ G q (EuclideanSpace.single l 1)) 1 := by
      rw [← hcov]; exact hn1
    have hstar := isothermal_star_relation (L := L0) (N := normalizedDensity (C₂.coeff k q))
      hisoq.2.1.ne' hisoq.2.2 (fun l => fderiv ℝ G q (EuclideanSpace.single l 1))
    have e10 : (Complex.ofRealCLM.comp ((fderiv ℝ G q).comp stripCLM) +
        (I • Complex.ofRealCLM).comp (fderiv ℝ h p)) (1, 0) =
        -((fderiv ℝ G q (EuclideanSpace.single 1 1) : ℂ) +
          I * ((normalizedDensity (C₂.coeff k q) *ᵥ
            fun l => fderiv ℝ G q (EuclideanSpace.single l 1)) 0 : ℂ)) := by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        stripCLM_one_zero, hsingle, map_neg, hdx, smul_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      rw [hθxdef]; simp only [hn0']
      push_cast; ring
    have e01 : (Complex.ofRealCLM.comp ((fderiv ℝ G q).comp stripCLM) +
        (I • Complex.ofRealCLM).comp (fderiv ℝ h p)) (0, 1) =
        (fderiv ℝ G q (EuclideanSpace.single 0 1) : ℂ) -
          I * ((normalizedDensity (C₂.coeff k q) *ᵥ
            fun l => fderiv ℝ G q (EuclideanSpace.single l 1)) 1 : ℂ) := by
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        stripCLM_zero_one, hdy, smul_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      rw [hθydef]; simp only [hn1']
      push_cast; ring
    rw [e10, e01, hL10, hL01]
    linear_combination (-1 : ℂ) * hstar
  · -- hvread
    intro ε t p hp
    have hqB := hRB p hp
    filter_upwards [nhdsWithin_le_nhds (hB.mem_nhds hqB), self_mem_nhdsWithin] with y hyB hyK
    simp only [hvdef, hψΦ]
    rw [hUuF ε t y ⟨hyB, hyK⟩, hWwF ε t y ⟨hyB, hyK⟩]
    rfl
  · -- hs0
    intro p hp
    obtain ⟨hqB, hq0, -⟩ := hRmem p hp
    have hqK' := hBK _ hqB hq0
    simp only [hsRdef, hψΦ]
    rw [hSqF _ ⟨hqB, hqK'⟩]
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (C₂.posDef k _ hqK').det_pos)
  · -- hdiv
    have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
    set Uo : Set E := B ∩ (c k).domain with hUodef
    have hUo : IsOpen Uo := hB.inter (c k).domain.isOpen
    have hUoK : Uo ⊆ K := fun y hy => hdomK hy.2
    have hUoU : Uo ⊆ U := fun y hy => hBU hy.1
    have hA : ∀ i j, ContDiffOn ℝ 2 (fun y => C₂.coeff k y i j) Uo := fun i j =>
      ((h₂ k i j).mono hUoK).of_le h2le
    have hApos : ∀ y ∈ Uo, (C₂.coeff k y).PosDef := fun y hy => C₂.posDef k y (hUoK hy)
    have heU : ContDiffOn ℝ 2 Φ Uo := (hsm.mono hUoU).of_le h2le
    have hdetUo : ∀ y ∈ Uo, (complexRealJacobian (fderiv ℝ e (chartComplexIso y))).det ≠ 0 :=
      fun y hy => hBdet y hy.1
    have hN : ∀ y ∈ Uo, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
        0 < P.det ∧ P.det⁻¹ • (P * normalizedDensity (C₂.coeff k y) * Pᵀ) = 1 := by
      intro y hy
      have hy' := hiso y ⟨hUoU hy, hUoK hy⟩
      have h1 := hy'.2.1
      have h2 := hy'.2.2
      rw [chartComplexJacobian_isothermalReadingDeriv] at h1 h2
      refine ⟨h1, ?_⟩
      rw [h2, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    have hreal : ∀ (F : E → ℝ) (f : M → ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f →
        ContDiffOn ℝ ∞ F B → (∀ q ∈ B ∩ K, F q = (f ∘ (c k).coordinates.symm) q) →
        (∀ q ∈ (c k).domain,
          chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector f (c k) x) q = 0) →
        ∀ q ∈ Uo, sR (Φ q) * Δ (fun z => F (ψ z)) (Φ q) +
          2 * (fderiv ℝ sR (Φ q) 1 * fderiv ℝ (fun z => F (ψ z)) (Φ q) 1 +
            fderiv ℝ sR (Φ q) I * fderiv ℝ (fun z => F (ψ z)) (Φ q) I) = 0 := by
      intro F f hf hF hFf hdivf q hq
      have hFo : ContDiffOn ℝ 2 F Uo := (hF.mono inter_subset_left).of_le h2le
      have hdivq : coordinateDivergence (fun y => WithLp.toLp 2 (C₂.coeff k y *ᵥ
          fun j => fderiv ℝ F y (EuclideanSpace.basisFun (Fin 2) ℝ j))) q = 0 := by
        rw [← chartDivergence_mulVec_chartGrad_eq, ← hdivf q hq.2]
        apply chartDivergence_congr
        filter_upwards [hUo.mem_nhds hq] with y hy
        congr 1
        funext m
        rw [surfaceChartCovector_eq_fderiv c hc hf hy.2 m]
        have hev : F =ᶠ[𝓝 y] f ∘ (c k).coordinates.symm := by
          filter_upwards [hUo.mem_nhds hy] with y' hy'
          exact hFf y' ⟨hy'.1, hUoK hy'⟩
        simp only [chartGrad]
        rw [hev.fderiv_eq]
      have hL := liouville_relation_isothermal hUo hA hApos hed heU hN hFo hq hdivq
      have hΦo : IsOpen (Φ '' Uo) := isOpen_image_reading e hUo
      have hmem : Φ q ∈ Φ '' Uo := ⟨q, hq, rfl⟩
      have hsc : ContDiffAt ℝ 2
          (fun z => √(√(C₂.coeff k (chartComplexIso.symm (e.symm z))).det)) (Φ q) :=
        (contDiffOn_comp_psi hUo hed heU hdetUo
          (((contDiffOn_quarterDet C₂ h₂ k).mono hUoK).of_le h2le)).contDiffAt
            (hΦo.mem_nhds hmem)
      have huc : ContDiffAt ℝ 2 (fun z => F (chartComplexIso.symm (e.symm z))) (Φ q) :=
        (contDiffOn_comp_psi hUo hed heU hdetUo hFo).contDiffAt (hΦo.mem_nhds hmem)
      have hw := weighted_eq_zero_of_liouville hsc huc hL
      have hev : sR =ᶠ[𝓝 (Φ q)]
          fun z => √(√(C₂.coeff k (chartComplexIso.symm (e.symm z))).det) := by
        have hpre : ψ ⁻¹' Uo ∈ 𝓝 (Φ q) :=
          hψc.continuousAt.preimage_mem_nhds (by rw [hψΦ]; exact hUo.mem_nhds hq)
        filter_upwards [hpre] with z hz
        simp only [hsRdef]
        rw [hSqF _ ⟨hz.1, hUoK hz⟩]
      rw [hev.eq_of_nhds, hev.fderiv_eq]
      exact hw
    intro ε t
    have hint : ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, 0 < p.2 →
        (sR (Φ (stripToFace p)) : ℂ) * Δ (v ε t) (Φ (stripToFace p)) +
          2 * ((fderiv ℝ sR (Φ (stripToFace p)) 1 : ℂ) * fderiv ℝ (v ε t) (Φ (stripToFace p)) 1 +
            (fderiv ℝ sR (Φ (stripToFace p)) I : ℂ) *
              fderiv ℝ (v ε t) (Φ (stripToFace p)) I) = 0 := by
      intro p hp hpos
      have hqB := hRB p hp
      have hqUo : stripToFace p ∈ Uo := ⟨hqB, hBd _ hqB (by simpa using hpos)⟩
      have hZ := hV.mem_nhds (hZV p hp)
      have hfu : ContDiffAt ℝ 2 (fun z => Uu ε t (ψ z)) (Φ (stripToFace p)) :=
        (htr (hUu ε t)).contDiffAt hZ
      have hfw : ContDiffAt ℝ 2 (fun z => Ww ε t (ψ z)) (Φ (stripToFace p)) :=
        (htr (hWw ε t)).contDiffAt hZ
      exact weighted_complex_of_real hfu hfw
        (hreal (Uu ε t) (u₂ ε t) (hu₂ ε t) (hUu ε t) (hUuF ε t) (hdivu₂ ε t) _ hqUo)
        (hreal (Ww ε t) (w₂ ε t) (hw₂ ε t) (hWw ε t) (hWwF ε t) (hdivw₂ ε t) _ hqUo)
    intro p hp
    rcases hp.2.1.lt_or_eq with hpos | hzero
    · exact hint p hp hpos
    obtain ⟨x, y⟩ := p
    simp only at hzero
    subst hzero
    set Ef : ℂ → ℂ := fun z => (sR z : ℂ) * Δ (v ε t) z +
      2 * ((fderiv ℝ sR z 1 : ℂ) * fderiv ℝ (v ε t) z 1 +
        (fderiv ℝ sR z I : ℂ) * fderiv ℝ (v ε t) z I) with hEfdef
    have hEf : ContinuousOn Ef V := by
      have hsc : ContinuousOn (fun z => (sR z : ℂ)) V :=
        Complex.continuous_ofReal.comp_continuousOn hsR.continuousOn
      have hds : ContinuousOn (fun z => fderiv ℝ sR z) V :=
        hsR.continuousOn_fderiv_of_isOpen hV le_rfl
      have hdv : ContinuousOn (fun z => fderiv ℝ (v ε t) z) V :=
        (hv ε t).continuousOn_fderiv_of_isOpen hV (by norm_num)
      have hit : ContinuousOn (fun z => iteratedFDeriv ℝ 2 (v ε t) z) V :=
        ((hv ε t).continuousOn_iteratedFDerivWithin le_rfl hV.uniqueDiffOn).congr
          fun z hz => (iteratedFDerivWithin_of_isOpen 2 hV hz).symm
      have hΔ : ContinuousOn (fun z => Δ (v ε t) z) V := by
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
        exact ((continuous_eval_const _).comp_continuousOn hit).add
          ((continuous_eval_const _).comp_continuousOn hit)
      have hds1 : ContinuousOn (fun z => (fderiv ℝ sR z 1 : ℂ)) V :=
        Complex.continuous_ofReal.comp_continuousOn (hds.clm_apply continuousOn_const)
      have hdsI : ContinuousOn (fun z => (fderiv ℝ sR z I : ℂ)) V :=
        Complex.continuous_ofReal.comp_continuousOn (hds.clm_apply continuousOn_const)
      exact (hsc.mul hΔ).add (continuousOn_const.mul
        ((hds1.mul (hdv.clm_apply continuousOn_const)).add
          (hdsI.mul (hdv.clm_apply continuousOn_const))))
    have hΦc : Continuous Φ := e.continuous.comp chartComplexIso.continuous
    have hline : Continuous fun y : ℝ => Φ (stripToFace (x, y)) :=
      hΦc.comp (stripCLM.continuous.comp (continuous_const.prodMk continuous_id))
    have hcont : ContinuousAt (fun y => Ef (Φ (stripToFace (x, y)))) 0 :=
      (hEf.continuousAt (hV.mem_nhds (hZV (x, 0) hp))).comp
        (f := fun y : ℝ => Φ (stripToFace (x, y))) hline.continuousAt
    have hlim : Tendsto (fun y => Ef (Φ (stripToFace (x, y)))) (𝓝[>] 0)
        (𝓝 (Ef (Φ (stripToFace (x, 0))))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : (fun y => Ef (Φ (stripToFace (x, y)))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hη₀] with y hy
      exact hint (x, y) ⟨hp.1, hy.1.le, hy.2.le⟩ hy.1
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  · -- hsγ
    intro x hx
    have hfB := hRB (x, 0) ⟨hx, le_rfl, hη₀.le⟩
    simp only [hsRdef, hγ₂, hs₂]
    change Sq (ψ (Φ (stripToFace (x, 0)))) = _
    rw [hψΦ, hSqF _ ⟨hfB, hqK x hx⟩]
  · -- hHγ
    intro x hx
    have hfB := hRB (x, 0) ⟨hx, le_rfl, hη₀.le⟩
    simp only [hHdef, hγ₂]
    change Hq (ψ (Φ (stripToFace (x, 0)))) = _
    rw [hψΦ]
    simp only [hHqdef, faceToStrip_stripToFace, hhface]
    rw [hGF _ ⟨hfB, hqK x hx⟩]
    rfl
  · -- `Re H = g` on the strip rectangle
    intro p hp
    obtain ⟨hqB, hq0, -⟩ := hRmem p hp
    have hqK' : stripToFace p ∈ K := hBK _ hqB hq0
    change (Hq (ψ (Φ (stripToFace p)))).re = _
    rw [hψΦ]
    simp only [hHqdef, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    rw [hGF _ ⟨hqB, hqK'⟩]
    rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.secondSurfaceAnalyticData_of_isothermal_re
