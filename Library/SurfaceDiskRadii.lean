import SurfaceAngularCircleReadout
import EuclideanAnnulusRadii
noncomputable section
open Set Filter Metric TauCeti
open scoped Manifold ContDiff Topology
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

-- The compact chart image lies in the corresponding Euclidean ball.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.compact_chart_image {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {K : Set M}
    (hK : IsCompact K) (hKd : K ⊆ d.openDisk) :
    IsCompact ((extChartAt (𝓡∂ 2) x) '' K) ∧
    (extChartAt (𝓡∂ 2) x) '' K ⊆ ball ((extChartAt (𝓡∂ 2) x) x) d.radius := by
  let J := extChartAt (𝓡∂ 2) x
  have hJs : K ⊆ J.source := by
    intro p hp
    have h := d.openDisk_subset_chartSource (hKd hp)
    simpa only [J, extChartAt_source, hd] using h
  refine ⟨hK.image_of_continuousOn ((continuousOn_extChartAt x).mono hJs), ?_⟩
  rintro q ⟨p, hp, rfl⟩
  obtain ⟨v, hv, hvp⟩ := hKd hp
  have ht : v ∈ J.target := by
    have h := d.ball_target (ball_subset_closedBall hv)
    simpa only [J, extChartAt, hd] using h
  have hi : J.symm v = p := by simpa only [J, extChartAt, hd] using hvp
  rw [← hi, J.right_inv ht]
  simpa only [J, extChartAt, hd] using hv

-- A compact local cutoff support gives radii inside the actual chart disk.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.exists_cutoff_radii {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {K : Set M}
    (hK : IsCompact K) (hxK : x ∈ K) (hKd : K ⊆ d.openDisk)
    (ψ : M → ℝ) (hψ : ∀ᶠ z in 𝓝 x, ψ z = 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < d.radius ∧
      (extChartAt (𝓡∂ 2) x) '' K ⊆ ball ((extChartAt (𝓡∂ 2) x) x) b ∧
      (∀ y : E₂, dist y ((extChartAt (𝓡∂ 2) x) x) ≤ a →
        ψ ((extChartAt (𝓡∂ 2) x).symm y) = 0) := by
  let J := extChartAt (𝓡∂ 2) x
  obtain ⟨hcompact, hball⟩ := d.compact_chart_image hd hK hKd
  have htarget : J.target ∈ 𝓝 (J x) := by
    apply mem_of_superset (ball_mem_nhds _ d.radius_pos)
    simpa only [J, extChartAt, hd] using (ball_subset_closedBall.trans d.ball_target)
  have hcont : ContinuousAt J.symm (J x) := (continuousOn_extChartAt_symm x).continuousAt htarget
  have hinv : J.symm (J x) = x := J.left_inv (mem_extChartAt_source x)
  have hz : ∀ᶠ y in 𝓝 (J x), ψ (J.symm y) = 0 := by
    have hh : ∀ᶠ z in 𝓝 (J.symm (J x)), ψ z = 0 := by simpa only [hinv] using hψ
    exact hcont.tendsto.eventually hh
  exact exists_euclidean_annulus_radii_of_compact_support hcompact
    (mem_image_of_mem J hxK) hball hz

-- Apply radius selection to the excision cover.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem exists_excision_disk_cutoff_radii
    {ι : Type*} (center : ι → M) (d : (i : ι) → InteriorCoordinateDisk (center i))
    (hd : ∀ i, (d i).chart = chartAt (EuclideanHalfSpace 2) (center i))
    (hdis : Pairwise (fun i j => Disjoint (d i).closedDisk (d j).closedDisk))
    {W : Set M} (hcover : closure W ⊆ ⋃ i, (d i).openDisk)
    (hcent : ∀ i, center i ∈ closure W)
    (ψ : M → ℝ) (hψ : ∀ i, ∀ᶠ z in 𝓝 (center i), ψ z = 0) (i : ι) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < (d i).radius ∧
      (extChartAt (𝓡∂ 2) (center i)) '' (closure W ∩ (d i).closedDisk) ⊆
        ball ((extChartAt (𝓡∂ 2) (center i)) (center i)) b ∧
      (∀ y : E₂, dist y ((extChartAt (𝓡∂ 2) (center i)) (center i)) ≤ a →
        ψ ((extChartAt (𝓡∂ 2) (center i)).symm y) = 0) := by
  have hk : IsCompact (closure W ∩ (d i).closedDisk) := by
    rw [Set.inter_comm]
    exact (d i).isCompact_closedDisk.inter_right isClosed_closure
  have hkc : center i ∈ closure W ∩ (d i).closedDisk :=
    ⟨hcent i, (d i).openDisk_subset_closedDisk (d i).center_mem_openDisk⟩
  have hkd : closure W ∩ (d i).closedDisk ⊆ (d i).openDisk :=
    disjoint_closedDisks_inter_cover_subset
      (fun j => (d j).openDisk_subset_closedDisk) hdis hcover i
  exact (d i).exists_cutoff_radii (hd i) hk hkc hkd ψ (hψ i)

-- Localized pieces inherit a closed support bound.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem localized_topForm_tsupport_subset_closed
    (β δ : RoughForm (𝓡∂ 2) M ℝ 2) {V K : Set M} (hK : IsClosed K)
    (hβs : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ V)
    (hδs : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) δ ⊆ K)
    (hread : ∀ x ∈ V, β x = δ x) :
    _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ K := by
  change closure {x | β x ≠ 0} ⊆ K
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  have hxV : x ∈ V := hβs (subset_closure hx)
  have hδzero : δ x = 0 := _root_.image_eq_zero_of_notMem_tsupport
    (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) (fun hs => hxK (hδs hs))
  exact hx ((hread x hxV).trans hδzero)

-- The cutoff is one on the selected outer sphere inside the disk.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.outer_sphere_cutoff_one {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {W : Set M} {b : ℝ}
    (hb : b < d.radius)
    (himage : (extChartAt (𝓡∂ 2) x) '' (closure W ∩ d.closedDisk) ⊆
      ball ((extChartAt (𝓡∂ 2) x) x) b)
    (ψ : M → ℝ) (hψ : ∀ z ∉ W, ψ z = 1) {y : E₂}
    (hy : dist y ((extChartAt (𝓡∂ 2) x) x) = b) :
    ψ ((extChartAt (𝓡∂ 2) x).symm y) = 1 := by
  let J := extChartAt (𝓡∂ 2) x
  have hyball : y ∈ closedBall (J x) d.radius := by
    apply mem_closedBall.mpr
    rw [hy]
    exact hb.le
  have hyt : y ∈ J.target := by
    have h := d.ball_target (by simpa only [J, extChartAt, hd] using hyball)
    simpa only [J, extChartAt, hd] using h
  have hyd : J.symm y ∈ d.closedDisk := by
    refine ⟨y, ?_, ?_⟩
    · simpa only [J, extChartAt, hd] using hyball
    · simp only [J, extChartAt, hd]
  apply hψ
  intro hyW
  have hJ : J (J.symm y) ∈ ball (J x) b :=
    himage (mem_image_of_mem J ⟨subset_closure hyW, hyd⟩)
  rw [J.right_inv hyt] at hJ
  have hlt := mem_ball.mp hJ
  rw [hy] at hlt
  exact (lt_irrefl b) hlt

-- The localized coefficient vanishes outside the selected outer ball.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.outer_coefficient_eq_zero {x : M} (d : InteriorCoordinateDisk x)
    {W : Set M} {b : ℝ}
    (himage : (extChartAt (𝓡∂ 2) x) '' (closure W ∩ d.closedDisk) ⊆
      ball ((extChartAt (𝓡∂ 2) x) x) b)
    (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hsd : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ d.openDisk)
    (hsW : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ closure W)
    {y : E₂} (hy : b ≤ dist y ((extChartAt (𝓡∂ 2) x) x)) :
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y = 0 := by
  classical
  let J := extChartAt (𝓡∂ 2) x
  by_cases hyt : y ∈ J.target
  · apply unsigned_chartCoefficient_eq_zero_of_value_eq_zero
    apply _root_.image_eq_zero_of_notMem_tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ)
    intro hs
    have hmem : J (J.symm y) ∈ ball (J x) b := himage
      (mem_image_of_mem J ⟨hsW hs, d.openDisk_subset_closedDisk (hsd hs)⟩)
    rw [J.right_inv hyt] at hmem
    exact (not_lt_of_ge hy) (mem_ball.mp hmem)
  · simp only [RoughForm.signedInChartAt_apply, dite_eq_right
      (show y ∉ (extChartAt (𝓡∂ 2) x).target from hyt)]

-- The localized coefficient vanishes in the selected inner ball.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.inner_coefficient_eq_zero {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {a : ℝ} (ha : a < d.radius)
    (f : M → ℂ) (ψ : M → ℝ) (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hψ : ∀ y : E₂, dist y ((extChartAt (𝓡∂ 2) x) x) ≤ a →
      ψ ((extChartAt (𝓡∂ 2) x).symm y) = 0)
    (hread : ∀ z ∈ d.openDisk, β z = mextDeriv (fun w => ψ w • surfaceAngularForm f w) z)
    {y : E₂} (hy : dist y ((extChartAt (𝓡∂ 2) x) x) < a) :
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y = 0 := by
  let J := extChartAt (𝓡∂ 2) x
  have hyball : y ∈ ball (J x) d.radius := mem_ball.mpr (lt_trans hy ha)
  have hyt : y ∈ J.target := by
    have h := d.ball_target (ball_subset_closedBall (by simpa only [J, extChartAt, hd] using hyball))
    simpa only [J, extChartAt, hd] using h
  have hyd : J.symm y ∈ d.openDisk := by
    refine ⟨y, ?_, ?_⟩
    · simpa only [J, extChartAt, hd] using hyball
    · simp only [J, extChartAt, hd]
  have hsource : J.symm y ∈ J.source := J.map_target hyt
  have hsourceN : J.source ∈ 𝓝 (J.symm y) := (isOpen_extChartAt_source x).mem_nhds hsource
  have hcont : ContinuousAt J (J.symm y) := (continuousOn_extChartAt x).continuousAt hsourceN
  have hballN : ball (J x) a ∈ 𝓝 (J (J.symm y)) := by
    rw [J.right_inv hyt]
    exact isOpen_ball.mem_nhds (mem_ball.mpr hy)
  have hψlocal : ∀ᶠ z in 𝓝 (J.symm y), ψ z = 0 := by
    filter_upwards [hcont.tendsto.eventually hballN, hsourceN] with z hz hzs
    have hz' := hψ (J z) (le_of_lt (mem_ball.mp hz))
    rwa [J.left_inv hzs] at hz'
  apply unsigned_chartCoefficient_eq_zero_of_value_eq_zero
  rw [hread _ hyd]
  exact surfaceAngular_cutoff_mextDeriv_eq_zero f ψ (J.symm y) hψlocal

-- The actual localized coefficient is supported on the complex annulus.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.coefficient_eq_zero_off_complexAnnulus
    {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {W : Set M} {a b : ℝ}
    (ha : a < d.radius)
    (himage : (extChartAt (𝓡∂ 2) x) '' (closure W ∩ d.closedDisk) ⊆
      ball ((extChartAt (𝓡∂ 2) x) x) b)
    (f : M → ℂ) (ψ : M → ℝ) (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hψ : ∀ y : E₂, dist y ((extChartAt (𝓡∂ 2) x) x) ≤ a →
      ψ ((extChartAt (𝓡∂ 2) x).symm y) = 0)
    (hread : ∀ z ∈ d.openDisk, β z = mextDeriv (fun w => ψ w • surfaceAngularForm f w) z)
    (hsd : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ d.openDisk)
    (hsW : _root_.tsupport (α := E₂ [⋀^Fin 2]→L[ℝ] ℝ) β ⊆ closure W)
    {y : E₂} (hy : y ∉ euclideanTwoToComplex ⁻¹' {z : ℂ |
      a ≤ ‖z - euclideanTwoToComplex ((extChartAt (𝓡∂ 2) x) x)‖ ∧
      ‖z - euclideanTwoToComplex ((extChartAt (𝓡∂ 2) x) x)‖ ≤ b}) :
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y = 0 := by
  have he : ‖euclideanTwoToComplex y - euclideanTwoToComplex ((extChartAt (𝓡∂ 2) x) x)‖ =
      dist y ((extChartAt (𝓡∂ 2) x) x) := by
    simpa only [dist_eq_norm] using euclideanTwoToComplex.isometry.dist_eq y ((extChartAt (𝓡∂ 2) x) x)
  simp only [mem_preimage, mem_ofPred_eq, he, not_and_or, not_le] at hy
  rcases hy with hinner | houter
  · exact d.inner_coefficient_eq_zero hd ha f ψ β hψ hread hinner
  · exact d.outer_coefficient_eq_zero himage β hsd hsW (le_of_lt houter)

-- On the annulus, the localized coefficient is the actual complex pullback.
omit [T2Space M] in
theorem InteriorCoordinateDisk.coefficient_eq_complexCutoff_on_annulus
    {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {b : ℝ} (hb : b < d.radius)
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f) (ψ : M → ℝ)
    (hφ : IsSmoothForm (𝓡∂ 2) 1 (fun z => ψ z • surfaceAngularForm f z))
    (β : RoughForm (𝓡∂ 2) M ℝ 2)
    (hread : ∀ z ∈ d.openDisk, β z = mextDeriv (fun w => ψ w • surfaceAngularForm f w) z)
    {y : E₂} (hy : ‖euclideanTwoToComplex y -
      euclideanTwoToComplex ((extChartAt (𝓡∂ 2) x) x)‖ ≤ b) :
    let G := fun w : ℂ => f ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    let χ := fun w : ℂ => ψ ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w))
    β.signedInChartAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis x (fun _ => 1) y =
      extDeriv (fun v => (χ (euclideanTwoToComplex v) •
        (planarAngularForm (G (euclideanTwoToComplex v))).compContinuousLinearMap
          (fderiv ℝ G (euclideanTwoToComplex v))).compContinuousLinearMap
            euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap) y
        ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] := by
  let J := extChartAt (𝓡∂ 2) x
  have he : ‖euclideanTwoToComplex y - euclideanTwoToComplex (J x)‖ = dist y (J x) := by
    simpa only [dist_eq_norm] using euclideanTwoToComplex.isometry.dist_eq y (J x)
  have hyball : y ∈ ball (J x) d.radius := mem_ball.mpr (lt_of_le_of_lt (he ▸ hy) hb)
  have hsub : ball (J x) d.radius ⊆ J.target := by
    simpa only [J, extChartAt, hd] using (ball_subset_closedBall.trans d.ball_target)
  have hyi : y ∈ interior J.target := interior_maximal hsub isOpen_ball hyball
  have hyd : J.symm y ∈ d.openDisk := by
    refine ⟨y, ?_, ?_⟩
    · simpa only [J, extChartAt, hd] using hyball
    · simp only [J, extChartAt, hd]
  exact surfaceAngular_signedCoefficient_eq_canonicalComplexCutoff f hf ψ hφ β x hyi (hread _ hyd)

-- A smooth surface cutoff has a smooth complex chart reading in the disk.
omit [T2Space M] in
theorem surfaceChart_realReading_contDiffAt
    (ψ : M → ℝ) (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 ψ) (x : M) {y : E₂}
    (hy : y ∈ interior (extChartAt (𝓡∂ 2) x).target) :
    ContDiffAt ℝ 1
      (fun w : ℂ => ψ ((extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm w)))
      (euclideanTwoToComplex y) := by
  have hs : (extChartAt (𝓡∂ 2) x).target ∈ 𝓝 y :=
    mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hj : ContMDiffAt 𝓘(ℝ, E₂) (𝓡∂ 2) 1 (extChartAt (𝓡∂ 2) x).symm y :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡∂ 2) (n := 1) x (interior_subset hy))).contMDiffAt hs
  have hc : ContDiffAt ℝ 1 (fun z : E₂ => ψ ((extChartAt (𝓡∂ 2) x).symm z)) y :=
    ((hψ _).comp y hj).contDiffAt
  have hc' : ContDiffAt ℝ 1 (fun z : E₂ => ψ ((extChartAt (𝓡∂ 2) x).symm z))
      (euclideanTwoToComplex.symm (euclideanTwoToComplex y)) := by simpa using hc
  have hh := hc'.comp (euclideanTwoToComplex y)
    euclideanTwoToComplex.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  simpa only [euclideanTwoToComplex.symm_apply_apply, Function.comp_def] using hh

-- A complex point inside the chosen radius lies in the actual interior chart disk.
omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InteriorCoordinateDisk.complex_point_in_disk
    {x : M} (d : InteriorCoordinateDisk x)
    (hd : d.chart = chartAt (EuclideanHalfSpace 2) x) {b : ℝ} (hb : b < d.radius)
    {z : ℂ} (hz : ‖z - euclideanTwoToComplex ((extChartAt (𝓡∂ 2) x) x)‖ ≤ b) :
    euclideanTwoToComplex.symm z ∈ interior (extChartAt (𝓡∂ 2) x).target ∧
    (extChartAt (𝓡∂ 2) x).symm (euclideanTwoToComplex.symm z) ∈ d.openDisk := by
  let J := extChartAt (𝓡∂ 2) x
  let y := euclideanTwoToComplex.symm z
  have he : dist y (J x) = ‖z - euclideanTwoToComplex (J x)‖ := by
    have h := euclideanTwoToComplex.isometry.dist_eq y (J x)
    simpa only [dist_eq_norm, y, euclideanTwoToComplex.apply_symm_apply] using h.symm
  have hyball : y ∈ ball (J x) d.radius := mem_ball.mpr (lt_of_le_of_lt (he ▸ hz) hb)
  have hsub : ball (J x) d.radius ⊆ J.target := by
    simpa only [J, extChartAt, hd] using (ball_subset_closedBall.trans d.ball_target)
  refine ⟨interior_maximal hsub isOpen_ball hyball, ?_⟩
  refine ⟨y, ?_, ?_⟩
  · simpa only [J, extChartAt, hd] using hyball
  · simp only [y, extChartAt, hd]

#print axioms InteriorCoordinateDisk.complex_point_in_disk
#print axioms surfaceChart_realReading_contDiffAt
#print axioms InteriorCoordinateDisk.coefficient_eq_complexCutoff_on_annulus
#print axioms InteriorCoordinateDisk.coefficient_eq_zero_off_complexAnnulus
#print axioms InteriorCoordinateDisk.inner_coefficient_eq_zero
#print axioms InteriorCoordinateDisk.outer_coefficient_eq_zero
#print axioms InteriorCoordinateDisk.outer_sphere_cutoff_one
#print axioms localized_topForm_tsupport_subset_closed
#print axioms exists_excision_disk_cutoff_radii
#print axioms InteriorCoordinateDisk.exists_cutoff_radii
#print axioms InteriorCoordinateDisk.compact_chart_image
end PLaplaceGenus
