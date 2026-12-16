import SurfaceBoundaryFlowInverse
import SurfaceChartFlowBridge
import SurfaceInwardTransverse
import TauCeti.Geometry.Manifold.Boundary.Collar.Local

noncomputable section

open Bundle Filter Function Manifold Set Metric
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Tangential := EuclideanSpace ℝ (Fin 1)
private abbrev Coord := EuclideanSpace ℝ (Fin 2)
private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ↥((𝓡∂ 2).boundary M)
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))

private theorem surfaceNormalSplit_symm_normal (z : Coord) :
    (surfaceNormalSplit.symm z).1 = z 0 := by
  rw [← surfaceNormalSplit_apply_normal (surfaceNormalSplit.symm z),
    ContinuousLinearEquiv.apply_symm_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Each boundary point has an actual one-sided manifold flow, smooth in
the initial point and time on a common neighborhood and obeying the exact
defining-function time read. -/
theorem exists_surfaceInwardLocalFlow_withInverse {a : M} (ha : a ∈ (𝓡∂ 2).boundary M)
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f)
    (hneg : ∀ x (v : TangentSpace HS x), TauCeti.IsOutwardPointing (n := 1) x v →
      mvfderiv HS f x v < 0)
    {X : ∀ x : M, TangentSpace HS x} (hX : ContMDiff HS (𝓡∂ 2).tangent ∞ (T% X))
    {U : Set M} (hU : IsOpen U) (haU : a ∈ U)
    (hunit : ∀ x ∈ U, mvfderiv HS f x (X x) = 1) :
    ∃ (A : Set M) (δ : ℝ) (Φ : M → ℝ → M),
      IsOpen A ∧ a ∈ A ∧ 0 < δ ∧
      IsLocalDiffeomorphAt BP HS ∞ (fun q : Bd M × HalfLine ↦ Φ q.1 (q.2.val 0))
        (⟨a, ha⟩, 0) ∧
      ContMDiffOn ((𝓡∂ 2).prod (𝓡∂ 1)) HS ∞
        (fun q : M × HalfLine ↦ Φ q.1 (q.2.val 0))
        (A ×ˢ TauCeti.EuclideanHalfSpace.normalIio δ) ∧
      ∀ x ∈ A, Φ x 0 = x ∧ IsMIntegralCurveOn (Φ x) X (Ico 0 δ) ∧
        ∀ t ∈ Ico 0 δ, f (Φ x t) = f x + t := by
  let φ := extChartAt HS a
  let T := φ.target ∩ φ.symm ⁻¹' U
  have hat : φ a ∈ φ.target := mem_extChartAt_target a
  have has : a ∈ φ.source := mem_extChartAt_source a
  have hT : T ∈ 𝓝[range HS] (φ a) := by
    rw [← nhdsWithin_extChartAt_target_eq a]
    exact inter_mem self_mem_nhdsWithin ((continuousOn_extChartAt_symm a _ hat).preimage_mem_nhdsWithin
      (hU.mem_nhds (by rwa [φ.left_inv has])))
  obtain ⟨V, hVa, hVT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hT
  obtain ⟨W, hWV, hW, haW⟩ := _root_.mem_nhds_iff.mp hVa
  have hWT : range HS ∩ W ⊆ T := by
    intro z hz
    exact hVT ⟨hWV hz.2, hz.1⟩
  let Split := surfaceNormalSplit
  let c := Split.symm (φ a)
  let p := c.2
  have hc : c = (0, p) := by
    apply Prod.ext
    · rw [surfaceNormalSplit_symm_normal]
      have h := (𝓡∂ 2).isBoundaryPoint_iff.mp ha
      rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
      exact h.symm
    · rfl
  have hbase : Split (0, p) = φ a := by rw [← hc]; exact Split.apply_symm_apply _
  let w : Coord → Coord := fun z ↦ (trivializationAt Coord (TangentSpace HS) a
    (⟨φ.symm z, X (φ.symm z)⟩ : TangentBundle HS M)).2
  let v : ℝ × Tangential → ℝ × Tangential := fun z ↦ Split.symm (w (Split z))
  let W' := Split ⁻¹' W
  have hW' : IsOpen W' := hW.preimage Split.continuous
  have hpW' : (0, p) ∈ W' := by change Split (0, p) ∈ W; rwa [hbase]
  have hw : ContDiffOn ℝ ∞ w T := by
    let : IsManifold HS (∞ + 1) M := inferInstanceAs (IsManifold HS ∞ M)
    exact contDiffOn_boundaryChartVectorField (I := HS) a X hX.contMDiffOn
  have hv : ContDiffOn ℝ ∞ v (TauCeti.HalfSpaceExtension.upperHalfSpace Tangential ∩ W') :=
    Split.symm.contDiff.contDiffOn.comp (hw.comp Split.contDiff.contDiffOn
      (fun z hz ↦ hWT ⟨(surfaceNormalSplit_mem_range z).mpr hz.1, hz.2⟩))
      (mapsTo_univ _ _)
  have hwcoord (z : Coord) : w z =
      tangentCoordChange HS (φ.symm z) a (φ.symm z) (X (φ.symm z)) := by
    change (chartAt (ModelProd H Coord) (⟨a, 0⟩ : TangentBundle HS M)
      (⟨φ.symm z, X (φ.symm z)⟩ : TangentBundle HS M)).2 = _
    exact TangentBundle.coe_chartAt_snd
  have hin : 0 < (v (0, p)).1 := by
    change 0 < (surfaceNormalSplit.symm (w (Split (0, p)))).1
    rw [hbase, surfaceNormalSplit_symm_normal, hwcoord, φ.left_inv has]
    exact surface_normal_pos_of_mvfderiv_eq_one hneg ha has (hunit a haU)
  obtain ⟨Ψ, δ, e, hΨ0, hδ, hΨsm, hΨ, he, he0, hside, hfor, hinv⟩ :=
    exists_halfSpaceBoundaryFlow v hW' hpW' hv hin
  let q (x : M) := Split.symm (φ x)
  let A := φ.source ∩ q ⁻¹' ball (0, p) δ
  let Φ (x : M) (t : ℝ) := φ.symm (Split (Ψ (q x) t))
  have hA : IsOpen A :=
    (Split.symm.continuous.comp_continuousOn (continuousOn_extChartAt a)).isOpen_inter_preimage
      (isOpen_extChartAt_source a) isOpen_ball
  have haA : a ∈ A := by
    refine ⟨has, ?_⟩
    change c ∈ ball (0, p) δ
    rw [hc]
    exact mem_ball_self hδ
  have hq0 {x : M} (hx : x ∈ A) : 0 ≤ (q x).1 := by
    rw [show (q x).1 = φ x 0 from surfaceNormalSplit_symm_normal _]
    exact (chartAt H a x).property
  have hpath {x : M} (hx : x ∈ A) {t : ℝ} (ht : t ∈ Ico 0 δ) :
      Split (Ψ (q x) t) ∈ T ∧
      HasDerivAt (fun u ↦ Split (Ψ (q x) u)) (w (Split (Ψ (q x) t))) t := by
    obtain ⟨hmem, hd⟩ := hΨ (q x) hx.2 (hq0 hx) t ht
    refine ⟨hWT ⟨(surfaceNormalSplit_mem_range _).mpr hmem.1, hmem.2⟩, ?_⟩
    have hd' := Split.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
    have hvel : Split (v (Ψ (q x) t)) = w (Split (Ψ (q x) t)) :=
      Split.apply_symm_apply _
    change HasDerivAt (Split ∘ Ψ (q x)) (w (Split (Ψ (q x) t))) t
    exact hvel ▸ hd'
  have hLoc : IsLocalDiffeomorphAt BP HS ∞
      (fun q : Bd M × HalfLine ↦ Φ q.1 (q.2.val 0)) (⟨a, ha⟩, 0) := by
    let a' : Bd M := ⟨a, ha⟩
    apply isLocalDiffeomorphAt_surfaceBoundaryFlow (a := a') (e := e) hside hfor hinv
    · change c ∈ e.source
      rw [hc]
      exact he0
    · change e c = c
      rw [hc, he]
      exact hΨ0 (0, p)
    · have hsrc : ∀ᶠ q : Bd M × HalfLine in 𝓝 (a', 0), (q.1 : M) ∈ φ.source :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually
          ((isOpen_extChartAt_source a).mem_nhds has)
      filter_upwards [hsrc] with r hr
      have hchart (x : Bd M) (hx : (x : M) ∈ φ.source) :
          q x = (0, chartAt Tangential a' x) := by
        apply Prod.ext
        · rw [show (q x).1 = φ x 0 from surfaceNormalSplit_symm_normal _]
          exact ((TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
            (by simpa only [φ, extChartAt_source] using hx))).mp x.property
        · rw [show (q x).2 = TauCeti.euclideanHalfSpaceBoundaryProj 1 (φ x) from
            surfaceNormalSplit_symm_tangent _, TauCeti.boundaryChartedSpace_chartAt_apply]
          rfl
      change φ.symm (Split (Ψ (q r.1) (r.2.val 0))) =
        φ.symm (Split (e (r.2.val 0, chartAt Tangential a' r.1)))
      rw [he, hchart r.1 hr]
  refine ⟨A, δ, Φ, hA, haA, hδ, hLoc, ?_, ?_⟩
  · have hchartsm : ContMDiffOn HS (𝓡 2) ∞ φ φ.source :=
      by simpa only [φ, extChartAt_source] using
        (contMDiffOn_extChartAt (I := HS) (x := a) (n := ∞))
    have hqsm : ContMDiffOn HS 𝓘(ℝ, ℝ × Tangential) ∞ q A :=
      Split.symm.contDiff.contMDiff.comp_contMDiffOn (hchartsm.mono inter_subset_left)
    have htime : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : HalfLine ↦ t.val 0) :=
      (EuclideanSpace.proj 0).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff
    have hmap : MapsTo (Prod.fst : M × HalfLine → M)
        (A ×ˢ TauCeti.EuclideanHalfSpace.normalIio δ) A := fun _ hx ↦ hx.1
    have hpair : ContMDiffOn ((𝓡∂ 2).prod (𝓡∂ 1)) 𝓘(ℝ, (ℝ × Tangential) × ℝ) ∞
        (fun x : M × HalfLine ↦ (q x.1, x.2.val 0))
        (A ×ˢ TauCeti.EuclideanHalfSpace.normalIio δ) :=
      (hqsm.comp contMDiff_fst.contMDiffOn hmap).prodMk_space
        ((htime.comp contMDiff_snd).contMDiffOn)
    have hflow := hΨsm.contMDiffOn.comp hpair (fun x hx ↦
      ⟨⟨TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mpr (hq0 hx.1), hx.1.2⟩,
        ⟨x.2.property, hx.2⟩⟩)
    refine (contMDiffOn_extChartAt_symm a).comp
      (Split.contDiff.contMDiff.comp_contMDiffOn hflow) ?_
    intro x hx
    exact (hpath hx.1 ⟨x.2.property, hx.2⟩).1.1
  · intro x hx
    have hzero : Φ x 0 = x := by
      simp only [Φ, hΨ0, q, ContinuousLinearEquiv.apply_symm_apply, φ.left_inv hx.1]
    have hcurve : IsMIntegralCurveOn (Φ x) X (Ico 0 δ) := by
      apply isMIntegralCurveOn_of_within_extChartAt X a
        (f := fun t ↦ Split (Ψ (q x) t))
      · exact fun t ht ↦ (hpath hx ht).1.1
      · intro t ht
        rw [← hwcoord]
        exact (hpath hx ht).2.hasDerivWithinAt
    refine ⟨hzero, hcurve, ?_⟩
    intro t ht
    simpa only [hzero, sub_zero] using
      surfaceCollar_definingFunction_read_time hf hcurve (convex_Ico 0 δ).isPreconnected
        (fun u hu ↦ hunit _ (hpath hx hu).1.2) ⟨le_rfl, hδ⟩ ht

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceInwardLocalFlow_withInverse
