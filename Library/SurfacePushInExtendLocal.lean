import SurfacePushInExtendChart

/-!
# Local extension of the pushed density across `ψ (∂M)`

Near a boundary point `p`, `ψ = E⁻¹ ∘ Φ(·, τ) ∘ E` for a chart `E` of the maximal atlas and a
globally smooth plane flow `Φ`. Read `N` in `E` (`atlasReading`, smooth up to the boundary),
extend it by Seeley's extension to a smooth positive definite field `B` on an open neighbourhood
`U₂` of `E p` in the plane, and push `B` forward by the plane diffeomorphism `Φ(·, τ)` (inverse
`Φ(·, -τ)`). Read in the charts of `c` through the transitions `E → c j`, this is a local positive
density on an open set `W ∋ ψ p` of the interior (`flowLocalDensity`), agreeing with the pushed
density `pushDensity … N` on `W ∩ ψ '' interior M`. The neighbourhood `W` is cut down with the
embedding property of `ψ`, so that every point of `W ∩ range ψ` is the image of a point where the
flow representation holds.
-/

open Set Filter Matrix TopologicalSpace Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-! ### The plane push and its reading in the charts of `c` -/

/-- The push of the field `B` by the plane map `Φ(·, τ)`, at the point `w`. -/
def planePush (Φ : E2 → ℝ → E2) (τ : ℝ) (B : E2 → Mat₂) (w : E2) : Mat₂ :=
  densityPush (euclideanJacobian (fderiv ℝ (fun z => Φ z τ) (Φ w (-τ)))) (B (Φ w (-τ)))

/-- A field given in the chart `e`, read in the chart `c j`. -/
def chartFieldReading (c : ι → RelativelyCompactSurfaceChart M)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (F : E2 → Mat₂) (j : ι) (q : E2) : Mat₂ :=
  densityPushAbs (euclideanJacobian (fderiv ℝ ((c j).coordinates ∘ (e.extend (𝓡∂ 2)).symm)
    (e.extend (𝓡∂ 2) ((c j).coordinates.symm q)))) (F (e.extend (𝓡∂ 2) ((c j).coordinates.symm q)))

theorem flow_inv {Φ : E2 → ℝ → E2} (hΦ0 : ∀ q, Φ q 0 = q)
    (hΦadd : ∀ q t u, Φ q (t + u) = Φ (Φ q t) u) (τ : ℝ) (z : E2) : Φ (Φ z τ) (-τ) = z := by
  rw [← hΦadd, add_neg_cancel, hΦ0]

theorem flow_inv' {Φ : E2 → ℝ → E2} (hΦ0 : ∀ q, Φ q 0 = q)
    (hΦadd : ∀ q t u, Φ q (t + u) = Φ (Φ q t) u) (τ : ℝ) (z : E2) : Φ (Φ z (-τ)) τ = z := by
  rw [← hΦadd, neg_add_cancel, hΦ0]

theorem planePush_smooth {Φ : E2 → ℝ → E2} (hΦ : ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2))
    (hΦ0 : ∀ q, Φ q 0 = q) (hΦadd : ∀ q t u, Φ q (t + u) = Φ (Φ q t) u) {τ : ℝ} (hτ : 0 ≤ τ)
    {B : E2 → Mat₂} {U : Set E2} (hU : IsOpen U) (hB : ∀ a b, ContDiffOn ℝ ∞ (fun x => B x a b) U)
    (hBp : ∀ x ∈ U, (B x).PosDef) {w : E2} (hw : Φ w (-τ) ∈ U) :
    EntrySmoothAt (planePush Φ τ B) univ w ∧ (planePush Φ τ B w).PosDef := by
  have hτc : ContDiff ℝ ∞ (fun z => Φ z τ) := hΦ.comp (contDiff_id.prodMk contDiff_const)
  have hmc : ContDiff ℝ ∞ (fun z => Φ z (-τ)) := hΦ.comp (contDiff_id.prodMk contDiff_const)
  have hd : ContDiff ℝ ∞ (fderiv ℝ (fun z => Φ z τ)) := hτc.fderiv_right (m := ∞) (by simp)
  have hJ : EntrySmoothAt (fun w => euclideanJacobian (fderiv ℝ (fun z => Φ z τ) (Φ w (-τ))))
      univ w :=
    entrySmoothAt_euclideanJacobian ((hd.comp hmc).contDiffAt.contDiffWithinAt)
  have hBw : EntrySmoothAt (fun w => B (Φ w (-τ))) univ w := fun a b =>
    (ContDiffAt.comp (g := fun x => B x a b) w ((hB a b).contDiffAt (hU.mem_nhds hw))
      hmc.contDiffAt).contDiffWithinAt
  have hpos := SurfacePushIn.det_fderiv_flow_pos hΦ hΦ0 hΦadd hτ (Φ w (-τ))
  exact ⟨hJ.densityPush' hBw hpos.ne', posDef_densityPush hpos (hBp _ hw)⟩


/-- Chain rule for the transitions `e → c j → c j'`. -/
theorem jacobian_transition_chain (hA : OrientedSurfaceCover c)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {j j' : ι} {y : M} (hye : y ∈ e.source) (hyj : y ∈ (c j).source) (hyj' : y ∈ (c j').source)
    (hint : y ∈ (𝓡∂ 2).interior M) :
    euclideanJacobian (fderiv ℝ ((c j').coordinates ∘ (e.extend (𝓡∂ 2)).symm) (e.extend (𝓡∂ 2) y)) =
      euclideanJacobian (fderiv ℝ ((c j).coordinateChange (c j')) ((c j).coordinates y)) *
        euclideanJacobian (fderiv ℝ ((c j).coordinates ∘ (e.extend (𝓡∂ 2)).symm)
          (e.extend (𝓡∂ 2) y)) := by
  have hjc := (c j).source_subset hyj
  have hjc' := (c j').source_subset hyj'
  set E := e.extend (𝓡∂ 2)
  set τj := (c j).coordinates ∘ E.symm
  set T : ChartPlane → ChartPlane := ((c j).coordinateChange (c j') : ChartPlane → ChartPlane)
  have hτd : DifferentiableAt ℝ τj (E y) :=
    (SurfacePushIn.contDiffAt_extend_transition he (hA.mem_atlas j) hye hjc hint).differentiableAt
      (by simp)
  have hτy : τj (E y) = (c j).coordinates y := by
    simp only [τj, E, Function.comp_apply, e.extend_left_inv hye]
  have hTd : DifferentiableAt ℝ T (τj (E y)) := by
    rw [hτy]
    exact (SurfacePushIn.contDiffAt_extend_transition (hA.mem_atlas j) (hA.mem_atlas j') hjc hjc'
      hint).differentiableAt (by simp)
  have hev : (c j').coordinates ∘ E.symm =ᶠ[𝓝 (E y)] T ∘ τj := by
    filter_upwards [(e.continuousAt_extend_symm hye).preimage_mem_nhds
      (by rw [e.extend_left_inv hye]; exact (c j).chart.open_source.mem_nhds hjc)] with v hv
    show (c j').coordinates (E.symm v) =
      (c j').coordinates ((c j).coordinates.symm ((c j).coordinates (E.symm v)))
    rw [(c j).chart.extend_left_inv hv]
  rw [hev.fderiv_eq, fderiv_comp (E y) hTd hτd, euclideanJacobian_comp, hτy]

/-- **A positive field in an atlas chart is a local positive density.** -/
def chartLocalDensity (hA : OrientedSurfaceCover c)
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) M)
    {F : E2 → Mat₂} {W : Set M} (hWi : W ⊆ (𝓡∂ 2).interior M)
    (hWe : W ⊆ e.source)
    (hF : ∀ y ∈ W, EntrySmoothAt F univ (e.extend (𝓡∂ 2) y) ∧ (F (e.extend (𝓡∂ 2) y)).PosDef) :
    LocalPosDensity c W where
  coeff := chartFieldReading c e F
  contDiffOn := by
    intro j m l q₀ hq₀
    obtain ⟨⟨hs, hW⟩, hq'⟩ := (c j).coordinates_symm_mem_of_mem_openDomain hq₀
    set y := (c j).coordinates.symm q₀
    have hyc : y ∈ (c j).chart.source := (c j).source_subset hs
    have hye : y ∈ e.source := hWe hW
    have hyint := hWi hW
    set E := e.extend (𝓡∂ 2)
    set σ : E2 → E2 := E ∘ (c j).coordinates.symm
    set τj := (c j).coordinates ∘ E.symm
    have hσ : ContDiffAt ℝ ∞ σ q₀ := by
      have := SurfacePushIn.contDiffAt_extend_transition (hA.mem_atlas j) he hyc hye hyint
      rwa [hq'] at this
    have hσq : σ q₀ = E y := rfl
    have hτ : ContDiffAt ℝ ∞ τj (E y) :=
      SurfacePushIn.contDiffAt_extend_transition he (hA.mem_atlas j) hye hyc hyint
    have hdτ : ContDiffAt ℝ ∞ (fderiv ℝ τj) (σ q₀) := hτ.fderiv_right (m := ∞) (by simp)
    have hJ : EntrySmoothAt (fun q => euclideanJacobian (fderiv ℝ τj (σ q))) univ q₀ :=
      entrySmoothAt_euclideanJacobian (hdτ.comp q₀ hσ).contDiffWithinAt
    have hFs : EntrySmoothAt (fun q => F (σ q)) univ q₀ := fun a b =>
      (ContDiffAt.comp (g := fun z => F z a b) q₀
        (contDiffWithinAt_univ.1 ((hF y hW).1 a b)) hσ).contDiffWithinAt
    have hinv := SurfacePushIn.jacobian_transition_mul_inv he (hA.mem_atlas j) hye hyc hyint
    have hdet : (euclideanJacobian (fderiv ℝ τj (σ q₀))).det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hinv
      rw [det_mul, det_one] at this
      change (euclideanJacobian (fderiv ℝ τj (E y))).det * _ = 1 at this
      rw [← hσq, h0, zero_mul] at this
      exact zero_ne_one this
    exact contDiffWithinAt_univ.1 ((hJ.densityPushAbs hFs hdet) m l) |>.contDiffWithinAt
  posDef := by
    intro j q hq
    obtain ⟨⟨hs, hW⟩, -⟩ := (c j).coordinates_symm_mem_of_mem_openDomain hq
    set y := (c j).coordinates.symm q
    have hyc : y ∈ (c j).chart.source := (c j).source_subset hs
    have hinv := SurfacePushIn.jacobian_transition_mul_inv he (hA.mem_atlas j) (hWe hW) hyc (hWi hW)
    have hdet : (euclideanJacobian (fderiv ℝ ((c j).coordinates ∘ (e.extend (𝓡∂ 2)).symm)
        (e.extend (𝓡∂ 2) y))).det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hinv
      rw [det_mul, det_one, h0, zero_mul] at this
      exact zero_ne_one this
    exact posDef_densityPushAbs hdet (hF y hW).2
  change_coordinates := by
    intro j j' q hq hqW
    obtain ⟨y, ⟨⟨hyj, hyj'⟩, hyint⟩, rfl⟩ := hq
    obtain ⟨⟨-, hW⟩, -⟩ := (c j).coordinates_symm_mem_of_mem_openDomain hqW
    have hyjc := (c j).source_subset hyj
    have hsy : (c j).coordinates.symm ((c j).coordinates y) = y := (c j).chart.extend_left_inv hyjc
    rw [hsy] at hW
    have hT : (c j).coordinateChange (c j') ((c j).coordinates y) = (c j').coordinates y :=
      coordinateChange_coordinates hyj
    have hsy' : (c j').coordinates.symm ((c j').coordinates y) = y :=
      (c j').chart.extend_left_inv ((c j').source_subset hyj')
    unfold chartFieldReading
    rw [hT, hsy', hsy, jacobian_transition_chain hA he (hWe hW) hyj hyj' hyint, densityPushAbs_mul,
      densityPushAbs_eq (overlap_jacobian_det_pos hA.mem_atlas hA.orient
        ⟨y, ⟨⟨hyj, hyj'⟩, hyint⟩, rfl⟩)]


/-- **Local extension of the pushed density at the image of a boundary point.** -/
theorem localDensityExtension_of_flow (hA : OrientedSurfaceCover c) {N : InteriorConformalDensity c}
    (hNs : ∀ k a b, ContDiffOn ℝ ∞ (fun q => N.coeff k q a b) (c k).coordinateClosure)
    (hNp : ∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).PosDef)
    {ψ : M → M} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M) (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hor : SurfaceOrientationPreserving c ψ) (hemb : Topology.IsEmbedding ψ)
    {τ : ℝ} (hτ : 0 < τ) {Fl : M → ℝ → M} (hFlψ : ∀ x, Fl x τ = ψ x)
    {p : M} (hpb : p ∈ (𝓡∂ 2).boundary M) {k : ι} (hpk : p ∈ (c k).source)
    (hloc : ∃ a : M, ∃ Φ : E2 → ℝ → E2, ContDiff ℝ ∞ (fun z : E2 × ℝ => Φ z.1 z.2) ∧
      (∀ q, Φ q 0 = q) ∧ (∀ q t u, Φ q (t + u) = Φ (Φ q t) u) ∧
      ∃ Nset : Set M, IsOpen Nset ∧ p ∈ Nset ∧ Nset ⊆ (extChartAt (𝓡∂ 2) a).source ∧
      ∀ y ∈ Nset, ∀ t ∈ Icc 0 τ,
        Φ (extChartAt (𝓡∂ 2) a y) t ∈ (extChartAt (𝓡∂ 2) a).target ∧
        Fl y t = (extChartAt (𝓡∂ 2) a).symm (Φ (extChartAt (𝓡∂ 2) a y) t)) :
    LocalDensityExtension c (pushDensity hA hψ hinj hint hbij hor N) (ψ p) := by
  obtain ⟨a, Φ, hΦ, hΦ0, hΦadd, Nset, hNo, hpN, hNsub, hN⟩ := hloc
  set e₀ := chartAt (EuclideanHalfSpace 2) a with he₀def
  have he₀ : e₀ ∈ atlas (EuclideanHalfSpace 2) M := chart_mem_atlas _ a
  set E := e₀.extend (𝓡∂ 2) with hE
  have hNsub' : Nset ⊆ e₀.source := fun y hy => by
    have := hNsub hy; rwa [extChartAt_source] at this
  have hN' : ∀ y ∈ Nset, ∀ t ∈ Icc 0 τ, Φ (E y) t ∈ E.target ∧ Fl y t = E.symm (Φ (E y) t) := hN
  have hpe : p ∈ e₀.source := hNsub' hpN
  set z₀ := E p with hz₀
  have hz₀0 : z₀ 0 = 0 := (SurfaceInwardCollar.mem_boundary_iff_extChartAt_zero
    (w := a) hpe).1 hpb
  -- the reading of `N` in `E` and its Seeley extension
  obtain ⟨R, hR, hRs, hRp⟩ := exists_atlasReading_smooth hA hNs hNp he₀ hpk hpe
  have hz₀mem : z₀ ∈ closedBall z₀ R ∩ {z | 0 ≤ (z - z₀) 0} :=
    ⟨mem_closedBall_self hR.le, by simp⟩
  obtain ⟨U₂, hU₂o, hz₀U, hU₂R, B, hBs, hBp, hBA⟩ :=
    exists_posDef_matrix_extension z₀ hR hRs (hRp z₀ hz₀mem)
  -- the open set `O` of the plane where the pushed field lives
  set O := (fun w => Φ w (-τ)) ⁻¹' U₂ with hO
  have hOo : IsOpen O :=
    hU₂o.preimage (hΦ.comp (contDiff_id.prodMk contDiff_const)).continuous
  -- the neighbourhood of `p` where the flow representation holds
  set V₀ := (Nset ∩ (c k).source) ∩ (e₀.source ∩ E ⁻¹' U₂) with hV₀
  have hV₀o : IsOpen V₀ := (hNo.inter (c k).isOpen_source).inter (e₀.isOpen_extend_preimage hU₂o)
  obtain ⟨t, hto, htV⟩ := hemb.isInducing.isOpen_iff.1 hV₀o
  have hIo : IsOpen ((𝓡∂ 2).interior M) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  set W := t ∩ (e₀.source ∩ E ⁻¹' O) ∩ (𝓡∂ 2).interior M with hW
  have hWo : IsOpen W := (hto.inter (e₀.isOpen_extend_preimage hOo)).inter hIo
  have hWi : W ⊆ (𝓡∂ 2).interior M := inter_subset_right
  have hWe : W ⊆ e₀.source := fun y hy => hy.1.2.1
  -- `ψ x = E⁻¹ (Φ (E x) τ)` on `Nset`
  have hψN : ∀ x ∈ Nset, ψ x ∈ e₀.source ∧ E (ψ x) = Φ (E x) τ := by
    intro x hx
    obtain ⟨htg, heq⟩ := hN' x hx τ ⟨hτ.le, le_rfl⟩
    rw [← hFlψ, heq]
    refine ⟨?_, E.right_inv htg⟩
    have := E.map_target htg
    rwa [hE, e₀.extend_source] at this
  have hpV₀ : p ∈ V₀ := ⟨⟨hpN, hpk⟩, hpe, hz₀U⟩
  have hψpW : ψ p ∈ W := by
    obtain ⟨h1, h2⟩ := hψN p hpN
    refine ⟨⟨?_, h1, ?_⟩, hint p⟩
    · have : p ∈ ψ ⁻¹' t := by rw [htV]; exact hpV₀
      exact this
    · show Φ (E (ψ p)) (-τ) ∈ U₂
      rw [h2, flow_inv hΦ0 hΦadd]; exact hz₀U
  -- the local density
  have hF : ∀ y ∈ W, EntrySmoothAt (planePush Φ τ B) univ (E y) ∧
      (planePush Φ τ B (E y)).PosDef := fun y hy =>
    planePush_smooth hΦ hΦ0 hΦadd hτ.le hU₂o hBs hBp hy.1.2.2
  refine ⟨W, hWo, hWi, hψpW, chartLocalDensity hA he₀ hWi hWe hF, ?_⟩
  -- agreement with the pushed density
  intro j q hq
  obtain ⟨⟨hs, hyW, x, hxint, hxy⟩, hq'⟩ := (c j).coordinates_symm_mem_of_mem_openDomain hq
  set y := (c j).coordinates.symm q with hydef
  have hxV : x ∈ V₀ := by
    have : x ∈ ψ ⁻¹' t := by
      show ψ x ∈ t
      rw [hxy]; exact hyW.1.1
    rwa [htV] at this
  obtain ⟨⟨hxN, hxk⟩, hxe, hxU⟩ := hxV
  have hxkc := (c k).source_subset hxk
  obtain ⟨hψxe, hEψx⟩ := hψN x hxN
  have hψxj : ψ x ∈ (c j).source := by rw [hxy]; exact hs
  have hψ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 ψ := hψ.of_le (by simp)
  change chartFieldReading c e₀ (planePush Φ τ B) j q = pushCoeff c ψ N j q
  rw [pushCoeff_eq hA.mem_atlas hψ1 hinj N hxy hxk hxint hψxj]
  -- the plane push at `E (ψ x)`
  have hEx0 : 0 ≤ (E x - z₀) 0 := by
    have h : E x ∈ range (𝓡∂ 2) := ⟨e₀ x, rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at h
    simp only [PiLp.sub_apply, hz₀0, sub_zero]
    exact h
  have hBx : B (E x) = atlasReading c e₀ k N (E x) :=
    hBA (E x) hxU hEx0 (hRp (E x) ⟨ball_subset_closedBall (hU₂R hxU), hEx0⟩).isHermitian
  have hread := atlasReading_eq_of_interior N hxe hxkc hxint (hA.mem_atlas k)
  have hyx : (c j).coordinates.symm q = ψ x := hxy.symm
  unfold chartFieldReading planePush
  rw [← hE, hyx, hEψx, flow_inv hΦ0 hΦadd, hBx, hread]
  -- the chain rule `ψ = E⁻¹ ∘ Φ(·, τ) ∘ E` near `x`
  set w₀ := (c k).coordinates x with hw₀
  set σ := E ∘ (c k).coordinates.symm with hσ
  set Φτ : E2 → E2 := fun q => Φ q τ with hΦτ
  set τj := (c j).coordinates ∘ E.symm with hτj
  have hsx : (c k).coordinates.symm w₀ = x := (c k).chart.extend_left_inv hxkc
  have hσw : σ w₀ = E x := by simp only [hσ, Function.comp_apply, hsx]
  have hev : (c j).coordinates ∘ ψ ∘ (c k).coordinates.symm =ᶠ[𝓝 w₀] τj ∘ Φτ ∘ σ := by
    filter_upwards [((c k).chart.continuousAt_extend_symm hxkc).preimage_mem_nhds
      (by rw [hsx]; exact hNo.mem_nhds hxN)] with w hw
    simp only [Function.comp_apply, hτj, hΦτ, hσ]
    rw [← hFlψ, (hN' _ hw τ ⟨hτ.le, le_rfl⟩).2]
  have hσd : DifferentiableAt ℝ σ w₀ :=
    (SurfacePushIn.contDiffAt_extend_transition (hA.mem_atlas k) he₀ hxkc hxe hxint).differentiableAt
      (by simp)
  have hΦd : DifferentiableAt ℝ Φτ (σ w₀) :=
    ((hΦ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) _
  have hτd : DifferentiableAt ℝ τj (Φτ (σ w₀)) := by
    rw [hσw, show Φτ (E x) = E (ψ x) from hEψx.symm]
    exact (SurfacePushIn.contDiffAt_extend_transition he₀ (hA.mem_atlas j) hψxe
      ((c j).source_subset hψxj) (hint x)).differentiableAt (by simp)
  have hJ : surfaceMapJacobian c ψ k j x = euclideanJacobian (fderiv ℝ τj (Φτ (E x))) *
      euclideanJacobian (fderiv ℝ Φτ (E x)) * euclideanJacobian (fderiv ℝ σ w₀) := by
    unfold surfaceMapJacobian
    rw [hev.fderiv_eq, fderiv_comp w₀ hτd (hΦd.comp w₀ hσd), fderiv_comp w₀ hΦd hσd,
      euclideanJacobian_comp, euclideanJacobian_comp, Function.comp_apply, hσw,
      Matrix.mul_assoc]
  have hdΦ : 0 < (euclideanJacobian (fderiv ℝ Φτ (E x))).det :=
    SurfacePushIn.det_fderiv_flow_pos hΦ hΦ0 hΦadd hτ.le _
  have hpos : 0 < (surfaceMapJacobian c ψ k j x).det := hor k j x hxk hψxj hxint
  rw [← densityPushAbs_eq hpos, ← densityPushAbs_eq hdΦ, hJ, densityPushAbs_mul, densityPushAbs_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.chartLocalDensity
#print axioms PLaplaceGenus.localDensityExtension_of_flow
