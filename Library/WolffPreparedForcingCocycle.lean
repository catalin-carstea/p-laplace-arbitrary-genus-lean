import WolffAmbientApproximateProfile
import WolffGlobalModulatedDeveloping
import WolffModulatedPhysicalRead
import WolffDevelopingScalarAtlas
import Proof.WolffParametricAdaptedJacobian

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace
open scoped ContDiff Topology Gradient BigOperators Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Fast-evaluated developed residuals depend only on the physical scalar
and conductivity germs and the single smooth flux extension. -/
theorem jointProfileResidual_fast_eq_of_developedGerms
    (p : ℝ) {h : ℝ} (hh : 0 < h) (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (V W : ℝ × (E × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (Γ Λ : E → ℝ) {q : E} (hΓ : DifferentiableAt ℝ Γ q) (hΛ : DifferentiableAt ℝ Λ q)
    (hΓpos : 0 < Γ q) (hγ : Γ =ᶠ[𝓝 q] Λ)
    (hu : wolffDevelopedProfileFunction h V =ᶠ[𝓝 q] wolffDevelopedProfileFunction h W) :
    jointProfileResidual p J (wolffDevelopedLogConductivity Γ) wolffDevelopedProfileDirection V
      (h,wolffDevelopedFastGraph h q) =
    jointProfileResidual p J (wolffDevelopedLogConductivity Λ) wolffDevelopedProfileDirection W
      (h,wolffDevelopedFastGraph h q) := by
  have hZ : (fun y => wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h y)) =ᶠ[𝓝 q]
      fun y => wolffDevelopedProfileCovector h W (wolffDevelopedFastGraph h y) := by
    filter_upwards [hu.gradient] with y hy
    rw [wolffDevelopedProfile_gradient hh V hV, wolffDevelopedProfile_gradient hh W hW] at hy
    exact smul_right_injective E (mul_ne_zero (inv_ne_zero hh.ne') (Real.exp_pos _).ne') hy
  let flux (K : E → ℝ) (U : ℝ × (E × ℝ) → ℝ) (y : E) :=
    (h ^ (1-p) * Real.exp ((p-1)*y 0/h)) •
      (K y • J (wolffDevelopedProfileCovector h U (wolffDevelopedFastGraph h y)))
  have hFlux : flux Γ V =ᶠ[𝓝 q] flux Λ W := by
    filter_upwards [hZ,hγ] with y hZy hγy
    simp only [flux,hZy,hγy]
  have hD : coordinateDivergence (flux Γ V) q = coordinateDivergence (flux Λ W) q := by
    simp only [coordinateDivergence_eq_sum]
    apply Finset.sum_congr rfl
    intro k _
    have he : (fun y => flux Γ V y k) =ᶠ[𝓝 q] (fun y => flux Λ W y k) :=
      hFlux.mono (fun _ he => congrArg (fun z : E => z k) he)
    rw [he.fderiv_eq]
  have hΛpos : 0 < Λ q := hγ.eq_of_nhds ▸ hΓpos
  have hVread := wolffDevelopedProfile_divergence_eq_jointResidual p hh J hJ V hV Γ q hΓ hΓpos
  have hWread := wolffDevelopedProfile_divergence_eq_jointResidual p hh J hJ W hW Λ q hΛ hΛpos
  change coordinateDivergence (flux Γ V) q = _ at hVread
  change coordinateDivergence (flux Λ W) q = _ at hWread
  rw [hVread,hWread,← hγ.eq_of_nhds] at hD
  exact mul_left_cancel₀ (show Γ q * h ^ (-p) * Real.exp ((p-1)*q 0/h) ≠ 0 by positivity) hD

variable {M ι : Type*} [TopologicalSpace M]

/-- Pull back a germ by a true inverse branch, using the local developing
coordinate as the common variable on overlaps. -/
private theorem developed_germ_of_common_read
    (κ : M → E) (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    {q : E} (hq : q ∈ e.target) {Y : Type*} {g : M → Y} {v : E → Y}
    (hv : g =ᶠ[𝓝 (e.symm q)] v ∘ κ) :
    g ∘ e.symm =ᶠ[𝓝 q] v := by
  have hCont := e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hq)
  filter_upwards [hv.comp_tendsto hCont,e.open_target.mem_nhds hq] with y hy hyT
  have hyκ : κ (e.symm y) = y := (he (e.map_target hyT)).symm.trans (e.right_inv hyT)
  exact hy.trans (congrArg v hyκ)

/-- Actual original developing inverses that meet at one surface point
coincide as germs at the common planar coordinate. -/
private theorem developingInverse_eq_germ
    (κ : M → E) (e f : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (hf : EqOn f κ f.source)
    {q : E} (hq : q ∈ e.target) (hF : q ∈ f.target) (hx : e.symm q = f.symm q) :
    (e.symm : E → M) =ᶠ[𝓝 q] f.symm := by
  have hCont := e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hq)
  have hxF : e.symm q ∈ f.source := by
    rw [hx]
    exact f.map_target hF
  have hNear : ∀ᶠ y in 𝓝 q, e.symm y ∈ f.source :=
    hCont.eventually (f.open_source.mem_nhds hxF)
  filter_upwards [hNear,e.open_target.mem_nhds hq] with y hy hyT
  have hcoord : f (e.symm y) = y := by
    rw [hf hy, ← he (e.map_target hyT),e.right_inv hyT]
  exact (f.left_inv hy).symm.trans (congrArg (f.symm : E → M) hcoord)

/-- The exact normalized forcing on the adapted atlas satisfies the
physical overlap cocycle. Both differentiated reads come from the same
global scalar; the exponential and determinant use the same developed
and adapted coordinates, respectively. -/
theorem wolffAdaptedPzeroRead_agrees_of_developedGerms_comp
    {X : Type*} [MeasurableSpace X] {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    {μ : Measure X} {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω) (r : X → M)
    (κ Φ : M → E) (u γ : M → ℝ) (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (b θ : ι → ℝ × E → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (V : ι → ℝ × (ℝ × (E × ℝ)) → ℝ) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (Γ : ι → E → ℝ) (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hΓpos : ∀ i q, 0 < Γ i q)
    (β : ι → E → E) (P : ι → E → Mat₂)
    (hTarget : ∀ i, MapsTo (β i) (Ω i) (e i).target)
    (hRead : ∀ i, EqOn (r ∘ A.read i) ((e i).symm ∘ β i) (Ω i))
    (hU : ∀ i X, X ∈ Ω i → u =ᶠ[𝓝 (r (A.read i X))]
      wolffDevelopedProfileFunction h ((V i).curry h) ∘ κ)
    (hΦ : ∀ i X, X ∈ Ω i → Φ =ᶠ[𝓝 (r (A.read i X))]
      euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h) ∘ κ)
    (hγ : ∀ i X, X ∈ Ω i → Γ i =ᶠ[𝓝 (β i X)] γ ∘ (e i).symm)
    (hP : ∀ i X, X ∈ Ω i → P i X =
      parametricAdaptedJacobian hp (b i) (θ i) (h,β i X,(β i X) 1/h)) :
    ∀ i j, wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((V i).curry h) (Γ i) (β i) (P i)
      =ᵐ[(volume : Measure E).restrict (A.overlap i j)]
      wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((V j).curry h) (Γ j) (β j) (P j) := by
  intro i j
  filter_upwards [A.read_eq_overlap i j,ae_restrict_mem (A.overlap i j).isOpen.measurableSet]
    with X hOverlap hX
  have hEq := congrArg r hOverlap
  have hi := A.overlap_le_left i j hX
  have hj := A.overlap_le_right i j hX
  let q := β i X
  have hiT : q ∈ (e i).target := hTarget i hi
  have hjT := hTarget j hj
  have hiR : r (A.read i X) = (e i).symm q := hRead i hi
  have hjR : r (A.read j X) = (e j).symm (β j X) := hRead j hj
  have hSamePoint : (e i).symm q = (e j).symm (β j X) := hiR.symm.trans (hEq.trans hjR)
  have hiκ : κ ((e i).symm q) = q := (he i ((e i).map_target hiT)).symm.trans ((e i).right_inv hiT)
  have hjκ : κ ((e j).symm (β j X)) = β j X :=
    (he j ((e j).map_target hjT)).symm.trans ((e j).right_inv hjT)
  have hq : β j X = q := hjκ.symm.trans ((congrArg κ hSamePoint).symm.trans hiκ)
  have hjT' : q ∈ (e j).target := hq ▸ hjT
  have hjR' : r (A.read j X) = (e j).symm q := hjR.trans (congrArg ((e j).symm : E → M) hq)
  have hf : ((e i).symm : E → M) =ᶠ[𝓝 q] (e j).symm :=
    developingInverse_eq_germ κ (e i) (e j) (he i) (he j) hiT hjT' (hiR.symm.trans (hEq.trans hjR'))
  have hΓg : Γ i =ᶠ[𝓝 q] Γ j := by
    have hjγ := hγ j X hj
    rw [hq] at hjγ
    have hγf : γ ∘ (e i).symm =ᶠ[𝓝 q] γ ∘ (e j).symm :=
      hf.mono (fun _ hz => congrArg γ hz)
    exact (hγ i X hi).trans (hγf.trans hjγ.symm)
  have hiU := hU i X hi
  have hjU := hU j X hj
  rw [hiR] at hiU
  rw [← hEq,hiR] at hjU
  have hUg := (developed_germ_of_common_read κ (e i) (he i) hiT hiU).symm.trans
    (developed_germ_of_common_read κ (e i) (he i) hiT hjU)
  have hiF := hΦ i X hi
  have hjF := hΦ j X hj
  rw [hiR] at hiF
  rw [← hEq,hiR] at hjF
  have hFg := (developed_germ_of_common_read κ (e i) (he i) hiT hiF).symm.trans
    (developed_germ_of_common_read κ (e i) (he i) hiT hjF)
  have hFDi := (hasFDerivAt_parametricAdaptedJacobian hp hh.ne' (b i) (θ i) (hb i) (hθ i) q).fderiv
  have hFDj := (hasFDerivAt_parametricAdaptedJacobian hp hh.ne' (b j) (θ j) (hb j) (hθ j) q).fderiv
  have hPi : P i X = euclideanJacobian
      (fderiv ℝ (euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h)) q) := by
    rw [hFDi,euclideanJacobian_matrixOperator]
    exact hP i X hi
  have hPj : P j X = euclideanJacobian
      (fderiv ℝ (euclideanModulatedAdaptation hp h ((b j).curry h) ((θ j).curry h)) q) := by
    rw [hFDj,euclideanJacobian_matrixOperator]
    rw [hP j X hj,hq]
  have hPij : P i X = P j X :=
    hPi.trans ((congrArg euclideanJacobian hFg.fderiv_eq).trans hPj.symm)
  have hVh (k : ι) : ContDiff ℝ ∞ ((V k).curry h) :=
    (hV k).comp (contDiff_const.prodMk contDiff_id)
  have hRes := jointProfileResidual_fast_eq_of_developedGerms p hh J hJ
    ((V i).curry h) ((V j).curry h) (hVh i) (hVh j) (Γ i) (Γ j)
    ((hΓ i).differentiable (by simp) q) ((hΓ j).differentiable (by simp) q) (hΓpos i q) hΓg hUg
  unfold wolffAdaptedPzeroRead
  change Real.exp ((p-1)*(q 0-X 0)/h) / (_ * (P i X).det) *
    jointProfileResidual p J (wolffDevelopedLogConductivity (Γ i)) wolffDevelopedProfileDirection
      ((V i).curry h) (h,wolffDevelopedFastGraph h q) = _
  rw [hq,hPij,hRes]

/-- The exact normalized forcing on the adapted atlas satisfies the
physical overlap cocycle. Both differentiated reads come from the same
global scalar; the exponential and determinant use the same developed
and adapted coordinates, respectively. -/
theorem wolffAdaptedPzeroRead_agrees_of_developedGerms
    [MeasurableSpace M] {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    {μ : Measure M} {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω)
    (κ Φ : M → E) (u γ : M → ℝ) (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (b θ : ι → ℝ × E → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (V : ι → ℝ × (ℝ × (E × ℝ)) → ℝ) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (Γ : ι → E → ℝ) (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hΓpos : ∀ i q, 0 < Γ i q)
    (β : ι → E → E) (P : ι → E → Mat₂)
    (hTarget : ∀ i, MapsTo (β i) (Ω i) (e i).target)
    (hRead : ∀ i, EqOn (A.read i) ((e i).symm ∘ β i) (Ω i))
    (hU : ∀ i X, X ∈ Ω i → u =ᶠ[𝓝 (A.read i X)]
      wolffDevelopedProfileFunction h ((V i).curry h) ∘ κ)
    (hΦ : ∀ i X, X ∈ Ω i → Φ =ᶠ[𝓝 (A.read i X)]
      euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h) ∘ κ)
    (hγ : ∀ i X, X ∈ Ω i → Γ i =ᶠ[𝓝 (β i X)] γ ∘ (e i).symm)
    (hP : ∀ i X, X ∈ Ω i → P i X =
      parametricAdaptedJacobian hp (b i) (θ i) (h,β i X,(β i X) 1/h)) :
    ∀ i j, wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((V i).curry h) (Γ i) (β i) (P i)
      =ᵐ[(volume : Measure E).restrict (A.overlap i j)]
      wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((V j).curry h) (Γ j) (β j) (P j) :=
  wolffAdaptedPzeroRead_agrees_of_developedGerms_comp hp hh A id
    κ Φ u γ J hJ e he b θ hb hθ V hV Γ hΓ hΓpos β P hTarget hRead hU hΦ hγ hP

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.jointProfileResidual_fast_eq_of_developedGerms
#print axioms PLaplaceGenus.Wolff.wolffAdaptedPzeroRead_agrees_of_developedGerms

#print axioms PLaplaceGenus.Wolff.wolffAdaptedPzeroRead_agrees_of_developedGerms_comp
