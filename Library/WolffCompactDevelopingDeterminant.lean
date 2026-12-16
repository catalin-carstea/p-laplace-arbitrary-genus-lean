import WolffModulatedDeterminantRatio
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
set_option maxHeartbeats 1600000

open Set Filter Function TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- An ambient local inverse of the unmodulated developing map gives
globally smooth slow reads near a compact Euclidean coordinate ball. -/
private theorem exists_localSlowRead
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (b θ : ℝ × M → ℝ)
    (hb : ContMDiff ((IR).prod I) IR ∞ b) (hθ : ContMDiff ((IR).prod I) IR ∞ θ)
    (x : M) (hInt : I.IsInteriorPoint x) (hImm : Injective (mfderiv I IE κ x)) :
    ∃ (W : Set M) (K : Set E) (B Θ : ℝ × E → ℝ),
      IsOpen W ∧ x ∈ W ∧ IsCompact K ∧ MapsTo κ W K ∧
      ContDiff ℝ (⊤ : ℕ∞) B ∧ ContDiff ℝ (⊤ : ℕ∞) Θ ∧
      ∀ y ∈ W, ∀ h, b (h,y) = B (h,κ y) ∧ θ (h,y) = Θ (h,κ y) := by
  have hLoc := isLocalDiffeomorphAt_of_injective_mfderiv
    hκ.contMDiffOn isOpen_univ (mem_univ x) hInt (by simp) hImm rfl
  let g := hLoc.localInverse
  obtain ⟨r,hr,hrg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (g.open_source.mem_nhds hLoc.localInverse_mem_source)
  let χ : ContDiffBump (κ x) := ⟨r/2,r,by positivity,by linarith⟩
  let W := κ ⁻¹' Metric.ball (κ x) (r/2) ∩ g.target
  have hW : IsOpen W := (Metric.isOpen_ball.preimage hκ.continuous).inter g.open_target
  let extend (f : ℝ × M → ℝ) (z : ℝ × E) := χ z.2 * f (z.1,g z.2)
  have hExt (f : ℝ × M → ℝ) (hf : ContMDiff ((IR).prod I) IR ∞ f) :
      ContDiff ℝ (⊤ : ℕ∞) (extend f) := by
    let Ω : Set (ℝ × E) := univ ×ˢ g.source
    have hΩ : IsOpen Ω := isOpen_univ.prod g.open_source
    have hg : ContMDiffOn ((IR).prod IE) I ∞ (g ∘ Prod.snd) Ω :=
      hLoc.contMDiffOn_localInverse.comp contMDiff_snd.contMDiffOn fun _ hz => hz.2
    have hArg : ContMDiffOn ((IR).prod IE) ((IR).prod I) ∞
        (fun z : ℝ × E => (z.1,g z.2)) Ω :=
      contMDiff_fst.contMDiffOn.prodMk hg
    have hR : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × E => f (z.1,g z.2)) Ω :=
      (contMDiffOn_prod_modelWithCornersSelf_iff.mp (hf.comp_contMDiffOn hArg)).contDiffOn
    have hIn : ContDiffOn ℝ (⊤ : ℕ∞) (extend f) Ω :=
      (χ.contDiff.comp contDiff_snd).contDiffOn.mul hR
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Ω
    · exact hIn.contDiffAt (hΩ.mem_nhds hz)
    · have hOut : z.2 ∉ tsupport (χ : E → ℝ) := by
        rw [χ.tsupport_eq]
        exact fun hw => hz ⟨mem_univ _,hrg hw⟩
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [((isClosed_tsupport (χ : E → ℝ)).isOpen_compl.preimage continuous_snd).mem_nhds hOut] with y hy
      change y.2 ∉ tsupport (χ : E → ℝ) at hy
      simp only [extend,image_eq_zero_of_notMem_tsupport hy,zero_mul]
  have hxB : x ∈ κ ⁻¹' Metric.ball (κ x) (r / 2) := by
    change κ x ∈ Metric.ball (κ x) (r / 2)
    exact Metric.mem_ball_self (by positivity)
  refine ⟨W,Metric.closedBall (κ x) (r/2),extend b,extend θ,hW,
    ⟨hxB,hLoc.localInverse_mem_target⟩,
    isCompact_closedBall _ _,fun _ hy => Metric.ball_subset_closedBall hy.1,hExt b hb,hExt θ hθ,?_⟩
  intro y hy h
  have hχ : χ (κ y) = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.1)
  dsimp only [extend]
  rw [hχ,hLoc.localInverse_left_inv hy.2,one_mul,one_mul]
  exact ⟨rfl,rfl⟩

/-- Uniform positive determinant factors come from local ambient κ inverses
on a finite cover of the compact carrier. The fixed integration charts
may use any smooth coordinates, with no global injectivity of κ there. -/
theorem exists_uniform_globalModulatedDeveloping_local_ratio
    {p : ℝ} (hp : 1 < p)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (b θ : ℝ × M → ℝ)
    (hb : ContMDiff ((IR).prod I) IR ∞ b) (hθ : ContMDiff ((IR).prod I) IR ∞ θ)
    {S : Set M} (hS : IsCompact S) (hInt : ∀ x ∈ S, I.IsInteriorPoint x)
    (hImm : ∀ x ∈ S, Injective (mfderiv I IE κ x)) :
    ∃ ε d D : ℝ, 0 < ε ∧ 0 < d ∧ 0 < D ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ S, ∃ F : E → E,
        (globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h)) =ᶠ[𝓝 x] F ∘ κ ∧
        DifferentiableAt ℝ F (κ x) ∧ d ≤ (fderiv ℝ F (κ x)).det ∧
        (fderiv ℝ F (κ x)).det ≤ D := by
  classical
  by_cases hs : S.Nonempty
  · choose W K B Θ hW hc hK hMap hB hΘ hRead using fun x : S =>
      exists_localSlowRead κ hκ b θ hb hθ x (hInt x x.property) (hImm x x.property)
    obtain ⟨t,ht⟩ := hS.elim_finite_subcover W hW (fun x hx =>
      mem_iUnion.mpr ⟨⟨x,hx⟩,hc ⟨x,hx⟩⟩)
    have ht' (x : M) (hx : x ∈ S) : ∃ i ∈ t, x ∈ W i := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
      obtain ⟨hit, hiW⟩ := mem_iUnion.mp hi
      exact ⟨i,hit,hiW⟩
    have htNon : t.Nonempty := by
      obtain ⟨x,hx⟩ := hs
      obtain ⟨i,hi,_⟩ := ht' x hx
      exact ⟨i,hi⟩
    choose ε d D hε hd hD hJ using fun i : S =>
      exists_uniform_parametricAdaptation_det hp (B i) (Θ i) (hB i) (hΘ i) (hK i)
    refine ⟨t.inf' htNon ε,t.inf' htNon d,t.sup' htNon D,
      by rw [Finset.lt_inf'_iff]; exact fun i _ => hε i,
      by rw [Finset.lt_inf'_iff]; exact fun i _ => hd i, ?_, ?_⟩
    · obtain ⟨i,hi⟩ := htNon
      exact (hD i).trans_le (Finset.le_sup' D hi)
    · intro h hh x hx
      obtain ⟨i,hi,hxi⟩ := ht' x hx
      refine ⟨euclideanModulatedAdaptation hp h ((B i).curry h) ((Θ i).curry h),?_,?_⟩
      · filter_upwards [(hW i).mem_nhds hxi] with y hy
        obtain ⟨hb',hθ'⟩ := hRead i y hy h
        simp only [globalModulatedDeveloping,euclideanModulatedAdaptation,Function.comp_apply,Function.curry,
          hb',hθ']
      · obtain ⟨hDiff,hlo,hup⟩ := hJ i h ⟨hh.1,hh.2.trans (Finset.inf'_le ε hi)⟩
          (κ x) (hMap i hxi)
        exact ⟨hDiff,(Finset.inf'_le d hi).trans hlo,hup.trans (Finset.le_sup' D hi)⟩
  · exact ⟨1,1,1,zero_lt_one,zero_lt_one,zero_lt_one,fun _ _ x hx => (hs ⟨x,hx⟩).elim⟩

/-- Passing the same relative factor through an arbitrary fixed reference
coordinate read takes only the local chain rule at the reference point. -/
theorem chart_det_mul_of_developing_local_ratio
    {M' : Type*} [TopologicalSpace M'] (κ Φ : M' → E) (c : E → M') (q : E)
    (hc : ContinuousAt c q) (hκ : DifferentiableAt ℝ (κ ∘ c) q)
    (F : E → E) (hF : DifferentiableAt ℝ F (κ (c q)))
    (he : Φ =ᶠ[𝓝 (c q)] F ∘ κ) :
    (Φ ∘ c) =ᶠ[𝓝 q] F ∘ κ ∘ c ∧
      (fderiv ℝ (Φ ∘ c) q).det =
        (fderiv ℝ F (κ (c q))).det * (fderiv ℝ (κ ∘ c) q).det := by
  have he' : Φ ∘ c =ᶠ[𝓝 q] F ∘ (κ ∘ c) := he.comp_tendsto hc
  refine ⟨he',?_⟩
  rw [he'.fderiv_eq,fderiv_comp q hF hκ,ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp,LinearMap.det_comp]
  rfl

/-- A single wavelength budget gives orientation and determinant-ratio
bounds on every fixed reference chart observation of the compact carrier. -/
theorem exists_uniform_globalModulatedDeveloping_chart_ratio
    {p : ℝ} (hp : 1 < p)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (b θ : ℝ × M → ℝ)
    (hb : ContMDiff ((IR).prod I) IR ∞ b) (hθ : ContMDiff ((IR).prod I) IR ∞ θ)
    {S : Set M} (hS : IsCompact S) (hInt : ∀ x ∈ S, I.IsInteriorPoint x)
    (hImm : ∀ x ∈ S, Injective (mfderiv I IE κ x)) :
    ∃ ε d D : ℝ, 0 < ε ∧ 0 < d ∧ 0 < D ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ (c : E → M) (q : E), c q ∈ S →
        ContinuousAt c q → DifferentiableAt ℝ (κ ∘ c) q →
        0 < (fderiv ℝ (κ ∘ c) q).det →
        let Φ := globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h)
        (∃ F : E → E, (Φ ∘ c) =ᶠ[𝓝 q] F ∘ κ ∘ c ∧
          DifferentiableAt ℝ F (κ (c q)) ∧
          d ≤ |(fderiv ℝ F (κ (c q))).det| ∧ |(fderiv ℝ F (κ (c q))).det| ≤ D) ∧
        0 < (euclideanJacobian (fderiv ℝ (Φ ∘ c) q)).det := by
  obtain ⟨ε,d,D,hε,hd,hD,hMain⟩ :=
    exists_uniform_globalModulatedDeveloping_local_ratio hp κ hκ b θ hb hθ hS hInt hImm
  refine ⟨ε,d,D,hε,hd,hD,fun h hh c q hq hc hDiff hPos => ?_⟩
  dsimp only
  obtain ⟨F,he,hF,hlo,hup⟩ := hMain h hh (c q) hq
  obtain ⟨he',hDet⟩ := chart_det_mul_of_developing_local_ratio κ _ c q hc hDiff F hF he
  have hFpos := hd.trans_le hlo
  refine ⟨⟨F,he',hF,?_⟩,?_⟩
  · rw [abs_of_pos hFpos]
    exact ⟨hlo,hup⟩
  · rw [euclideanJacobian, LinearMap.det_toMatrix]
    change 0 < (fderiv ℝ (globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h) ∘ c) q).det
    rw [hDet]
    exact mul_pos hFpos hPos

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_globalModulatedDeveloping_local_ratio
#print axioms PLaplaceGenus.Wolff.chart_det_mul_of_developing_local_ratio
#print axioms PLaplaceGenus.Wolff.exists_uniform_globalModulatedDeveloping_chart_ratio
