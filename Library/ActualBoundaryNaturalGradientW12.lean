import NormalNaturalGradientPointwise
import NormalNaturalGradientRemoval

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ContDiff ENNReal Gradient Distributions Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 5500000 in
/-- The tangential energy estimate and the interior (C^1/C^3) representative
of the same weak solution give a full square-integrable weak natural-gradient
differential on the boundary patch. The coefficient bounds come from a compact
set allowed to meet the face. -/
theorem exists_boundary_weakFDerivOn_naturalGradient_of_tangential
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {U W : Opens E} [IsFiniteMeasure ((Vol).restrict (U : Set E))]
    {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty) (hUK : (U : Set E) ⊆ K) (hKW : K ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    (u : W1p Vol U (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {v : E → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (hgrad : (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (U : Set E)] ∇ v)
    (hv₃ : ContDiffOn ℝ 3 v ((U : Set E) ∩ {x | ∇ v x ≠ 0}))
    {T : E → E}
    (hT : HasWeakLineDerivOn Vol U (radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u) T (e 1))
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u) 2
      ((Vol).restrict (U : Set E)))
    (hTLp : MemLp T 2 ((Vol).restrict (U : Set E))) :
    let N := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u
    ∃ D : E → E →L[ℝ] E, HasWeakFDerivOn Vol U N D ∧
      MemLp N 2 ((Vol).restrict (U : Set E)) ∧ MemLp D 2 ((Vol).restrict (U : Set E)) := by
  intro N
  let s := (p - 2) / 2
  have hs : 0 ≤ s := by dsimp [s]; linarith
  let N' := radialGradientPower s ∘ (∇ v)
  have hNN' : N =ᵐ[(Vol).restrict (U : Set E)] N' :=
    hgrad.mono fun x hx => congrArg (radialGradientPower s) hx
  have hG : ContinuousOn (∇ v) U := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hv.continuousOn_fderiv_of_isOpen U.isOpen le_rfl)
  let S : Opens E := ⟨(U : Set E) ∩ {x | ∇ v x ≠ 0},
    hG.isOpen_inter_preimage U.isOpen isOpen_compl_singleton⟩
  have hSU : S ≤ U := inter_subset_left
  have hNcont : ContinuousOn N' U := (continuous_radialGradientPower (by linarith : -1 < s)).comp_continuousOn hG
  have hNC (x : E) (hx : x ∈ U) (hn : N' x ≠ 0) : ContDiffAt ℝ 1 N' x := by
    have hxS : x ∈ S := ⟨hx, fun h => hn (by simp [N', h, radialGradientPower])⟩
    have hgrad₁ := (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hv₃.fderiv_of_isOpen S.isOpen (m := 1) (by norm_num))
    exact ((contDiff_one_radialGradientPower hs).comp_contDiffOn hgrad₁).contDiffAt
      (S.isOpen.mem_nhds hxS)
  have hweakS (φ : 𝓓(S, ℝ)) : (∫ x in (S : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ v x))))) = 0 := by
    let ψ : 𝓓(U, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hSU⟩
    let F := fun x => fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x))))
    have hF (x : E) (hx : x ∉ (S : Set E)) : F x = 0 := by
      unfold F
      rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
    have h := hweak ψ
    change (∫ x in (U : Set E), F x) = 0 at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun hh => hx (hSU hh)))] at h
    refine (integral_congr_ae ?_).trans ((setIntegral_eq_integral_of_forall_compl_eq_zero hF).trans h)
    filter_upwards [hgrad.filter_mono (ae_mono (Measure.restrict_mono_set Vol hSU))] with x hx
    unfold F
    rw [hx]
  have hv₂ : ContDiffOn ℝ 2 v S := hv₃.of_le (by norm_num)
  obtain ⟨C, B, hC, hB, hbound⟩ := exists_normal_naturalGradient_bound_of_weighted_weakFlux
    hp hK hKn (fun _ hx => hUK (hSU hx)) hKW hA hpos hv₂ (fun _ hx => hx.2) hweakS
  obtain ⟨D, hD, hDLp⟩ := exists_hasWeakFDerivOn_memLp_of_normal_derivative_bound
    hNcont hNC (hN.ae_eq hNN') (hT.congr_ae hNN') hTLp hC hB
    (fun x hx hn => hbound x ⟨hx, fun h => hn (by simp [N', h, radialGradientPower])⟩)
  exact ⟨D, hD.congr_ae hNN'.symm, hN, hDLp⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundary_weakFDerivOn_naturalGradient_of_tangential
