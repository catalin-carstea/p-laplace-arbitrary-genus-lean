import SurfacePuncturedDegreeOneTransport
import Proof.LinearizedCriticalWinding
import TauCeti.Analysis.Normed.Module.Ball.Retraction

noncomputable section

open Filter Function Set Metric unitInterval TauCeti
open scoped Topology

namespace PLaplaceGenus

/-- A local change of coordinates carries small positive circles to
loops of degree equal to its derivative sign. This transfers the
winding of any fixed continuous direction on the target punctured disk. -/
theorem exists_centeredChartLoop_degree_transport
    {R S ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρS : ρ ≤ S)
    (F : C({z : ℂ | ‖z‖ ≤ S ∧ z ≠ 0}, Circle))
    (T : ℂ → ℂ) (hT : ContinuousOn T (closedBall (0 : ℂ) R)) (hT₀ : T 0 = 0)
    {D : ℂ →L[ℝ] ℂ} (hD : HasFDerivAt T D 0) (hdet : (complexRealJacobian D).det ≠ 0) :
    ∃ ε > 0, ∀ (r : ℝ), 0 < r → r < ε →
      ∃ (w : C(I, ℂ)), (∀ t, w t = T (r • (circleTurn 1 t : ℂ))) ∧
      ∃ (hw₀ : ∀ t, w t ≠ 0) (hwS : ∀ t, ‖w t‖ ≤ S),
      ∃ (z : Circle) (γ : Path z z), (∀ t : I, γ t = F ⟨w t, hwS t, hw₀ t⟩) ∧
        circleWinding γ = (if 0 < (complexRealJacobian D).det then 1 else -1) *
          circleWinding (puncturedDiskDirectionLoop hρ hρS F) := by
  let G := T ∘ radialRetraction R
  have hG : Continuous G := hT.comp_continuous (lipschitzWith_radialRetraction hR.le).continuous
    (fun z => mapsTo_radialRetraction hR.le (mem_univ z))
  have hFix : G =ᶠ[𝓝 (0 : ℂ)] T := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
    have hz' : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    change T (radialRetraction R z) = T z
    rw [radialRetraction_of_norm_le hz']
  have hG₀ : G 0 = 0 := hFix.eq_of_nhds.trans hT₀
  have hDG : HasFDerivAt G D 0 := hD.congr_of_eventuallyEq hFix
  obtain ⟨ε₁,hε₁,hWind⟩ := exists_linearizedCritical_winding hG hG₀ hDG hdet
  have hS : 0 < S := hρ.trans_le hρS
  obtain ⟨ε₂,hε₂,hSmall⟩ := Metric.eventually_nhds_iff_ball.mp <|
    ((hG.norm.continuousAt) : Tendsto (fun z => ‖G z‖) (𝓝 0) (𝓝 ‖G 0‖)).eventually
      (Iio_mem_nhds (show ‖G 0‖ < S by rw [hG₀,norm_zero]; exact hS))
  refine ⟨min R (min ε₁ ε₂),lt_min hR (lt_min hε₁ hε₂),fun r hr hrε => ?_⟩
  have hrR : r < R := hrε.trans_le (min_le_left ..)
  have hr1 : r < ε₁ := hrε.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hr2 : r < ε₂ := hrε.trans_le ((min_le_right ..).trans (min_le_right ..))
  let w : C(I,ℂ) := ⟨fun t => G (r • (circleTurn 1 t : ℂ)),
    hG.comp ((continuous_subtype_val.comp (circleTurn 1).continuous).const_smul r)⟩
  obtain ⟨hw,hw₀,hwm⟩ := hWind r hr hr1
  have hw₀' : ∀ t, w t ≠ 0 := hw₀
  have hwS (t : I) : ‖w t‖ ≤ S := by
    apply (hSmall _ _).le
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
    exact hr2
  have hwe (t : I) : w t = T (r • (circleTurn 1 t : ℂ)) := by
    have hb : ‖r • (circleTurn 1 t : ℂ)‖ ≤ R := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
      exact hrR.le
    change T (radialRetraction R (r • (circleTurn 1 t : ℂ))) = _
    rw [radialRetraction_of_norm_le hb]
  let q (t : I) : {z : ℂ | ‖z‖ ≤ S ∧ z ≠ 0} := ⟨w t,hwS t,hw₀' t⟩
  have hq : Continuous q := w.continuous.subtype_mk _
  have hq₀ : q 0 = q 1 := Subtype.ext hw
  let γ : Path (F (q 0)) (F (q 0)) :=
    ⟨⟨fun t => F (q t),F.continuous.comp hq⟩,rfl,(congrArg F hq₀).symm⟩
  refine ⟨w,hwe,hw₀',hwS,_,γ,fun _ => rfl,?_⟩
  exact puncturedDiskDirectionLoop_transport_of_degree_one hρ hρS F w hw hw₀' hwS
    (by split <;> simp) hwm γ (fun _ => rfl)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_centeredChartLoop_degree_transport
