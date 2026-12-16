import PlanarFiniteDifferentiatedEquation
import TauCeti.Analysis.PDE.EnergyForm.Restriction

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 155000

open Filter Set TopologicalSpace MeasureTheory Matrix InnerProductSpace LineDeriv
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem planar_weak_equation_testFunction_iff
    {Ω : Opens E} {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hΩ : IsCompact (closure (Ω : Set E)))
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) (closure (Ω : Set E)))
    (u : W1p volume Ω 2) (F : Lp ℝ 2 (volume.restrict Ω)) :
    (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • F x) ↔
    (∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u v.val =
      ∫ x in Ω, F x * W1p.value v.val x) := by
  have hac : ContinuousOn a (closure (Ω : Set E)) := by
    exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ha i j
  have hcoeff := memLp_energyIntegrand_of_continuousOn (mu := volume) (b := 0) (c := 0)
    hΩ hac continuousOn_const continuousOn_const
  rw [forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff F u]
  constructor <;> intro h φ <;> specialize h φ
  · rw [← setIntegral_smul_eq_integral_smul φ] at h
    simpa only [smul_eq_mul, mul_comm] using h
  · rw [← setIntegral_smul_eq_integral_smul φ]
    simpa only [smul_eq_mul, mul_comm] using h

theorem planar_weak_equation_testFunction_restrict
    {Ω V : Opens E} (hV : V ≤ Ω) {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hΩ : IsCompact (closure (Ω : Set E)))
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) (closure (Ω : Set E)))
    (u : W1p volume Ω 2) (m : ℕ) (F : Wkp volume Ω 2 m)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value m F x)
    (φ : 𝓓(V, ℝ)) :
    energyFormH1 a 0 0 (W1p.restrictL hV u) (W1p.ofTestFunctionₗ volume V 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value m (Wkp.restrictL hV m F) x := by
  have hcl : closure (V : Set E) ⊆ closure (Ω : Set E) := closure_mono hV
  have hc : IsCompact (closure (V : Set E)) := hΩ.of_isClosed_subset isClosed_closure hcl
  have h := fun v => energyFormH1_restrictL_eq_setIntegral hV
    ((planar_weak_equation_testFunction_iff hΩ ha u (Wkp.value m F)).1 hu) v
  have h' (v : W1p0 volume V 2) : energyFormH1 a 0 0 (W1p.restrictL hV u) v.val =
      ∫ x in V, Wkp.value m (Wkp.restrictL hV m F) x * W1p.value v.val x := by
    rw [h v]
    apply integral_congr_ae
    filter_upwards [Wkp.value_restrictL_ae hV m F] with x hx
    rw [hx]
  exact (planar_weak_equation_testFunction_iff hc (fun i j => (ha i j).mono hcl)
    (W1p.restrictL hV u) (Wkp.value m (Wkp.restrictL hV m F))).2 h' φ

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_weak_equation_testFunction_iff
#print axioms PLaplaceGenus.planar_weak_equation_testFunction_restrict
