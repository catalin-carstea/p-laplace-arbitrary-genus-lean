import WeakNaturalTraceShearChain
import NaturalTraceGraphDerivativeBound
import TauCeti.Analysis.Sobolev.W1p.LevelSet

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff Topology InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The global a.e. shear differential, with a zero choice for both
coefficients at the singular target value. The weak first derivative
vanishes a.e. on that level by Sobolev locality. -/
theorem ae_weakFDeriv_naturalTraceGraph_comp
    {s : ℝ} (hs : 0 ≤ s) {Ω : Opens E} {B N : E → ℝ}
    {DB DN D : E → E →L[ℝ] ℝ}
    (hB : ContinuousOn B Ω) (hN : ContinuousOn N Ω)
    (hDB : HasWeakFDerivOn μ Ω B DB) (hDN : HasWeakFDerivOn μ Ω N DN)
    (hDB₂ : MemLp DB 2 (μ.restrict (Ω : Set E))) (hDN₂ : MemLp DN 2 (μ.restrict (Ω : Set E)))
    (hD : HasWeakFDerivOn μ Ω (fun x => naturalTraceGraph hs (B x) (N x)) D)
    (hG₂ : MemLp (fun x => naturalTraceGraph hs (B x) (N x)) 2 (μ.restrict (Ω : Set E)))
    (hD₂ : MemLp D 2 (μ.restrict (Ω : Set E))) :
    let G := fun q : ℝ × ℝ => naturalTraceGraph hs q.1 q.2
    let P := fun x => if (B x, N x) = 0 then 0 else fderiv ℝ G (B x, N x)
    ∀ᵐ x ∂μ.restrict (Ω : Set E),
      D x = (P x (1, 0)) • DB x + (P x (0, 1)) • DN x := by
  intro G P
  let T := fun x => (DB x).prod (DN x)
  have hT₂ : MemLp T 2 (μ.restrict (Ω : Set E)) := by
    let p₀ : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
    let p₁ : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
    let j₀ := ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ) p₀
    let j₁ := ContinuousLinearMap.compL ℝ E ℝ (ℝ × ℝ) p₁
    have hsum := (j₀.comp_memLp' hDB₂).add (j₁.comp_memLp' hDN₂)
    convert hsum using 1
    funext x
    apply ContinuousLinearMap.ext
    intro v
    change (DB x v, DN x v) = (DB x v, 0) + (0, DN x v)
    simp
  have hChain := ae_weakFDeriv_naturalTraceGraph_comp_of_ne_zero hs (hB.prodMk hN)
    (hDB.prodMk hDN) hT₂ hD
  obtain ⟨w, hw, hwD⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hG₂ hD₂ hD
  have hZero := W1p.gradient_ae_eq_zero_on_level_set (by simp : (2 : ℝ≥0∞) ≠ ⊤) w (0 : ℝ)
  filter_upwards [hChain, hw, hwD, hZero] with x hx hxv hxd hx0
  by_cases h : (B x, N x) = 0
  · have hp : P x = 0 := ite_eq_left h
    have hb : B x = 0 := congrArg Prod.fst h
    have hn : N x = 0 := congrArg Prod.snd h
    have hg : naturalTraceGraph hs (B x) (N x) = 0 := by
      rw [hb, hn]
      simpa [naturalTraceNormal, naturalTraceTangent] using naturalTraceGraph_read hs 0 0
    have hz := hx0 (hxv.trans hg)
    rw [hz, ← map_zero (InnerProductSpace.toDual ℝ E).symm] at hxd
    have hDx := ((InnerProductSpace.toDual ℝ E).symm.injective hxd).symm
    simp [hp, hDx]
  · have hp : P x = fderiv ℝ G (B x, N x) := ite_eq_right h
    rw [hx h, ← hp]
    apply ContinuousLinearMap.ext
    intro v
    change P x (DB x v, DN x v) = P x (1, 0) * DB x v + P x (0, 1) * DN x v
    rw [show (DB x v, DN x v) = DB x v • ((1 : ℝ), (0 : ℝ)) + DN x v • ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_weakFDeriv_naturalTraceGraph_comp
