import FlatEllipticHalfBallOperator
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

noncomputable section

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped NNReal ENNReal ContDiff Topology BigOperators BoundedContinuousFunction

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] D
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

local instance : NormedAddCommGroup H := ContinuousLinearMap.toNormedAddCommGroup
local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup
local instance : NormedSpace ℝ H := ContinuousLinearMap.toNormedSpace

private def planarFirstRead (g : Fin 2 → E → ℝ) (x : E) : D :=
  ∑ i, g i x • flatCoordinateL i

private theorem basisSum (v : E) : (∑ i : Fin 2, v i • b i) = v := by
  have hv : (∑ i : Fin 2, ((b).repr v) i • b i) = v := (b).sum_repr v
  convert hv using 2
  rw [EuclideanSpace.basisFun_repr]

/-- Continuous scalar coordinate weak derivatives assemble to the classical Fréchet derivative. -/
theorem planar_hasFDerivAt_of_continuous_weak_partials {Ω : Opens E} {u : E → ℝ}
    (hu : ContinuousOn u Ω) (g : Fin 2 → E → ℝ) (hg : ∀ i, ContinuousOn (g i) Ω)
    (hweak : ∀ i, HasWeakLineDerivOn volume Ω u (g i) (b i)) {x : E} (hx : x ∈ Ω) :
    HasFDerivAt u (∑ i, g i x • flatCoordinateL i) x := by
  have hW : HasWeakFDerivOn volume Ω u (planarFirstRead g) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    have h := HasWeakLineDerivOn.sum_direction Finset.univ (hweak 0).locallyIntegrableOn
      (fun i _ => (hweak i).smul_direction (v i))
    rw [basisSum] at h
    refine h.congr_ae_deriv (.of_forall fun y => ?_)
    simp only [planarFirstRead, sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    change v i * g i y = g i y * v i
    exact mul_comm _ _
  have hC : ContinuousOn (planarFirstRead g) Ω :=
    continuousOn_finsetSum _ fun i _ => (hg i).smul continuousOn_const
  exact hW.hasFDerivAt_of_continuousOn hu hC hx

private def secondReadL (i j : Fin 2) : ℝ →L[ℝ] H :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight ((flatCoordinateL j).smulRight (flatCoordinateL i))

/-- Scalar Hölder readings for a value and its weak derivatives assemble into a
closed-domain Dirichlet jet. The derivative identities on the interior are classical. -/
theorem exists_planarDirichletJet_of_weak_coordinateFields {α : ℝ≥0} {S : Set E}
    {Ω : Opens E} (hΩS : (Ω : Set E) ⊆ S) (B : Set S)
    (u : HolderSpace α S ℝ) (d : Fin 2 → HolderSpace α S ℝ)
    (h : Fin 2 → Fin 2 → HolderSpace α S ℝ)
    (hzero : ∀ x ∈ B, u x = 0)
    (hdu : ∀ i, HasWeakLineDerivOn volume Ω (domainRead S u) (domainRead S (d i)) (b i))
    (hhd : ∀ i j, HasWeakLineDerivOn volume Ω (domainRead S (d i)) (domainRead S (h i j)) (b j)) :
    ∃ J : dirichletGraph (F := ℝ) α S Ω B,
      J.val.1 = u.toBoundedContinuousFunction := by
  let dH : HolderSpace α S D := ∑ i, HolderSpace.compLeftL
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (flatCoordinateL i)) (d i)
  let dB := dH.toBoundedContinuousFunction
  let hB : HolderSpace α S H := ∑ i, ∑ j, HolderSpace.compLeftL (secondReadL i j) (h i j)
  have hru : ContinuousOn (domainRead S u) Ω :=
    (continuousOn_domainRead S u.toBoundedContinuousFunction).mono hΩS
  have hrd (i : Fin 2) : ContinuousOn (domainRead S (d i)) Ω :=
    (continuousOn_domainRead S (d i).toBoundedContinuousFunction).mono hΩS
  have hrh (i j : Fin 2) : ContinuousOn (domainRead S (h i j)) Ω :=
    (continuousOn_domainRead S (h i j).toBoundedContinuousFunction).mono hΩS
  have hdB (x : S) : dB x = ∑ i, d i x • flatCoordinateL i := by
    simp [dB, dH, ContinuousLinearMap.smulRight_apply]
  have hhB (x : S) : hB x = ∑ i, ∑ j, h i j x • (flatCoordinateL j).smulRight (flatCoordinateL i) := by
    simp [hB, secondReadL, ContinuousLinearMap.smulRight_apply]
  refine ⟨⟨(u.toBoundedContinuousFunction, dB, hB), ?_, ?_, hzero⟩, rfl⟩
  · intro x hx
    have hD := planar_hasFDerivAt_of_continuous_weak_partials hru _ hrd hdu hx
    change HasFDerivAt (domainRead S u) (domainRead S dB x) x
    rw [domainRead_of_mem _ _ (hΩS hx), hdB]
    simpa only [domainRead_of_mem _ _ (hΩS hx)] using hD
  · intro x hx
    have hD (i : Fin 2) := planar_hasFDerivAt_of_continuous_weak_partials
      (hrd i) _ (hrh i) (hhd i) hx
    have hD' := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2)))
      (fun i _ => (hD i).smul_const (flatCoordinateL i))
    have he : (fun y => ∑ i, domainRead S (d i) y • flatCoordinateL i) =ᶠ[𝓝 x] domainRead S dB :=
      (Ω.isOpen.eventually_mem hx).mono fun y hy => by
        rw [domainRead_of_mem _ _ (hΩS hy), hdB]
        simp only [domainRead_of_mem _ _ (hΩS hy)]
    have hD'' := hD'.congr_of_eventuallyEq he.symm
    change HasFDerivAt (domainRead S dB) (domainRead S (hB : S → H) x) x
    rw [domainRead_of_mem _ _ (hΩS hx), hhB]
    convert hD'' using 1
    ext v z
    simp [ContinuousLinearMap.smulRight_apply, domainRead_of_mem _ _ (hΩS hx), mul_comm]
    ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_planarDirichletJet_of_weak_coordinateFields
