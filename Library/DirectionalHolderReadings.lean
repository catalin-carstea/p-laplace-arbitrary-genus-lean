import ClosedHolderJets
import PositiveHolderRpow
import Proof.InteriorAnalyticSupplement.TauCeti.Analysis.Holder.Algebra
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section

set_option maxHeartbeats 1700000

open Filter Function Set TauCeti
open scoped NNReal Topology BigOperators

namespace PLaplaceGenus.DirichletHolder

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A Hölder field with one directional derivative recorded as a Hölder field.
The derivative is classical on the designated open coordinate set. -/
structure DirectionalHolderReading (α : ℝ≥0) (s U : Set X) (v : X) where
  value : HolderSpace α s ℝ
  deriv : HolderSpace α s ℝ
  diff : ∀ x ∈ U, DifferentiableAt ℝ (domainRead s value) x
  deriv_spec : ∀ (x : s), (x : X) ∈ U → deriv x = fderiv ℝ (domainRead s value) x v

namespace DirectionalHolderReading

variable {α : ℝ≥0} {s U : Set X} {v : X} (hU : IsOpen U) (hs : U ⊆ s)

include hU hs
omit [NormedSpace ℝ X] in
private theorem read_eventually (h₁ h₂ : HolderSpace α s ℝ) {x : X} (hx : x ∈ U) :
    domainRead s (h₁ + h₂) =ᶠ[𝓝 x] fun y => domainRead s h₁ y + domainRead s h₂ y :=
  (hU.eventually_mem hx).mono fun y hy => by
    simp only [domainRead_of_mem _ _ (hs hy), HolderSpace.add_apply]

/-- Read the sum of two fields and its directional derivative. -/
def add (q t : DirectionalHolderReading α s U v) : DirectionalHolderReading α s U v where
  value := q.value + t.value
  deriv := q.deriv + t.deriv
  diff x hx := ((q.diff x hx).add (t.diff x hx)).congr_of_eventuallyEq (read_eventually hU hs _ _ hx)
  deriv_spec x hx := by
    rw [HolderSpace.add_apply, q.deriv_spec x hx, t.deriv_spec x hx]
    have hh := ((q.diff x hx).hasFDerivAt.add (t.diff x hx).hasFDerivAt).congr_of_eventuallyEq
      (read_eventually hU hs q.value t.value hx)
    rw [hh.fderiv]
    rfl

omit [NormedSpace ℝ X] in
private theorem read_mul_eventually (h₁ h₂ : HolderSpace α s ℝ) {x : X} (hx : x ∈ U) :
    domainRead s (h₁ * h₂) =ᶠ[𝓝 x] fun y => domainRead s h₁ y * domainRead s h₂ y :=
  (hU.eventually_mem hx).mono fun y hy => by
    simp only [domainRead_of_mem _ _ (hs hy), HolderSpace.mul_apply]

/-- The product rule for recorded directional derivatives. -/
def mul (q t : DirectionalHolderReading α s U v) : DirectionalHolderReading α s U v where
  value := q.value * t.value
  deriv := q.value * t.deriv + t.value * q.deriv
  diff x hx := ((q.diff x hx).mul (t.diff x hx)).congr_of_eventuallyEq
    (read_mul_eventually hU hs _ _ hx)
  deriv_spec x hx := by
    rw [HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.mul_apply,
      q.deriv_spec x hx, t.deriv_spec x hx]
    have hh := ((q.diff x hx).hasFDerivAt.mul (t.diff x hx).hasFDerivAt).congr_of_eventuallyEq
      (read_mul_eventually hU hs q.value t.value hx)
    rw [hh.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, domainRead_of_mem _ _ x.property]

omit [NormedSpace ℝ X] in
private theorem read_smul_eventually (a : ℝ) (h : HolderSpace α s ℝ) {x : X} (hx : x ∈ U) :
    domainRead s (a • h) =ᶠ[𝓝 x] fun y => a * domainRead s h y :=
  (hU.eventually_mem hx).mono fun y hy => by
    simp only [domainRead_of_mem _ _ (hs hy), HolderSpace.smul_apply, smul_eq_mul]

/-- Scale both the field and its directional derivative. -/
def scale (a : ℝ) (q : DirectionalHolderReading α s U v) : DirectionalHolderReading α s U v where
  value := a • q.value
  deriv := a • q.deriv
  diff x hx := ((q.diff x hx).const_mul a).congr_of_eventuallyEq (read_smul_eventually hU hs _ _ hx)
  deriv_spec x hx := by
    rw [HolderSpace.smul_apply, q.deriv_spec x hx]
    have hh := ((q.diff x hx).hasFDerivAt.const_mul a).congr_of_eventuallyEq
      (read_smul_eventually hU hs a q.value hx)
    rw [hh.fderiv]
    rfl

omit [NormedSpace ℝ X] in
private theorem read_sum_eventually {ι : Type*} (I : Finset ι) (h : ι → HolderSpace α s ℝ)
    {x : X} (hx : x ∈ U) :
    domainRead s ((∑ i ∈ I, h i) : HolderSpace α s ℝ) =ᶠ[𝓝 x] fun y => ∑ i ∈ I, domainRead s (h i) y :=
  (hU.eventually_mem hx).mono fun y hy => by
    simp only [domainRead_of_mem _ _ (hs hy), HolderSpace.sum_apply]

/-- Read a finite sum and its directional derivative componentwise. -/
def sum {ι : Type*} (I : Finset ι) (q : ι → DirectionalHolderReading α s U v) :
    DirectionalHolderReading α s U v where
  value := ∑ i ∈ I, (q i).value
  deriv := ∑ i ∈ I, (q i).deriv
  diff x hx :=
    (DifferentiableAt.fun_sum (u := I) (fun i _ => (q i).diff x hx)).congr_of_eventuallyEq
      (read_sum_eventually hU hs I _ hx)
  deriv_spec x hx := by
    have hh := (HasFDerivAt.fun_sum (u := I) (fun i _ => ((q i).diff x hx).hasFDerivAt)).congr_of_eventuallyEq
      (read_sum_eventually hU hs I (fun i => (q i).value) hx)
    rw [hh.fderiv, HolderSpace.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ => (q i).deriv_spec x hx

/-- Real powers of strictly positive readings, including the Hölder directional derivative. -/
def rpow [CompactSpace s] (p : ℝ) (q : DirectionalHolderReading α s U v)
    (hq : ∀ x, 0 < q.value x) : DirectionalHolderReading α s U v := by
  let qp := Classical.choose (exists_holderSpace_rpow_of_pos q.value hq p)
  let qm := Classical.choose (exists_holderSpace_rpow_of_pos q.value hq (p - 1))
  have hp := Classical.choose_spec (exists_holderSpace_rpow_of_pos q.value hq p)
  have hm := Classical.choose_spec (exists_holderSpace_rpow_of_pos q.value hq (p - 1))
  have he (x : X) (hx : x ∈ U) :
      domainRead s qp =ᶠ[𝓝 x] fun y => (domainRead s q.value y) ^ p := by
    apply (hU.eventually_mem hx).mono
    intro y hy
    simp only [domainRead_of_mem _ _ (hs hy), qp, hp]
  have hdiff (x : X) (hx : x ∈ U) :
      HasFDerivAt (domainRead s qp)
        ((p * (domainRead s q.value x) ^ (p - 1)) • fderiv ℝ (domainRead s q.value) x) x := by
    refine ((q.diff x hx).hasFDerivAt.rpow_const (p := p) (Or.inl ?_)).congr_of_eventuallyEq (he x hx)
    rw [domainRead_of_mem _ _ (hs hx)]
    exact (hq _).ne'
  refine ⟨qp, p • (qm * q.deriv), fun x hx => (hdiff x hx).differentiableAt, ?_⟩
  intro x hx
  rw [(hdiff x hx).fderiv, smul_apply, HolderSpace.smul_apply, HolderSpace.mul_apply,
    show qm x = q.value x ^ (p - 1) from hm x, q.deriv_spec x hx, domainRead_of_mem _ _ x.property]
  simp only [smul_eq_mul]
  ring

@[simp] theorem rpow_value [CompactSpace s] (p : ℝ) (q : DirectionalHolderReading α s U v)
    (hq : ∀ x, 0 < q.value x) (x : s) :
    (q.rpow hU hs p hq).value x = (q.value x) ^ p :=
  Classical.choose_spec (exists_holderSpace_rpow_of_pos q.value hq p) x

end DirectionalHolderReading

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.DirectionalHolderReading.rpow_value
