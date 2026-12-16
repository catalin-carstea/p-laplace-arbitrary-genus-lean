import WeightedChartPCell
import Mathlib.Analysis.Calculus.Deriv.Mul

open Matrix

noncomputable section

namespace PLaplaceGenus

private theorem hasDerivAt_mulVec_component
    {A : ℝ → Mat₂} {v : ℝ → Covector} {t : ℝ} {B : Mat₂} {w : Covector}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (w i) t) (i : Fin 2) :
    HasDerivAt (fun s => (A s *ᵥ v s) i) (((B *ᵥ v t) i) + ((A t *ᵥ w) i)) t := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  convert ((hA i 0).mul (hv 0)).add ((hA i 1).mul (hv 1)) using 1; ring

private theorem hasDerivAt_dotProduct
    {v z : ℝ → Covector} {t : ℝ} {w r : Covector}
    (hv : ∀ i, HasDerivAt (fun s => v s i) (w i) t)
    (hz : ∀ i, HasDerivAt (fun s => z s i) (r i) t) :
    HasDerivAt (fun s => v s ⬝ᵥ z s) (w ⬝ᵥ z t + v t ⬝ᵥ r) t := by
  simp only [dotProduct, Fin.sum_univ_two]
  convert ((hv 0).mul (hz 0)).add ((hv 1).mul (hz 1)) using 1; ring

/-- Drift term from variation of the metric coefficient with the
covector held fixed. -/
def pChartDrift (p : ℝ) (A B : Mat₂) (v : Covector) : Covector :=
  B *ᵥ v + (((p - 2) / 2) * (v ⬝ᵥ B *ᵥ v) / (v ⬝ᵥ A *ᵥ v)) • (A *ᵥ v)

private theorem pChartPrincipal_mulVec_comp (p : ℝ) (A : Mat₂) (v w : Covector) (i : Fin 2) :
    (pChartPrincipal p A v *ᵥ w) i = (A *ᵥ w) i +
      ((p - 2) / (v ⬝ᵥ A *ᵥ v)) * (w ⬝ᵥ A *ᵥ v) * (A *ᵥ v) i := by
  unfold pChartPrincipal
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    dotProduct_comm (A *ᵥ v) w, op_smul_eq_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 1500000 in
/-- Apply the actual chart flux chain rule along a coordinate path,
including differentiation of the position-dependent matrix. -/
theorem hasDerivAt_pChartFlux_component (p : ℝ)
    {A : ℝ → Mat₂} {v : ℝ → Covector} {t : ℝ} {B : Mat₂} {w : Covector}
    (hA : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (w i) t)
    (hAt : (A t).PosDef) (hvt : v t ≠ 0) (i : Fin 2) :
    HasDerivAt (fun s => pChartFlux p (A s) (v s) i)
      ((v t ⬝ᵥ A t *ᵥ v t) ^ ((p - 2) / 2) *
        (((pChartPrincipal p (A t) (v t) *ᵥ w) i) + pChartDrift p (A t) B (v t) i)) t := by
  let D := B *ᵥ v t + A t *ᵥ w
  let K := fun s => A s *ᵥ v s
  let q := fun s => v s ⬝ᵥ K s
  have hK : ∀ j, HasDerivAt (fun s => K s j) (D j) t := by
    intro j
    exact hasDerivAt_mulVec_component hA hv j
  have hq := hasDerivAt_dotProduct hv hK
  have hqp : 0 < q t := hAt.dotProduct_mulVec_pos hvt
  let α : ℝ := (p - 2) / 2
  have hpow := hq.rpow_const (p := α) (Or.inl hqp.ne')
  have hder := hpow.mul (hK i)
  have hAtSym : (A t)ᵀ = A t := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (show (A t)ᴴ = A t from hAt.isHermitian)
  have hsym : v t ⬝ᵥ A t *ᵥ w = w ⬝ᵥ A t *ᵥ v t := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hAtSym, dotProduct_comm]
  have hqalg : w ⬝ᵥ K t + v t ⬝ᵥ D = 2 * (w ⬝ᵥ K t) + v t ⬝ᵥ B *ᵥ v t := by
    dsimp only [K, D]
    rw [dotProduct_add, hsym]
    ring
  have hpowalg : q t ^ (α - 1) = q t ^ α / q t := by
    rw [Real.rpow_sub hqp, Real.rpow_one]
  convert hder using 1
  · funext s
    rfl
  change q t ^ α * ((pChartPrincipal p (A t) (v t) *ᵥ w) i + pChartDrift p (A t) B (v t) i) =
    (w ⬝ᵥ K t + v t ⬝ᵥ D) * α * q t ^ (α - 1) * K t i + q t ^ α * D i
  rw [pChartPrincipal_mulVec_comp, hqalg, hpowalg]
  simp only [pChartDrift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, K, D, α]
  dsimp only [q, K] at hqp ⊢
  field_simp [hqp.ne']
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.hasDerivAt_pChartFlux_component
