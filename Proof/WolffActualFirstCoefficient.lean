import Proof.WolffProductProfileSlowJet
import Proof.WolffFirstSourceCoefficient
import Proof.WolffJointProfileResidual

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The first Taylor coefficient of the actual modulated leading profile
in the two slow fields and the phase field. -/
theorem wavelengthCoefficient_modulatedLeadingProfile_one {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ 2 J) (ℓ : P → Fin 2 → ℝ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    {b θ : P → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (q : P) (s : ℝ)
    (hnear : ∀ t, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (t+θ q))] radialPFlux p) :
    let F := jointProfileResidual p J ℓ (profileProductDirections Y)
      (fun z => modulatedLeadingProfile hp b θ z.2)
    let B (i : Fin 2) := fderiv ℝ b q (Y i q)
    let T (i : Fin 2) := fderiv ℝ θ q (Y i q)
    wavelengthCoefficient F 1 (q,s) = Real.exp (b q) ^ (p-1) *
      firstSource hp (B 0) (B 1) (T 0) (T 1) (ℓ q 0) (ℓ q 1) (s+θ q) := by
  intro F B T
  let A := Real.exp (b q)
  let U := modulatedLeadingProfile hp b θ
  let d := profileProductDirections Y
  let v := profileJetOf d U (q,s)
  let a (t : ℝ) := A • fastProfileVector hp (t+θ q)
  let w (t : ℝ) : E := A • WithLp.toLp 2
    ![profileParameterVariation hp (B 0) (T 0) (t+θ q),
      profileParameterVariation hp (B 1) (T 1) (t+θ q)]
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := modulatedLeadingProfile_smooth hp hb hθ
  have hbd := hb.differentiable (by simp)
  have hθd := hθ.differentiable (by simp)
  have hphase : ∀ x, d 2 x = (0,1) := congrFun (profileProductDirections_fast Y)
  obtain ⟨hbase,hbase'⟩ := profileJetCovectors_zero_eq_phase hphase U hU q s
  rw [phaseCovector_modulatedLeadingProfile hp b θ q] at hbase hbase'
  obtain ⟨hslow,hslow'⟩ := profileJetCovectors_slow_eq_phase Y hY U hU q s
  have hfirst (i : Fin 2) (t : ℝ) : profileDirection (d i.castSucc) U (q,t) =
      A * profileParameterVariation hp (B i) (T i) (t+θ q) := by
    change profileDirection (profileProductDirections Y i.castSucc) U (q,t) = _
    rw [profileProductDirections_slow Y i, profileDirection_modulatedLeadingProfile hp hbd hθd]
    rfl
  have hsecond (i : Fin 2) :
      profileDirection (d i.castSucc) (profileDirection (d 2) U) (q,s) =
        A * (B i * velocity hp (s+θ q) + T i * acceleration hp (s+θ q)) := by
    change profileDirection (profileProductDirections Y i.castSucc)
      (profileDirection (profileProductDirections Y 2) (modulatedLeadingProfile hp b θ)) (q,s) = _
    rw [profileDirection_productFast_modulatedLeadingProfile hp Y hb hθ,
      profileProductDirections_slow Y i, profileDirection_exp_mul_translated hbd hθd
        ((velocity_smooth hp).differentiable (by simp)), (velocity_hasDerivAt hp (s+θ q)).deriv]
  have he : (fun t => slowProfileCovector Y U (q,t)) = w := by
    funext t
    ext i
    fin_cases i
    · exact hfirst 0 t
    · exact hfirst 1 t
  rw [show slowProfileCovector Y U (q,s) = w s from congrFun he s] at hslow
  rw [he] at hslow'
  have hd (i : Fin 2) : profileJetCovectorDeriv 0 v i.castSucc =
      A • WithLp.toLp 2 ![profileParameterVariation hp (B i) (T i) (s+θ q),
        B i * velocity hp (s+θ q) + T i * acceleration hp (s+θ q)] := by
    ext k
    fin_cases k
    · change profileDirection (d i.castSucc) U (q,s) + 0 * _ = _
      rw [zero_mul, add_zero]
      exact hfirst i s
    · change profileDirection (d i.castSucc) (profileDirection (d 2) U) (q,s) + 0 * _ = _
      rw [zero_mul, add_zero]
      exact hsecond i
  have ha : DifferentiableAt ℝ a s := by
    have ht : Differentiable ℝ (fun t : ℝ => t+θ q) :=
      differentiable_id.add (differentiable_const _)
    exact (((differentiable_fastProfileVector hp).comp ht).const_smul A) s
  have hw : DifferentiableAt ℝ w s := by
    rw [← he]
    exact (((slowProfileCovector_smooth Y hY U hU).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) s
  have h := hasDerivAt_profileResidualJet_firstSource hp J hJ (ℓ q) v
    A (θ q) (B 0) (B 1) (T 0) (T 1) s (Real.exp_pos _) hnear
    ha hw hbase hbase' hslow hslow' (hd 0) (hd 1)
  change iteratedDeriv 1 (fun h => profileResidualJet p J (ℓ q) h v) 0 / (Nat.factorial 1 : ℝ) = _
  simpa only [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] using h.deriv

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wavelengthCoefficient_modulatedLeadingProfile_one
