import Proof.WolffCellKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open Filter Set
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

lemma weighted_wronskian {p : ℝ} (hp : 1 < p) (s : ℝ) :
    cellWeight hp s * B22 hp s * (profile hp s * acceleration hp s - velocity hp s ^ 2) = -(p - 1) := by
  rw [mul_assoc, B22_wronskian]
  dsimp [cellWeight]
  rw [Real.rpow_neg (amplitude_pos hp s).le]
  have h : amplitude hp s ^ p ≠ 0 := (Real.rpow_pos_of_pos (amplitude_pos hp s) _).ne'
  field_simp

theorem cellOperator_variation {p : ℝ} (hp : 1 < p) (F A₁ A₂ : ℝ → ℝ)
    (hA₁ : ∀ s, HasDerivAt A₁ (cellWeight hp s * velocity hp s * F s / (p - 1)) s)
    (hA₂ : ∀ s, HasDerivAt A₂ (-(cellWeight hp s * profile hp s * F s) / (p - 1)) s) :
    ∀ s, cellOperator hp (fun t => A₁ t * profile hp t + A₂ t * velocity hp t) s = F s := by
  let u : ℝ → ℝ := fun t => A₁ t * profile hp t + A₂ t * velocity hp t
  let u' : ℝ → ℝ := fun t => A₁ t * velocity hp t + A₂ t * acceleration hp t
  let P₁ : ℝ → ℝ := fun t => B12 hp t * profile hp t + B22 hp t * velocity hp t
  let P₂ : ℝ → ℝ := fun t => B12 hp t * velocity hp t + B22 hp t * acceleration hp t
  have hn : p - 1 ≠ 0 := by linarith
  have hdu (t : ℝ) : HasDerivAt u (u' t) t := by
    have h := ((hA₁ t).mul (profile_hasDerivAt hp t)).add ((hA₂ t).mul (velocity_hasDerivAt hp t))
    have he : (cellWeight hp t * velocity hp t * F t / (p - 1)) * profile hp t +
        A₁ t * velocity hp t + (-(cellWeight hp t * profile hp t * F t) / (p - 1)) * velocity hp t +
        A₂ t * acceleration hp t = u' t := by
      dsimp [u']
      ring
    change HasDerivAt u _ t at h
    rw [← add_assoc, he] at h
    exact h
  have hder : deriv u = u' := funext fun t => (hdu t).deriv
  have hP₁ : P₁ = fun t => (p - 1) * flux hp t := funext (B_profile_flux hp)
  have hP₂ : P₂ = fun t => -(p - 1) * firstFlux hp t := funext (B_velocity_flux hp)
  have hdP₁ (t : ℝ) : HasDerivAt P₁ (-(p - 1) * (B11 hp t * profile hp t + B12 hp t * velocity hp t)) t := by
    rw [hP₁]
    have h := (flux_hasDerivAt hp t).const_mul (p - 1)
    rw [B_profile_value]
    have he : -(p - 1) * ((p - 1) * amplitude hp t ^ (p - 2) * profile hp t) =
        (p - 1) * (-(p - 1) * amplitude hp t ^ (p - 2) * profile hp t) := by ring
    rw [he]
    exact h
  have hdP₂ (t : ℝ) : HasDerivAt P₂ (-(p - 1) * (B11 hp t * velocity hp t + B12 hp t * acceleration hp t)) t := by
    rw [hP₂]
    exact (firstFlux_hasDerivAt hp t).const_mul (-(p - 1))
  intro s
  have hexpr : (fun t => B12 hp t * u t + B22 hp t * deriv u t) =
      (fun t => A₁ t * P₁ t + A₂ t * P₂ t) := by
    funext t
    rw [hder]
    dsimp [u, u', P₁, P₂]
    ring
  have hderiv := ((hA₁ s).mul (hdP₁ s)).add ((hA₂ s).mul (hdP₂ s))
  have hfactor : cellWeight hp s * B22 hp s *
      (profile hp s * acceleration hp s - velocity hp s ^ 2) = -(p - 1) := weighted_wronskian hp s
  have hresult :
      (p - 1) * (B11 hp s * u s + B12 hp s * u' s) +
      ((cellWeight hp s * velocity hp s * F s / (p - 1)) * P₁ s +
        A₁ s * (-(p - 1) * (B11 hp s * profile hp s + B12 hp s * velocity hp s)) +
       (-(cellWeight hp s * profile hp s * F s) / (p - 1)) * P₂ s +
        A₂ s * (-(p - 1) * (B11 hp s * velocity hp s + B12 hp s * acceleration hp s))) = F s := by
    dsimp [u, u', P₁, P₂]
    field_simp
    linear_combination -F s * hfactor
  dsimp [cellOperator]
  change (p - 1) * (B11 hp s * u s + B12 hp s * deriv u s) +
    deriv (fun t => B12 hp t * u t + B22 hp t * deriv u t) s = F s
  change HasDerivAt (fun t => A₁ t * P₁ t + A₂ t * P₂ t) _ s at hderiv
  rw [hexpr, hderiv.deriv, hder]
  rw [← add_assoc]
  linarith [hresult]

#print axioms weighted_wronskian
#print axioms cellOperator_variation
end PLaplaceGenus.Wolff
