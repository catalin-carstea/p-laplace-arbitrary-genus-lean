import MetricSupport.EnergyVariation
import FluxFrechet
import HomogeneousSecondResponse
import ConductivityCritical

namespace PLaplaceGenus
open Asymptotics Filter Set Matrix
open scoped Topology

private theorem tendsto_bregman_of_hasDerivAt {F g : ℝ → ℝ} {d : ℝ}
    (hF : ∀ t, HasDerivAt F (g t) t) (hg : HasDerivAt g d 0) :
    Tendsto (fun t : ℝ => 2 / t^2 * (F t - F 0 - t * g 0)) (𝓝[≠] 0) (𝓝 d) := by
  let R (t : ℝ) := F t - F 0 - g 0 * t - (d / 2) * t ^ 2
  let q (t : ℝ) := g t - g 0 - d * t
  have hR (t : ℝ) : HasDerivAt R (q t) t := by
    have h := (((hF t).sub_const (F 0)).sub ((hasDerivAt_id t).const_mul (g 0))).sub
      (((hasDerivAt_id t).pow 2).const_mul (d / 2))
    have heq : q t = g t - g 0 * 1 - (d / 2) * ((↑(2 : ℕ) : ℝ) * id t ^ (2 - 1 : ℕ) * 1) := by
      dsimp [q, id]; norm_num; ring
    rw [heq]; exact h
  have hq : q =o[𝓝 0] (fun t : ℝ => (t - 0) ^ (1 : ℕ)) := by
    simpa only [q, smul_eq_mul, sub_zero, pow_one, mul_comm d] using hg.isLittleO
  have hRerr : R =o[𝓝 0] (fun t : ℝ => t ^ 2) := by
    have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).isLittleO_pow_succ_real
      (x₀ := 0) (n := 1) (mem_univ _) (fun t _ => (hR t).hasDerivWithinAt)
      (by simpa only [nhdsWithin_univ] using hq)
    simpa [nhdsWithin_univ, R] using h
  have hl := hRerr.tendsto_div_nhds_zero.mono_left
    (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hl' : Tendsto (fun t : ℝ => 2 * (R t / t ^ 2) + d) (𝓝[≠] 0) (𝓝 d) := by
    simpa using (tendsto_const_nhds.mul hl).add (tendsto_const_nhds (x := d))
  refine hl'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ ({0} : Set ℝ)ᶜ)
  have ht' : t ≠ 0 := by simpa using ht
  dsimp [R]
  field_simp [ht']
  ring

theorem tendsto_bregman_nonzero {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef)
    {a : Covector} (ha : a ≠ 0) (b : Covector) :
    Tendsto (fun t : ℝ => 2 / t^2 * (energyDensity p G (a + t • b) / p -
      energyDensity p G a / p - t * fluxPair p G a b)) (𝓝[≠] 0)
      (𝓝 (b ⬝ᵥ conductivity p G a *ᵥ b)) := by
  let F (t : ℝ) := energyDensity p G (a + t • b) / p
  let g (t : ℝ) := fluxPair p G (a + t • b) b
  have hF (t : ℝ) : HasDerivAt F (g t) t := by
    have h := hasDerivAt_normalizedEnergyDensity hp hG (a + t • b) b
    have hp' : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hbase : HasDerivAt (fun u : ℝ => energyDensity p G ((a + t • b) + u • b) / p) (fluxPair p G (a + t • b) b) (t - t) := by simpa using h
    change HasDerivAt (fun u : ℝ => energyDensity p G ((a + t • b) + u • b) / p) (fluxPair p G (a + t • b) b) ((fun s : ℝ => s - t) t) at hbase
    have hc := hbase.comp t (h := fun s : ℝ => s - t) hp'
    simp only [mul_one] at hc
    have he : F = (fun u : ℝ => energyDensity p G ((a + t • b) + u • b) / p) ∘ (fun s : ℝ => s - t) := by
      funext s
      dsimp [F, Function.comp_def]
      congr 2
      simp only [sub_smul]
      abel
    rw [he]
    exact hc
  have hline : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  have hv := (hasFDerivAt_fluxVector p hG ha).comp_hasDerivAt_of_eq 0 hline (by simp)
  let L : Covector →L[ℝ] ℝ := (dotProductBilin ℝ ℝ b).toContinuousLinearMap
  have hg : HasDerivAt g (b ⬝ᵥ conductivity p G a *ᵥ b) 0 := by
    have hh := L.hasFDerivAt.comp_hasDerivAt 0 hv
    have he : (fun t : ℝ => L (fluxVector p G (a + t • b))) = g := by
      funext t
      exact dotProduct_fluxVector p G (a + t • b) b
    change HasDerivAt (fun t : ℝ => L (fluxVector p G (a + t • b))) (b ⬝ᵥ conductivity p G a *ᵥ b) 0 at hh
    rwa [he] at hh
  simpa [F, g] using tendsto_bregman_of_hasDerivAt hF hg

theorem tendsto_bregman_zero {p : ℝ} (hp : 2 < p) {G : Mat₂} (hG : G.PosDef)
    (b : Covector) :
    Tendsto (fun t : ℝ => 2 / t^2 * (energyDensity p G (0 + t • b) / p -
      energyDensity p G 0 / p - t * fluxPair p G 0 b)) (𝓝[≠] 0)
      (𝓝 (b ⬝ᵥ conductivity p G 0 *ᵥ b)) := by
  have hscale (t : ℝ) : lengthSq G (t • b) = |t| ^ (2 : ℕ) * lengthSq G b := by
    rw [lengthSq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, sq_abs]
    unfold lengthSq
    ring
  have hnonneg : 0 ≤ lengthSq G b := by
    by_cases hb : b = 0
    · simp [lengthSq, hb]
    · exact (hG.inv.dotProduct_mulVec_pos hb).le
  have hline (t : ℝ) : energyDensity p G (0 + t • b) / p =
      (Real.sqrt G.det * lengthSq G b ^ (p / 2) / p) * |t| ^ p := by
    rw [zero_add, energyDensity, hscale, Real.mul_rpow (sq_nonneg _) hnonneg,
      ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
    norm_num
    ring_nf
  have hlim : Tendsto (fun t : ℝ => |t| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => |t| ^ (p - 2)) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : p - 2 ≠ 0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hc := (tendsto_const_nhds (x := 2 * (Real.sqrt G.det * lengthSq G b ^ (p / 2) / p))).mul hlim
  simp only [mul_zero] at hc
  rw [conductivity_zero_of_superquadratic hp, Matrix.zero_mulVec, dotProduct_zero]
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ ({0} : Set ℝ)ᶜ)
  have ht' : t ≠ 0 := by simpa using ht
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht'
  have hp2 : |t| ^ p = |t| ^ (p - 2) * t ^ 2 := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_add (abs_pos.mpr ht')]
    congr 1
    norm_num
  rw [hline, hp2]
  have hz : energyDensity p G 0 = 0 := by
    simp [energyDensity, lengthSq, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
  simp only [hz, zero_div, sub_zero]
  have hf : fluxPair p G 0 b = 0 := by simp [fluxPair]
  rw [hf]
  simp only [mul_zero, sub_zero]
  field_simp [ht']

#print axioms PLaplaceGenus.tendsto_bregman_nonzero
#print axioms PLaplaceGenus.tendsto_bregman_zero
end PLaplaceGenus
