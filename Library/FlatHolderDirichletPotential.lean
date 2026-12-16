import PlanarPoissonCompactLimit

noncomputable section

set_option maxHeartbeats 2100000

open Function Filter Set Metric InnerProductSpace Laplacian TauCeti
open scoped ContDiff Topology NNReal

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Projection onto functions odd under reflection across the chosen coordinate face. -/
def flatOddPart (k : Fin 2) (f : E → ℝ) : E → ℝ :=
  (2⁻¹ : ℝ) • (f - f ∘ flatReflection k)

theorem laplacian_flatDirichletPotential_eq_oddPart (k : Fin 2) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    Δ (flatDirichletPotential k f) = flatOddPart k f := by
  let v := flatPoissonPotential f
  let R := flatReflection k
  have hv : ContDiff ℝ 2 v := contDiff_flatPoissonPotential hf hc
  have hvr : ContDiff ℝ 2 (v ∘ R) := hv.comp R.toContinuousLinearMap.contDiff
  have hΔ : Δ v = f := laplacian_flatPoissonPotential hf hc
  funext x
  have hvx : ContDiffAt ℝ 2 (v - v ∘ R) x := (hv.sub hvr).contDiffAt
  change Δ ((2⁻¹ : ℝ) • (v - v ∘ R)) x = (2⁻¹ : ℝ) * (f x - f (R x))
  rw [laplacian_smul (2⁻¹ : ℝ) hvx, hv.contDiffAt.laplacian_sub hvr.contDiffAt,
    laplacian_comp_linearIsometryEquiv_right, Function.comp_apply, hΔ, smul_eq_mul]

theorem holderWith_flatOddPart (k : Fin 2) {f : E → ℝ} {K α : ℝ≥0}
    (hf : HolderWith K α f) : HolderWith K α (flatOddPart k f) := by
  rw [← holderOnWith_univ]
  apply HolderOnWith.of_dist_le
  intro x _ y _
  have h1 := (hf.holderOnWith univ).dist_le (mem_univ x) (mem_univ y)
  have h2 := (hf.holderOnWith univ).dist_le (mem_univ (flatReflection k x))
    (mem_univ (flatReflection k y))
  rw [LinearIsometryEquiv.dist_map] at h2
  rw [dist_eq_norm] at h1 h2 ⊢
  change ‖(2⁻¹ : ℝ) * (f x - f (flatReflection k x))
    - 2⁻¹ * (f y - f (flatReflection k y))‖ ≤ _
  calc
    _ = ‖(2⁻¹ : ℝ) * ((f x - f y) - (f (flatReflection k x) - f (flatReflection k y)))‖ := by
      congr 1
      ring
    _ ≤ 2⁻¹ * (‖f x - f y‖ + ‖f (flatReflection k x) - f (flatReflection k y)‖) := by
      rw [norm_mul, Real.norm_eq_abs (2⁻¹ : ℝ), abs_of_nonneg (by norm_num : 0 ≤ (2⁻¹ : ℝ))]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ K * dist x y ^ (α : ℝ) := by linarith

/-- Zero flat Dirichlet values and an actual Hölder Hessian for arbitrary compactly
supported odd planar forcing of exponent strictly between zero and one. -/
theorem exists_flatDirichlet_odd_holder_solution
    (k : Fin 2) {α K M : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {t : ℝ} (ht : 0 < t)
    {f : E → ℝ} {s : ℝ} (hf : HolderWith K α f) (hM : ∀ x, ‖f x‖ ≤ M)
    (hs : support f ⊆ closedBall 0 s) (ho : ∀ x, f (flatReflection k x) = -f x) :
    ∃ v : E → ℝ, ContDiffOn ℝ 2 v (ball 0 t) ∧
      (∃ H : ℝ≥0, HolderOnWith H α (fderiv ℝ (fderiv ℝ v)) (ball 0 t)) ∧
      EqOn (Δ v) f (ball 0 t) ∧
      EqOn v 0 ({x : E | x k = 0} ∩ closedBall 0 t) := by
  obtain ⟨g, hgC, hgS, hgK, hgM, hgf⟩ := exists_flatPoisson_forcing_approximation hα hf hM hs
  let u (n : ℕ) := flatDirichletPotential k (g n)
  have hgcs (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (hgS n)
  have hu (n : ℕ) : ContDiff ℝ ∞ (u n) := contDiff_flatDirichletPotential k (hgC n) (hgcs n)
  have hΔ (n : ℕ) : Δ (u n) = flatOddPart k (g n) :=
    laplacian_flatDirichletPotential_eq_oddPart k ((hgC n).of_le (by simp)) (hgcs n)
  obtain ⟨C, hC, hbound⟩ := exists_flatDirichletPotential_bound k (s + 1) (4 * t)
  let Mu : ℝ≥0 := ⟨C * M, mul_nonneg hC M.coe_nonneg⟩
  have huM (n : ℕ) (x : E) (hx : x ∈ closedBall 0 (4 * t)) : ‖u n x‖ ≤ Mu :=
    hbound (g n) M (hgS n) (hgM n) x hx
  obtain ⟨H, Md, Mh, hjet⟩ := exists_smooth_planarPoisson_jet_bounds hα hα1 ht Mu K
  have hJ (n : ℕ) := hjet (hu n) (fun x hx => huM n x (ball_subset_closedBall hx))
    (by rw [hΔ]; exact (holderWith_flatOddPart k (hgK n)).holderOnWith _)
  have hT (x : E) : Tendsto (fun n => Δ (u n) x) atTop (𝓝 (f x)) := by
    have h := ((hgf.tendsto_at x).sub (hgf.tendsto_at (flatReflection k x))).const_mul (2⁻¹ : ℝ)
    have hfodd : (2⁻¹ : ℝ) * (f x - f (flatReflection k x)) = f x := by rw [ho]; ring
    rw [hfodd] at h
    convert h using 1
    funext n
    rw [hΔ]
    rfl
  obtain ⟨v, hv, hvK, hvΔ, hvz, _⟩ := exists_planarPoisson_of_smooth_sequence
    hα (B := {x : E | x k = 0}) u hu
    (fun n x hx => flatDirichletPotential_face k (g n) hx.1)
    (fun x _ => hT x) Mu Md.toNNReal Mh.toNNReal H
    (fun n x hx => huM n x (closedBall_subset_closedBall (by linarith) hx))
    (fun n x hx => ((hJ n).2.1 x hx).trans (Real.le_coe_toNNReal _))
    (fun n x hx => ((hJ n).2.2 x hx).trans (Real.le_coe_toNNReal _))
    (fun n => (hJ n).1)
  exact ⟨v, hv, ⟨H, hvK⟩, hvΔ, hvz⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_flatDirichlet_odd_holder_solution
