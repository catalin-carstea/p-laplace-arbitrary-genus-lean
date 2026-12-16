import SurfaceStokesHalfPlane

/-!
# Planar calculus for the boundary-measure identity (Lemma 11)

Coordinate gradients and the coordinate divergence `chartDivergence` on the
chart plane: locality, additivity, the product rules and the Liouville identity

`S · div(A ∇(S V)) = S V · div(A ∇S) + div(S² A ∇V)`

for a symmetric matrix field `A`. With `A = N` and `S = s`, it says that
`u = s v` solves `div(N∇u) = q u` with `q = div(N∇s)/s` exactly when `v`
solves `div(s² N ∇v) = 0` (`eq:liou` of `inverse-uniqueness.tex`).
-/

open Set Filter Matrix
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

/-- The coordinate gradient `(∂₀ f, ∂₁ f)` of a function on the chart plane. -/
def chartGrad (f : ChartPlane → ℝ) (x : ChartPlane) : Covector :=
  fun l => fderiv ℝ f x (EuclideanSpace.single l 1)

theorem chartDivergence_congr {Φ Ψ : ChartPlane → Covector} {q : ChartPlane}
    (h : Φ =ᶠ[𝓝 q] Ψ) : chartDivergence Φ q = chartDivergence Ψ q := by
  unfold chartDivergence
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl : (fun x => Φ x l) =ᶠ[𝓝 q] fun x => Ψ x l := h.mono fun x hx => congrFun hx l
  rw [hl.fderiv_eq]

theorem chartDivergence_add {Φ Ψ : ChartPlane → Covector} {q : ChartPlane}
    (hΦ : ∀ l, DifferentiableAt ℝ (fun x => Φ x l) q)
    (hΨ : ∀ l, DifferentiableAt ℝ (fun x => Ψ x l) q) :
    chartDivergence (fun x => Φ x + Ψ x) q = chartDivergence Φ q + chartDivergence Ψ q := by
  unfold chartDivergence
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.add_apply]
  rw [fderiv_fun_add (hΦ l) (hΨ l)]
  simp

theorem chartDivergence_smul {f : ChartPlane → ℝ} {Φ : ChartPlane → Covector} {q : ChartPlane}
    (hf : DifferentiableAt ℝ f q) (hΦ : ∀ l, DifferentiableAt ℝ (fun x => Φ x l) q) :
    chartDivergence (fun x => f x • Φ x) q =
      chartGrad f q ⬝ᵥ Φ q + f q * chartDivergence Φ q := by
  unfold chartDivergence chartGrad
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_fun_mul hf (hΦ l)]
  simp
  ring

theorem chartGrad_mul {f g : ChartPlane → ℝ} {x : ChartPlane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    chartGrad (fun y => f y * g y) x = f x • chartGrad g x + g x • chartGrad f x := by
  funext l
  simp only [chartGrad, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [fderiv_fun_mul hf hg]
  simp

theorem differentiableAt_chartGrad {f : ChartPlane → ℝ} {q : ChartPlane}
    (hf : ContDiffAt ℝ 2 f q) (l : Fin 2) :
    DifferentiableAt ℝ (fun x => chartGrad f x l) q := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact hfd.clm_apply (differentiableAt_const _)

theorem differentiableAt_mulVec_chartGrad {A : ChartPlane → Mat₂} {f : ChartPlane → ℝ}
    {q : ChartPlane} (hA : ∀ k l, DifferentiableAt ℝ (fun x => A x k l) q)
    (hf : ContDiffAt ℝ 2 f q) (l : Fin 2) :
    DifferentiableAt ℝ (fun x => (A x *ᵥ chartGrad f x) l) q := by
  simp only [mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun m _ => (hA l m).mul (differentiableAt_chartGrad hf m)

private theorem symm_dot {A : Mat₂} (hA : Aᵀ = A) (x y : Covector) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hA]

/-- **Liouville identity.** For a symmetric differentiable matrix field `A`
and `C²` functions `S, V`:
`S · div(A ∇(S V)) = S V · div(A ∇S) + div(S² A ∇V)`. -/
theorem chartDivergence_liouville {A : ChartPlane → Mat₂} {S V : ChartPlane → ℝ}
    {q : ChartPlane} (hA : ∀ k l, DifferentiableAt ℝ (fun x => A x k l) q)
    (hsymm : (A q)ᵀ = A q) (hS : ContDiffAt ℝ 2 S q) (hV : ContDiffAt ℝ 2 V q) :
    S q * chartDivergence (fun x => A x *ᵥ chartGrad (fun y => S y * V y) x) q =
      S q * V q * chartDivergence (fun x => A x *ᵥ chartGrad S x) q +
        chartDivergence (fun x => (S x ^ 2) • (A x *ᵥ chartGrad V x)) q := by
  have hSd : DifferentiableAt ℝ S q := hS.differentiableAt (by norm_num)
  have hVd : DifferentiableAt ℝ V q := hV.differentiableAt (by norm_num)
  have hSe : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ S x :=
    (hS.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hVe : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ V x :=
    (hV.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hev : (fun x => A x *ᵥ chartGrad (fun y => S y * V y) x) =ᶠ[𝓝 q]
      fun x => S x • (A x *ᵥ chartGrad V x) + V x • (A x *ᵥ chartGrad S x) := by
    filter_upwards [hSe, hVe] with x hx1 hx2
    rw [chartGrad_mul hx1 hx2, mulVec_add, mulVec_smul, mulVec_smul]
  have hYV := differentiableAt_mulVec_chartGrad hA hV
  have hYS := differentiableAt_mulVec_chartGrad hA hS
  have hsm (f : ChartPlane → ℝ) (hf : DifferentiableAt ℝ f q) (Y : ChartPlane → Covector)
      (hY : ∀ l, DifferentiableAt ℝ (fun x => Y x l) q) (l : Fin 2) :
      DifferentiableAt ℝ (fun x => (f x • Y x) l) q := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hf.mul (hY l)
  rw [chartDivergence_congr hev, chartDivergence_add (hsm S hSd _ hYV) (hsm V hVd _ hYS),
    chartDivergence_smul hSd hYV, chartDivergence_smul hVd hYS,
    chartDivergence_smul (f := fun x => S x ^ 2) (by fun_prop) hYV]
  have hg2 : chartGrad (fun x => S x ^ 2) q = (2 * S q) • chartGrad S q := by
    have hsq : (fun x => S x ^ 2) = fun x => S x * S x := funext fun x => sq (S x)
    rw [hsq, chartGrad_mul hSd hSd]
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hg2, smul_dotProduct, symm_dot hsymm (chartGrad V q) (chartGrad S q)]
  simp only [smul_eq_mul]
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.chartDivergence_liouville
