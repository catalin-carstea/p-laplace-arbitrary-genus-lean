import WolffIntrinsicPhysicalCoefficients
import WolffDevelopingBranchDerivative
import Proof.WolffChartAdjointBounds

noncomputable section
set_option maxHeartbeats 1600000

open Set Filter Function
open scoped Manifold ContDiff Topology BigOperators Matrix

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "HS" => (𝓡∂ 2)
local notation "IE" => 𝓘(ℝ, E)
local notation "Smooth" => (ContMDiff HS 𝓘(ℝ, ℝ) ∞)
local notation "Axis" => EuclideanSpace.single (𝕜 := ℝ)

/-- One wavelength-uniform error bound for the exact intrinsic physical adjoint.
The chart jets are needed on the covering windows, while the exact value reads
are needed on the open inverse sheets in order to differentiate them. -/
theorem exists_intrinsicPhysicalAdjointError_bound
    {M ι σ : Type*} [TopologicalSpace M] [T2Space M] [Fintype σ]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (p : ℝ) (Φ : ℝ → M → E)
    (a : ℝ → Fin 2 → Fin 2 → M → ℝ) (ℓ : ℝ → Fin 2 → M → ℝ)
    (e : ℝ → σ → OpenPartialHomeomorph M E)
    (B : σ → ℝ → E → Mat₂) (L : σ → ℝ → E → Covector)
    (S : σ → ℝ → Set E) (O : Set M)
    {ε C J : ℝ} (hε : ε ≤ 1) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hΦ : ∀ h ∈ Ioc (0 : ℝ) ε, ContMDiff HS IE ∞ (Φ h))
    (hImm : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x, Injective (mfderiv HS IE (Φ h) x))
    (ha : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i j, Smooth (a h i j))
    (hℓ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, Smooth (ℓ h i))
    (he : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ k, EqOn (e h k) (Φ h) (e h k).source)
    (heInt : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ k, (e h k).source ⊆ (HS).interior M)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ k, S k h ⊆ (e h k).target)
    (hCover : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ O, ∃ k y, y ∈ S k h ∧ (e h k).symm y = x)
    (hBRead : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ k i j,
      EqOn (a h i j ∘ (e h k).symm) (fun y => B k h y i j) (e h k).target)
    (hLRead : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ k i,
      EqOn (ℓ h i ∘ (e h k).symm) (fun y => L k h y i) (e h k).target)
    (hB : ∀ k h, h ∈ Ioc (0 : ℝ) ε → ∀ i j y, y ∈ S k h → ∀ n ≤ 1,
      h^n * ‖iteratedFDeriv ℝ n (fun z => B k h z i j - (1 : Mat₂) i j) y‖ ≤ C*h)
    (hL : ∀ k h, h ∈ Ioc (0 : ℝ) ε → ∀ y ∈ S k h, ∀ i,
      |L k h y i| ≤ J ∧ ∀ t : Fin 2, |h * fderiv ℝ (L k h · i) y (Axis t 1)| ≤ J) :
    let D (h : ℝ) := surfaceDevelopingDualDerivative (Φ h)
    let E₀ (h : ℝ) := physicalPrincipalDifference h (a h)
    let A (h : ℝ) (x : M) : Mat₂ := fun i j => a h i j x
    let Ex (h : ℝ) (x : M) : Mat₂ := fun i j => E₀ h i j x
    let Dx (h : ℝ) (x : M) (k : Fin 2) : Mat₂ := fun i j => D h k (a h i j) x
    let ℓx (h : ℝ) (x : M) : Covector := fun i => ℓ h i x
    let ℓdx (h : ℝ) (x : M) (k : Fin 2) : Covector := fun i => D h k (ℓ h i) x
    let r₂ (h : ℝ) (i j : Fin 2) (x : M) := h * E₀ h i j x
    let r₁ (h : ℝ) (j : Fin 2) (x : M) :=
      h * correctionAdjointDriftFactor p (Ex h x) (A h x) (Dx h x) (ℓx h x) j
    let r₀ (h : ℝ) (x : M) :=
      h * correctionAdjointMassFactor p h (Ex h x) (A h x) (Dx h x) (ℓx h x) (ℓdx h x)
    ∃ U : ℝ, 0 ≤ U ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ O,
      (∀ i j, |r₂ h i j x| ≤ U*h) ∧ (∀ j, |r₁ h j x| ≤ U*h) ∧ |r₀ h x| ≤ U*h := by
  classical
  intro D E₀ A Ex Dx ℓx ℓdx r₂ r₁ r₀
  have hWin (k : σ) := exists_chartAdjointError_bound p (B k) (L k) (S k)
    hε hC hJ (fun h hh => hB k h hh) (fun h hh => hL k h hh)
  choose U hU hEst using hWin
  let U₀ := ∑ k, U k
  refine ⟨U₀,Finset.sum_nonneg fun k _ => hU k,fun h hh x hx => ?_⟩
  obtain ⟨k,y,hy,rfl⟩ := hCover h hh x hx
  let f := e h k
  have hyt : y ∈ f.target := hS h hh k hy
  have hn := f.open_target.mem_nhds hyt
  have hA : A h (f.symm y) = B k h y := by
    ext i j
    exact hBRead h hh k i j hyt
  have hEx : Ex h (f.symm y) = h⁻¹ • (B k h y - 1) := by
    ext i j
    change (a h i j (f.symm y) - (if i = j then 1 else 0)) / h =
      (h⁻¹ • (B k h y - 1) : Mat₂) i j
    have hVal : a h i j (f.symm y) = B k h y i j := hBRead h hh k i j hyt
    rw [hVal]
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.one_apply,div_eq_mul_inv]
    exact mul_comm _ _
  have hDx : Dx h (f.symm y) = fun t i j => fderiv ℝ (fun z => B k h z i j) y (Axis t 1) := by
    funext t
    ext i j
    have hEq := (hBRead h hh k i j).eventuallyEq_of_mem hn
    have hd := fderiv_developingBranch_eq_dualDerivative c hc hCov (Φ h) (hΦ h hh)
      (hImm h hh) f (he h hh k) (heInt h hh k) (a h i j) (ha h hh i j) hyt t
    rw [hEq.fderiv_eq] at hd
    simpa only [chartAxis,EuclideanSpace.basisFun_apply] using hd.symm
  have hℓx : ℓx h (f.symm y) = L k h y := by
    funext i
    exact hLRead h hh k i hyt
  have hℓdx : ℓdx h (f.symm y) = fun t i => fderiv ℝ (L k h · i) y (Axis t 1) := by
    funext t i
    have hEq := (hLRead h hh k i).eventuallyEq_of_mem hn
    have hd := fderiv_developingBranch_eq_dualDerivative c hc hCov (Φ h) (hΦ h hh)
      (hImm h hh) f (he h hh k) (heInt h hh k) (ℓ h i) (hℓ h hh i) hyt t
    rw [hEq.fderiv_eq] at hd
    simpa only [chartAxis,EuclideanSpace.basisFun_apply] using hd.symm
  obtain ⟨_,hr₂,hr₁,hr₀⟩ := hEst k h hh y hy
  have hU₀ : U k * h ≤ U₀ * h :=
    mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun t _ => hU t) (Finset.mem_univ k)) hh.1.le
  refine ⟨fun i j => ?_,fun j => ?_,?_⟩
  · change |h * Ex h (f.symm y) i j| ≤ _
    rw [hEx]
    exact (hr₂ i j).trans hU₀
  · change |h * correctionAdjointDriftFactor p (Ex h (f.symm y)) (A h (f.symm y))
      (Dx h (f.symm y)) (ℓx h (f.symm y)) j| ≤ _
    rw [hEx,hA,hDx,hℓx]
    exact (hr₁ j).trans hU₀
  · change |h * correctionAdjointMassFactor p h (Ex h (f.symm y)) (A h (f.symm y))
      (Dx h (f.symm y)) (ℓx h (f.symm y)) (ℓdx h (f.symm y))| ≤ _
    rw [hEx,hA,hDx,hℓx,hℓdx]
    exact hr₀.trans hU₀

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_intrinsicPhysicalAdjointError_bound
