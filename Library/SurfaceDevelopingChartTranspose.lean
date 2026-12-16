import SurfaceDevelopingChartDistribution
import Proof.WolffCoframeAdjoint

noncomputable section

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold BigOperators Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] {O : Set M}

local notation "V" => (SurfaceCompactSmoothTests O)

private def surfaceTestWeightedRead
    (κ : M → E) (C : RelativelyCompactSurfaceChart M) (q : E) : V →ₗ[ℝ] ℝ where
  toFun f := surfaceDevelopingAreaDensity κ C q * f.val (C.coordinates.symm q)
  map_add' f g := mul_add ..
  map_smul' s f := by
    change _ * (s * f.val _) = s * (_ * f.val _)
    ring

private theorem tsupport_surfaceSmoothMultiplyTestEnd_subset
    (f : V) (a : M → ℝ) (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a) :
    tsupport (surfaceSmoothMultiplyTestEnd a ha f).val ⊆ tsupport f.val :=
  tsupport_mul_subset_right (f := a) (g := f.val)

variable {ι : Type*} [T2Space M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)
local notation "mulTest" => (surfaceSmoothMultiplyTestEnd (O := O))

/-- The surface formal transpose with the derivatives placed to the left
of the coefficient multipliers. -/
def surfaceDevelopingTransposeEnd
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a i j))
    (hb : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (b i))
    (hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d) : Module.End ℝ V :=
  (∑ i, ∑ j, D j * D i * mulTest (a i j) (ha i j)) -
    (∑ j, D j * mulTest (b j) (hb j)) + mulTest d hd

/-- The Lebesgue transpose of the surface frame operator in one chart.
Each chart divergence here has the sign of the positive divergence. -/
def surfaceDevelopingChartTranspose (C : RelativelyCompactSurfaceChart M)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (η : E → ℝ) (q : E) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, surfaceDevelopingChartDiv κ C j
    (surfaceDevelopingChartDiv κ C i (fun y => a i j (C.coordinates.symm y) * η y)) q) -
    (∑ i : Fin 2, surfaceDevelopingChartDiv κ C i (fun y => b i (C.coordinates.symm y) * η y) q) +
    d (C.coordinates.symm q) * η q

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceDevelopingChartTranspose_eq_zero_of_notMem_tsupport
    (C : RelativelyCompactSurfaceChart M)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    {η : E → ℝ} {q : E} (hq : q ∉ tsupport η) :
    surfaceDevelopingChartTranspose κ C a b d η q = 0 := by
  have hZ : η =ᶠ[𝓝 q] (0 : E → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hq
  have hd (i : Fin 2) : surfaceDevelopingChartDiv κ C i (0 : E → ℝ) = 0 := by
    funext y
    simp [surfaceDevelopingChartDiv, coordinateDivergence_eq_sum]
  have hI (i : Fin 2) (u : E → ℝ) :
      surfaceDevelopingChartDiv κ C i (fun x => u x * η x) =ᶠ[𝓝 q] (0 : E → ℝ) := by
    filter_upwards [hZ.eventually_nhds] with y hy
    have hy' : (fun x => u x * η x) =ᶠ[𝓝 y] (0 : E → ℝ) := hy.mono fun x hx => by
      change η x = 0 at hx
      change u x * η x = 0
      rw [hx, mul_zero]
    rw [surfaceDevelopingChartDiv_congr κ C hy', hd]
  have h₂ (i j : Fin 2) :
      surfaceDevelopingChartDiv κ C j
        (surfaceDevelopingChartDiv κ C i (fun x => a i j (C.coordinates.symm x) * η x)) q = 0 := by
    rw [surfaceDevelopingChartDiv_congr κ C (hI i _), hd]
    rfl
  have h₁ (i : Fin 2) :
      surfaceDevelopingChartDiv κ C i (fun x => b i (C.coordinates.symm x) * η x) q = 0 :=
    (hI i _).eq_of_nhds
  simp only [surfaceDevelopingChartTranspose, h₂, h₁, Finset.sum_const_zero, sub_zero,
    zero_add, image_eq_zero_of_notMem_tsupport hq, mul_zero]

theorem tsupport_surfaceDevelopingTransposeEnd_subset
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a i j))
    (hb : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (b i))
    (hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d) (f : V) :
    tsupport (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd f).val ⊆
      tsupport f.val := by
  let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd
  apply closure_minimal _ (isClosed_tsupport f.val)
  intro x hx
  by_contra hn
  have hD (i : Fin 2) (g : V) :
      tsupport (D i g).val ⊆ tsupport g.val :=
    tsupport_surfaceDevelopingDualDerivative_subset κ i g.val
  have hTerm (i j : Fin 2) :
      (D j (D i (mulTest (a i j) (ha i j) f))).val x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hn (tsupport_surfaceSmoothMultiplyTestEnd_subset f (a i j) (ha i j) (hD i _ (hD j _ h)))
  have hDrift (j : Fin 2) : (D j (mulTest (b j) (hb j) f)).val x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h =>
      hn (tsupport_surfaceSmoothMultiplyTestEnd_subset f (b j) (hb j) (hD j _ h))
  have hValue : (mulTest d hd f).val x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_surfaceSmoothMultiplyTestEnd_subset f d hd h)
  let eval : V →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) x).comp (SurfaceCompactSmoothTests O).subtype
  have hzero : eval (P f) = 0 := by
    dsimp only [P, surfaceDevelopingTransposeEnd]
    rw [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
    change (∑ i, ∑ j, (D j (D i (mulTest (a i j) (ha i j) f))).val x) -
      (∑ j, (D j (mulTest (b j) (hb j) f)).val x) + (mulTest d hd f).val x = _
    simp [hTerm, hDrift, hValue]
  exact hx hzero

/-- Density times the surface transpose agrees pointwise with the
Lebesgue transpose in the single physical chart. -/
theorem surfaceDevelopingTransposeEnd_density_read
    (j : ι) (hdet : ∀ q ∈ (c j).domain,
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a i j))
    (hb : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (b i))
    (hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d) (f : V) (η : E → ℝ)
    (hη : EqOn (fun q => surfaceDevelopingAreaDensity κ (c j) q *
      f.val ((c j).coordinates.symm q)) η (c j).domain) :
    EqOn (fun q => surfaceDevelopingAreaDensity κ (c j) q *
      (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd f).val
        ((c j).coordinates.symm q))
      (surfaceDevelopingChartTranspose κ (c j) a b d η) (c j).domain := by
  let C := c j
  let R := surfaceTestWeightedRead (O := O) κ C
  let L := surfaceDevelopingChartDiv κ C
  have hRead (k : Fin 2) (g : V) {q : E} (hq : q ∈ C.domain) :
      R q (D k g) = L k (fun x => R x g) q :=
    (surfaceDevelopingChartDiv_density_read κ hκ hImm C (hc j) hdet g.property.1 k hq).symm
  have hN (q : E) (hq : q ∈ C.domain) : (C.domain : Set E) ∈ 𝓝 q :=
    C.domain.isOpen.mem_nhds hq
  have hCoeff (u : M → ℝ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
      {q : E} (hq : q ∈ C.domain) :
      R q (mulTest u hu f) = u (C.coordinates.symm q) * η q := by
    rw [← hη hq]
    change surfaceDevelopingAreaDensity κ C q * (u (C.coordinates.symm q) * f.val (C.coordinates.symm q)) =
      u (C.coordinates.symm q) * (surfaceDevelopingAreaDensity κ C q * f.val (C.coordinates.symm q))
    ring
  have hDrift (k : Fin 2) (u : M → ℝ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
      {q : E} (hq : q ∈ C.domain) :
      R q (D k (mulTest u hu f)) = L k (fun x => u (C.coordinates.symm x) * η x) q := by
    rw [hRead k _ hq]
    apply surfaceDevelopingChartDiv_congr
    filter_upwards [hN q hq] with x hx
    exact hCoeff u hu hx
  have hPrincipal (i k : Fin 2) {q : E} (hq : q ∈ C.domain) :
      R q (D k (D i (mulTest (a i k) (ha i k) f))) =
        L k (L i (fun x => a i k (C.coordinates.symm x) * η x)) q := by
    rw [hRead k _ hq]
    apply surfaceDevelopingChartDiv_congr
    filter_upwards [hN q hq] with x hx
    exact hDrift i (a i k) (ha i k) hx
  intro q hq
  change R q (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd f) =
    surfaceDevelopingChartTranspose κ C a b d η q
  dsimp only [surfaceDevelopingTransposeEnd, surfaceDevelopingChartTranspose]
  rw [LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum, map_sum]
  simp only [LinearMap.sum_apply, map_sum, mul_apply_eq_comp, hPrincipal _ _ hq,
    hDrift _ _ _ hq, hCoeff _ _ hq]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.tsupport_surfaceDevelopingTransposeEnd_subset
#print axioms PLaplaceGenus.surfaceDevelopingTransposeEnd_density_read
