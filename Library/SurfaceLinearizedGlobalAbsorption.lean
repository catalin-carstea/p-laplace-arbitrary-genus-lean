import SurfaceLinearizedInnerChartPairs
import SurfaceDirichletSchauderAbsorption

noncomputable section

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti Metric
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)

local notation "J" => SurfaceJets α c
local notation "D₀" => SurfaceDirichletJets α c
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup
local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})
local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

/-- Coordinates of the represented point in a second chart. -/
def schauderOverlapImage (i j : ι) (x : E) : E :=
  (c j).coordinates ((c i).coordinates.symm x)

/-- Quantitative change of Hessian readings from a closed chart core into a shared inner source. -/
def SurfaceSchauderOverlapControl : Prop :=
  ∀ i j, ∃ K : ℝ, 1 ≤ K ∧
    ∀ (w : D₀) (x y : (c i).coordinateClosure), dist x y ≤ 1 →
      (c i).coordinates.symm x ∈ (c j).innerSource →
      (c i).coordinates.symm y ∈ (c j).innerSource →
      let x' := schauderOverlapImage c i j x
      let y' := schauderOverlapImage c i j y
      x' ∈ (c j).coordinateClosure ∧ y' ∈ (c j).coordinateClosure ∧
      x' ∈ flatPositive (flatCoordinateL 0) (ball (c j).center.val ((c j).radius / 2)) ∧
      0 ≤ y' 0 ∧ dist x' y' ≤ K * dist x y ∧
      dist (surfaceJetSecond c (w̃ w) i x) (surfaceJetSecond c (w̃ w) i y) ≤
        K * (dist (surfaceJetSecond c (w̃ w) j x') (surfaceJetSecond c (w̃ w) j y') +
          ‖surfaceDirichletContinuousReadingsL c w‖ * dist x y ^ (α : ℝ))

/-- A short pair fits in a common inner chart at any prescribed positive coordinate scale. -/
def SurfaceSchauderShortPairCover : Prop :=
  ∀ t : ι → ℝ, (∀ j, 0 < t j) →
    ∃ δ > 0, ∀ i (x y : (c i).coordinateClosure), dist x y ≤ δ →
      ∃ j, (c i).coordinates.symm x ∈ (c j).innerSource ∧
        (c i).coordinates.symm y ∈ (c j).innerSource ∧
        dist (schauderOverlapImage c i j x) (schauderOverlapImage c i j y) ≤ t j

include coeff in
/-- Assemble the actual local estimates into the global Schauder estimate by
transporting short pairs and absorbing the outer Hölder jet norm. -/
theorem exists_surfaceLinearized_schauderEstimate_of_overlap
    (hα : 0 < α) (hα1 : α < 1) {p : ℝ} (hp : 1 < p)
    (hσ : ∀ x, 0 < σ x) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (w̃ w) hnc) i x)
    (hO : SurfaceSchauderOverlapControl (α := α) c) (hcover : SurfaceSchauderShortPairCover c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w, ‖w‖ ≤ C * (‖L w‖ + ‖surfaceDirichletContinuousReadingsL c w‖) := by
  classical
  choose K hK hKo using hO
  let Kmax := 1 + ∑ i, ∑ j, K i j
  have hKnonneg (i j : ι) : 0 ≤ K i j := zero_le_one.trans (hK i j)
  have hKmax : 1 ≤ Kmax := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hKnonneg i j)
  have hKa (i j : ι) : K i j ≤ Kmax := by
    have h₁ : K i j ≤ ∑ j', K i j' :=
      Finset.single_le_sum (f := K i) (fun j _ => hKnonneg i j) (Finset.mem_univ j)
    have h₂ : (∑ j', K i j') ≤ ∑ i', ∑ j', K i' j' :=
      Finset.single_le_sum (f := fun i => ∑ j, K i j)
        (fun i _ => Finset.sum_nonneg fun j _ => hKnonneg i j) (Finset.mem_univ i)
    exact h₁.trans (h₂.trans (le_add_of_nonneg_left zero_le_one))
  have hKpos : 0 < Kmax := zero_lt_one.trans_le hKmax
  let θ := (1 / 2 : ℝ) / (Kmax * Kmax ^ (α : ℝ))
  have hprod : 0 < Kmax * Kmax ^ (α : ℝ) :=
    mul_pos hKpos (Real.rpow_pos_of_pos hKpos _)
  have hθ : 0 < θ := div_pos (by norm_num) hprod
  have hθhalf : (Kmax * Kmax ^ (α : ℝ)) * θ = (1 / 2 : ℝ) := by
    dsimp only [θ]
    field_simp [hprod.ne']
  choose t A ht hA hpair using fun i =>
    exists_surfaceLinearized_innerChart_shortPair_estimate c hc horient coeff
      hα hα1 hp hσ z₀ hnc L hL i hθ
  obtain ⟨δ, hδ, hcommon⟩ := hcover t ht
  let Amax := ∑ i, A i
  have hAm (i : ι) : A i ≤ Amax :=
    Finset.single_le_sum (f := A) (fun i _ => hA i) (Finset.mem_univ i)
  have hAm₀ : 0 ≤ Amax := Finset.sum_nonneg fun i _ => hA i
  let B := (Kmax * Kmax ^ (α : ℝ)) * Amax + Kmax
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hprod.le hAm₀) hKpos.le
  apply exists_surfaceDirichlet_norm_le_of_near_pair_estimate c (fun w => ‖L w‖)
    (fun _ => norm_nonneg _) hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (lt_min zero_lt_one hδ)
  intro w i x y hxy
  obtain ⟨j, hx, hy, htxy⟩ := hcommon i x y (hxy.trans (min_le_right _ _))
  obtain ⟨-, -, hhalf, hnormal, hLip, hdist⟩ := hKo i j w x y (hxy.trans (min_le_left _ _)) hx hy
  let x' := schauderOverlapImage c i j x
  let y' := schauderOverlapImage c i j y
  let Hx := surfaceJetSecond c (w̃ w) i x
  let Hy := surfaceJetSecond c (w̃ w) i y
  let Qx := surfaceJetSecond c (w̃ w) j x'
  let Qy := surfaceJetSecond c (w̃ w) j y'
  let R := ‖surfaceDirichletContinuousReadingsL c w‖
  let F := ‖L w‖ + R
  let d := dist x y
  have hxH : Hx = (w.val i).val.2.2 x := by
    unfold Hx surfaceJetSecond
    rw [domainRead_of_mem _ _ x.property]
    rfl
  have hyH : Hy = (w.val i).val.2.2 y := by
    unfold Hy surfaceJetSecond
    rw [domainRead_of_mem _ _ y.property]
    rfl
  rw [← hxH, ← hyH]
  have hdist' : dist Hx Hy ≤ K i j * (dist Qx Qy + R * d ^ (α : ℝ)) := hdist
  have hD : dist x' y' ≤ Kmax * d :=
    hLip.trans (mul_le_mul_of_nonneg_right (hKa i j) dist_nonneg)
  have hpow : dist x' y' ^ (α : ℝ) ≤ Kmax ^ (α : ℝ) * d ^ (α : ℝ) := by
    rw [← Real.mul_rpow hKpos.le dist_nonneg]
    exact Real.rpow_le_rpow dist_nonneg hD α.coe_nonneg
  have hpair' : dist Qx Qy ≤ (A j * F + θ * ‖w‖) * dist x' y' ^ (α : ℝ) :=
    hpair j w x' y' hhalf hnormal htxy
  have hR : 0 ≤ R := norm_nonneg _
  have hF : 0 ≤ F := add_nonneg (norm_nonneg _) hR
  have hRF : R ≤ F := le_add_of_nonneg_left (norm_nonneg _)
  have hCj : 0 ≤ A j * F + θ * ‖w‖ :=
    add_nonneg (mul_nonneg (hA j) hF) (mul_nonneg hθ.le (norm_nonneg _))
  have hC : A j * F + θ * ‖w‖ ≤ Amax * F + θ * ‖w‖ :=
    add_le_add (mul_le_mul_of_nonneg_right (hAm j) hF) le_rfl
  have hdα : 0 ≤ d ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hKdα : 0 ≤ Kmax ^ (α : ℝ) * d ^ (α : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hKpos.le _) hdα
  calc
    dist Hx Hy ≤ K i j * (dist Qx Qy + R * d ^ (α : ℝ)) := hdist'
    _ ≤ Kmax * (dist Qx Qy + R * d ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_right (hKa i j) (add_nonneg dist_nonneg (mul_nonneg hR hdα))
    _ ≤ Kmax * ((Amax * F + θ * ‖w‖) * (Kmax ^ (α : ℝ) * d ^ (α : ℝ)) +
        F * d ^ (α : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hKpos.le
      exact add_le_add ((hpair'.trans (mul_le_mul_of_nonneg_left hpow hCj)).trans
        (mul_le_mul_of_nonneg_right hC hKdα)) (mul_le_mul_of_nonneg_right hRF hdα)
    _ = (B * F + ((Kmax * Kmax ^ (α : ℝ)) * θ) * ‖w‖) * d ^ (α : ℝ) := by
      dsimp only [B]
      ring
    _ = _ := by rw [hθhalf]

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceLinearized_schauderEstimate_of_overlap
