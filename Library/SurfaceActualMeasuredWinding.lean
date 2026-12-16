import SurfaceWindingIndexData
import SurfaceMeasuredWindingEuler

noncomputable section

set_option maxHeartbeats 4100000
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Function Set Topology TopologicalSpace TauCeti unitInterval
open scoped ContDiff Manifold InnerProductSpace BigOperators

namespace PLaplaceGenus.SurfaceExtension

open RelativelyCompactSurfaceChart
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype κ]

local instance : IsManifold 𝓘(ℝ,E₁) ∞ ((HS).boundary M) := isManifold_boundary M

private theorem exists_measuredLoop_of_positive_tangentialScale
    (j b d : C(I,ℝ))
    (hj : j 0 = j 1) (hb : b 0 = b 1) (hd : d 0 = d 1)
    (hPair : ∀ t, j t ≠ 0 ∨ b t ≠ 0)
    (hScale : ∀ t, ∃ s : ℝ, 0 < s ∧ d t = s * b t)
    {z : Circle} (γ : Path z z)
    (hγ : ∀ t, (γ t : ℂ) = Complex.mk (j t) (b t) / ‖Complex.mk (j t) (b t)‖) :
    ∃ z' : Circle, ∃ η : Path z' z',
      (∀ t, (η t : ℂ) = Complex.mk (j t) (d t) / ‖Complex.mk (j t) (d t)‖) ∧
      circleWinding η = circleWinding γ := by
  let B : C(I,ℂ) := ⟨fun t => Complex.mk (j t) (b t),Complex.equivRealProdCLM.symm.continuous.comp
    (j.continuous.prodMk b.continuous)⟩
  let D : C(I,ℂ) := ⟨fun t => Complex.mk (j t) (d t),Complex.equivRealProdCLM.symm.continuous.comp
    (j.continuous.prodMk d.continuous)⟩
  have hB : B 0 = B 1 := by change Complex.mk (j 0) (b 0) = _; rw [hj,hb]; rfl
  have hD : D 0 = D 1 := by change Complex.mk (j 0) (d 0) = _; rw [hj,hd]; rfl
  have hSegment (r t : I) : D t + (r : ℝ) • (B t - D t) ≠ 0 := by
    intro hZ
    rcases hPair t with hJ | hT
    · apply hJ
      simpa [B,D,Complex.smul_re] using congrArg Complex.re hZ
    · obtain ⟨q,hq,ht⟩ := hScale t
      have hIm : d t + (r : ℝ) * (b t - d t) = 0 := by
        simpa [B,D,Complex.smul_im] using congrArg Complex.im hZ
      rw [ht] at hIm
      have hEq : ((1-(r : ℝ))*q+(r : ℝ))*b t = 0 := by
        linarith only [hIm,show
          ((1-(r : ℝ))*q+(r : ℝ))*b t = q*b t+(r : ℝ)*(b t-q*b t) by ring]
      have hPos : 0 < (1-(r : ℝ))*q+(r : ℝ) := by
        rcases r.property.1.eq_or_lt with he | he
        · simpa [← he] using hq
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr r.property.2) hq.le) he
      exact (mul_ne_zero hPos.ne' hT) hEq
  obtain ⟨z',_,η,γ',hη,hγ',hW⟩ := complex_segment_winding_eq D B hD hB hSegment
  exact ⟨z',η,hη,hW.trans (circleWinding_eq_of_pointwise_eq γ' γ
    (fun t => Subtype.ext ((hγ' t).trans (hγ t).symm)))⟩

/-- The measured current and density-normalized tangential derivative give
the signed critical count minus Euler characteristic for the same potential. -/
theorem Data.exists_actualMeasuredWinding_eq_indexSum_sub_euler
    (d : Data M)
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M) (hcover : (⋃ i, (c i).innerSource) = univ)
    (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (o : Manifold.Orientation HS M (Fin 2))
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation k x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (k ∘ (c j).coordinates.symm) q).det)
    (lb : Manifold.OrientationLift 𝓘(ℝ,E₁) ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (e : κ → Circle → ((HS).boundary M))
    (heinj : ∀ i, Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hecover : (⋃ i, range (e i)) = univ)
    (hesmooth : ∀ i, ContMDiff 𝓘(ℝ,E₁) 𝓘(ℝ,E₁) 2 (e i))
    (hpos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y)
    {n₀ : κ → Circle} (n : ∀ i, Path (n₀ i) (n₀ i))
    (hn : ∀ i (t : I),
      let x := e i (standardBoundaryCircle t)
      ∀ v : TangentSpace (𝓡 1) x,
        ⟪(n i t : ℂ),euclideanTwoToComplex (mfderiv HS (𝓡 2) k x
          (mfderiv (𝓡 1) HS (Subtype.val : (HS).boundary M → M) x v))⟫_ℝ = 0)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (hOff : ContMDiffOn HS IR 3 f {x | x ∈ (HS).interior M ∧ mfderiv HS IR f x ≠ 0})
    (hB : ∀ x ∈ (HS).boundary M, mfderiv HS IR f x ≠ 0)
    (v : ι → E → ℝ)
    (hv : ∀ j, ContDiffOn ℝ 1 (v j) (c j).domain ∧
      EqOn f (v j ∘ (c j).coordinates) ((c j).source ∩ (HS).interior M) ∧
      ∀ q ∈ (c j).domain, chartDifferential (v j) q = 0 →
        HasNegativeChartCriticalIndex ((c j).domain : Set E) (v j) q)
    (j a b dt : κ → C(I,ℝ))
    (hj : ∀ i, j i 0 = j i 1) (ha : ∀ i, a i 0 = a i 1)
    (hb : ∀ i, b i 0 = b i 1) (hdt : ∀ i, dt i 0 = dt i 1)
    (hSgn : ∀ i t, b i t ≠ 0 ∨ 0 < j i t * a i t)
    (hScale : ∀ i t, ∃ s : ℝ, 0 < s ∧ dt i t = s * b i t)
    (hFrame : ∀ i (t : I), surfaceDevelopingCovector k f (e i (standardBoundaryCircle t)) =
      (n i t : ℂ) * Complex.mk (a i t) (b i t)) :
    ∃ (critical : Finset M) (index : M → ℤ) (hCW : FiniteCWType M)
      (z : κ → Circle) (m : ∀ i, Path (z i) (z i)),
      (∀ x, x ∈ critical ↔ mfderiv HS IR f x = 0) ∧
      (∀ x ∈ critical, index x < 0) ∧
      (∀ i t, (m i t : ℂ) = Complex.mk (j i t) (dt i t) / ‖Complex.mk (j i t) (dt i t)‖) ∧
      (∑ i, circleWinding (m i)) = (∑ x ∈ critical, index x) - @eulerChar M _ hCW := by
  classical
  let F := surfaceDevelopingCovector k f
  have hImm (x : M) := (hko x).isInvertible_mfderiv.injective
  have hZero (x : M) : F x = 0 ↔ mfderiv HS IR f x = 0 := surfaceDevelopingCovector_eq_zero_iff k hImm f x
  obtain ⟨hF,hFin,hInt,hReg,index,hNeg,hIndex⟩ :=
    exists_surfaceWindingIndexData c hc hcover k hk o hko hRef f hf hOff hB v hv
  let := hFin.fintype
  obtain ⟨hCW,z,m,hm,hW⟩ := d.exists_measuredWinding_eq_indexSum_sub_euler_of_field
    o lb hlb k hk hko e heinj hedisj hecover hesmooth hpos n hn F hF hReg hFin hInt
    index hIndex j a b hj ha hb hSgn hFrame
  have hPair (i : κ) (t : I) : j i t ≠ 0 ∨ b i t ≠ 0 :=
    (hSgn i t).elim Or.inr (fun h => Or.inl (left_ne_zero_of_mul h.ne'))
  choose z' m' hm' hW' using fun i =>
    exists_measuredLoop_of_positive_tangentialScale (j i) (b i) (dt i)
      (hj i) (hb i) (hdt i) (hPair i) (hScale i) (m i) (hm i)
  let S := hFin.toFinset
  refine ⟨S,index,hCW,z',m',fun x => ?_,fun x hx => ?_,hm',?_⟩
  · exact hFin.mem_toFinset.trans (hZero x)
  · exact hNeg x (hFin.mem_toFinset.mp hx)
  calc
    (∑ i, circleWinding (m' i)) = ∑ i, circleWinding (m i) := Finset.sum_congr rfl (fun i _ => hW' i)
    _ = _ := hW.trans (congrArg (fun k : ℤ => k - @eulerChar M _ hCW) ?_)
  symm
  exact Finset.sum_subtype S (fun x => hFin.mem_toFinset) index

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_actualMeasuredWinding_eq_indexSum_sub_euler
