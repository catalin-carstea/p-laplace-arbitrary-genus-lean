import SurfaceMetricCoefficientSpace
import SurfaceJetsFromSmooth

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti
open scoped ContDiff Manifold NNReal Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem contDiffOn_euclideanJacobian_entry {s : Set E} {n : ℕ∞ω}
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ n A s) (i j : Fin 2) :
    ContDiffOn ℝ n (fun x => euclideanJacobian (A x) i j) s := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.apply ℝ E (e j))
  apply (L.contDiff.comp_contDiffOn hA).congr
  intro x _
  change euclideanJacobian (A x) i j = (A x (e j)) i
  simp only [euclideanJacobian, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

omit [Fintype ι] in
/-- Smooth developing charts give smooth closed-core entries of the induced
flat metric. Equality on the open chart extends to its closed core. -/
theorem contDiffOn_flatImmersionMetric_core_infty
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (F : M → E) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ F)
    (G : Mat₂) (g : SurfaceMetricInCharts c)
    (hg : ∀ i q, q ∈ (c i).domain →
      let P := euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)
      g.coeff i q = Pᵀ * G * P) (i : ι) (j k : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => g.coeff i x j k) (c i).coordinateClosure := by
  let s := (c i).coordinateClosure
  let f : E → E := F ∘ (c i).coordinates.symm
  have hfs : ContDiffOn ℝ ∞ f s := contDiffOn_coordinateClosure_infty_of_contMDiff c hc hF i
  have hs : Convex ℝ s := by
    rw [show s = (c i).coordinateClosure from rfl, (c i).coordinateClosure_eq_closure_domain (hc i)]
    exact (c i).convex_domain.closure
  have hi : (interior s).Nonempty := by
    rw [show s = (c i).coordinateClosure from rfl, (c i).interior_coordinateClosure_eq_domain (hc i)]
    exact (c i).domain_nonempty
  let P (x : E) := euclideanJacobian (fderivWithin ℝ f s x)
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f s) s :=
    hfs.fderivWithin (uniqueDiffOn_convex hs hi) (by simp)
  have hP (l m : Fin 2) : ContDiffOn ℝ ∞ (fun x => P x l m) s :=
    contDiffOn_euclideanJacobian_entry hd l m
  have hQ : ContDiffOn ℝ ∞ (fun x => ((P x)ᵀ * G * P x) j k) s := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum (fun l _ =>
      (ContDiffOn.sum (fun m _ => (hP m j).mul contDiffOn_const)).mul (hP l k))
  have hEq : EqOn (fun x => g.coeff i x j k) (fun x => ((P x)ᵀ * G * P x) j k) (c i).domain := by
    intro x hx
    have hn : s ∈ 𝓝 x :=
      mem_of_superset ((c i).domain.isOpen.mem_nhds hx) ((c i).domain_subset_coordinateClosure (hc i))
    change g.coeff i x j k = ((P x)ᵀ * G * P x) j k
    rw [hg i x hx]
    simp only [P, fderivWithin_of_mem_nhds hn, f]
  have hEval : Continuous (fun M : Mat₂ => M j k) :=
    (continuous_apply k).comp (continuous_apply j)
  have hC : ContinuousOn (fun x => g.coeff i x j k) s :=
    hEval.comp_continuousOn (g.continuousOn i)
  exact hQ.congr (hEq.of_subset_closure hC hQ.continuousOn
    ((c i).domain_subset_coordinateClosure (hc i))
    ((c i).coordinateClosure_eq_closure_domain (hc i)).le)

omit [Fintype ι] in
/-- The smooth induced metric supplies the order-two coefficient readings. -/
theorem contDiffOn_flatImmersionMetric_core
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (F : M → E) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ F)
    (G : Mat₂) (g : SurfaceMetricInCharts c)
    (hg : ∀ i q, q ∈ (c i).domain →
      let P := euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)
      g.coeff i q = Pᵀ * G * P) (i : ι) (j k : Fin 2) :
    ContDiffOn ℝ 2 (fun x => g.coeff i x j k) (c i).coordinateClosure :=
  (contDiffOn_flatImmersionMetric_core_infty c hc F hF G g hg i j k).of_le (by simp)

omit [Fintype ι] in
/-- The induced developing metric belongs to the actual atlas parameter
space used in the fixed-trace perturbation argument. -/
theorem exists_surfaceFlatMetricCoefficientJets
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {α : ℝ≥0} (hα : α ≤ 1)
    (F : M → E) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ F)
    (G : Mat₂) (g : SurfaceMetricInCharts c)
    (hg : ∀ i q, q ∈ (c i).domain →
      let P := euclideanJacobian (fderiv ℝ (F ∘ (c i).coordinates.symm) q)
      g.coeff i q = Pᵀ * G * P) :
    ∃ A : surfaceMetricCoefficientSpace c α, ∀ i (x : (c i).coordinateClosure),
      metricCoefficientAtL c α i x A.val = g.coeff i x :=
  exists_surfaceMetricCoefficient_of_contDiffOn c α hc hα g
    (fun i j k => contDiffOn_flatImmersionMetric_core c hc F hF G g hg i j k)

#print axioms exists_surfaceFlatMetricCoefficientJets

end PLaplaceGenus.DirichletHolder
