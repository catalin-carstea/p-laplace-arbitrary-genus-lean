import GaussianLocalizationSurface

/-!
# Lemma 13 on the surface: fiber disks from per-point local data

`SurfaceFiberDisks` (the fiber-disk fields of `GaussianLocalizationCore`) from independent local
data at each point of the fiber `F⁻¹(0)`: by shrinking all disks to a common small radius they
become pairwise disjoint (Hausdorff separation of the finitely many fiber points and continuity
of the disk maps at `0`).

* `SurfaceFiberPointDisk` : local data at one zero `x` of `F`: a disk map `φ` (continuous on the
  closed disk, open on the open disk, values in `M°`, `φ 0 = x`), `F ∘ φ = w^D`, a continuous
  area density `J`, and the change of variables `∫_{φ(B_s)} h dμ = ∫_{B_s} J · h ∘ φ` on every
  subdisk `B_s`, `0 < s ≤ r`.
* `SurfaceFiberDisks.ofPoints` : the assembly from data at the finitely many fiber points.
-/

open Set Filter Metric MeasureTheory Function
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

variable {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- **Local data at one point `x` of the fiber `F⁻¹(0)`** (`z = f - c₀` as coordinate). -/
structure SurfaceFiberPointDisk [MeasurableSpace M] (μ : Measure M) (F : M → ℂ) (D : ℕ)
    (x : M) where
  r : ℝ
  r_pos : 0 < r
  φ : ℂ → M
  J : ℂ → ℝ
  φ_zero : φ 0 = x
  continuousOn_φ : ContinuousOn φ (closedBall 0 r)
  isOpen_image : ∀ V ⊆ ball (0 : ℂ) r, IsOpen V → IsOpen (φ '' V)
  mapsTo_φ : MapsTo φ (closedBall 0 r) ((𝓡∂ 2).interior M)
  F_comp : ∀ w ∈ ball (0 : ℂ) r, F (φ w) = w ^ D
  continuousOn_J : ContinuousOn J (closedBall 0 r)
  integral_image : ∀ s, 0 < s → s ≤ r → ∀ h : M → ℂ,
    ∫ z in φ '' ball 0 s, h z ∂μ = ∫ w in ball (0 : ℂ) s, J w • h (φ w)

/-- A common radius below all given positive radii at which the disk maps stay in prescribed
neighbourhoods of their centers. -/
theorem exists_common_radius {n : ℕ} (i₀ : Fin n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {φ : Fin n → ℂ → M} (hφ : ∀ i, ContinuousOn (φ i) (closedBall 0 (r i)))
    {V : Fin n → Set M} (hV : ∀ i, IsOpen (V i)) (hφV : ∀ i, φ i 0 ∈ V i) :
    ∃ s, 0 < s ∧ ∀ i, s ≤ r i ∧ ball (0 : ℂ) s ⊆ φ i ⁻¹' V i := by
  have hε : ∀ i, ∃ ε, 0 < ε ∧ ball (0 : ℂ) ε ⊆ φ i ⁻¹' V i := by
    intro i
    have hca : ContinuousAt (φ i) 0 :=
      (hφ i).continuousAt (closedBall_mem_nhds _ (hr i))
    exact Metric.mem_nhds_iff.1 (hca.preimage_mem_nhds ((hV i).mem_nhds (hφV i)))
  choose ε hε0 hεV using hε
  refine ⟨Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨i₀⟩) (fun i => min (ε i) (r i)), ?_, fun i => ?_⟩
  · rw [Finset.lt_inf'_iff]
    exact fun i _ => lt_min (hε0 i) (hr i)
  · have h := Finset.inf'_le (fun i => min (ε i) (r i)) (Finset.mem_univ i)
    exact ⟨h.trans (min_le_right _ _),
      (ball_subset_ball (h.trans (min_le_left _ _))).trans (hεV i)⟩

/-- **Fiber disks from per-point data.** Finitely many distinct points `x i` containing all
zeros of `F`, local data at each, and `p = x i₀` with positive density at `p`. -/
def SurfaceFiberDisks.ofPoints [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    {F : M → ℂ} {D : ℕ} {p : M} {n : ℕ} (x : Fin n → M) (hx : Injective x)
    (hzero : ∀ z, F z = 0 → ∃ i, z = x i) (d : ∀ i, SurfaceFiberPointDisk μ F D (x i))
    (i₀ : Fin n) (hp : x i₀ = p) (hJ : 0 < (d i₀).J 0) : SurfaceFiberDisks μ F D p :=
  have hsep := (finite_range x).t2_separation
  have hrad := exists_common_radius i₀ (fun i => (d i).r_pos) (fun i => (d i).continuousOn_φ)
    (fun i => (hsep.choose_spec.1 (x i)).2)
    (fun i => by rw [(d i).φ_zero]; exact (hsep.choose_spec.1 (x i)).1)
  have hs := hrad.choose_spec
  have hopen : ∀ i, IsOpen ((d i).φ '' ball 0 hrad.choose) := fun i =>
    (d i).isOpen_image _ (ball_subset_ball (hs.2 i).1) isOpen_ball
  { n := n
    U := fun i => (d i).φ '' ball 0 hrad.choose
    measurableSet_U := fun i => (hopen i).measurableSet
    disjoint_U := by
      intro i j hij
      refine Disjoint.mono ?_ ?_ (hsep.choose_spec.2 (mem_range_self i) (mem_range_self j)
        (hx.ne hij))
      · rintro _ ⟨w, hw, rfl⟩; exact (hs.2 i).2 hw
      · rintro _ ⟨w, hw, rfl⟩; exact (hs.2 j).2 hw
    r := fun _ => hrad.choose
    r_pos := fun _ => hs.1
    φ := fun i => (d i).φ
    J := fun i => (d i).J
    U_mem_nhds := fun i => (hopen i).mem_nhds ⟨0, mem_ball_self hs.1, rfl⟩
    zero_fiber := fun z hz => by
      obtain ⟨i, rfl⟩ := hzero z hz
      exact ⟨i, ((d i).φ_zero).symm⟩
    chart_integral := fun i h => (d i).integral_image _ hs.1 (hs.2 i).1 h
    F_comp := fun i w hw => (d i).F_comp w (ball_subset_ball (hs.2 i).1 hw)
    continuousOn_J := fun i => (d i).continuousOn_J.mono (closedBall_subset_closedBall (hs.2 i).1)
    continuousOn_φ := fun i => (d i).continuousOn_φ.mono (closedBall_subset_closedBall (hs.2 i).1)
    mapsTo_φ := fun i => (d i).mapsTo_φ.mono_left (closedBall_subset_closedBall (hs.2 i).1)
    i₀ := i₀
    φ_i₀ := (d i₀).φ_zero.trans hp
    J_pos := hJ }

theorem SurfaceFiberDisks.ofPoints_φ_zero [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} {F : M → ℂ} {D : ℕ} {p : M} {n : ℕ} (x : Fin n → M) (hx : Injective x)
    (hzero : ∀ z, F z = 0 → ∃ i, z = x i) (d : ∀ i, SurfaceFiberPointDisk μ F D (x i))
    (i₀ : Fin n) (hp : x i₀ = p) (hJ : 0 < (d i₀).J 0) (i : Fin n) :
    (SurfaceFiberDisks.ofPoints x hx hzero d i₀ hp hJ).φ i 0 = x i := (d i).φ_zero

theorem SurfaceFiberDisks.ofPoints_i₀ [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} {F : M → ℂ} {D : ℕ} {p : M} {n : ℕ} (x : Fin n → M) (hx : Injective x)
    (hzero : ∀ z, F z = 0 → ∃ i, z = x i) (d : ∀ i, SurfaceFiberPointDisk μ F D (x i))
    (i₀ : Fin n) (hp : x i₀ = p) (hJ : 0 < (d i₀).J 0) :
    (SurfaceFiberDisks.ofPoints x hx hzero d i₀ hp hJ).i₀ = i₀ := rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_common_radius
#print axioms PLaplaceGenus.SurfaceFiberDisks.ofPoints
#print axioms PLaplaceGenus.SurfaceFiberDisks.ofPoints_φ_zero
