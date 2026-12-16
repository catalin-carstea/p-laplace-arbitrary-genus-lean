import WeightedGradientGraph
import L2CutoffDensity
import Mathlib.Analysis.Normed.Lp.PiLp

open Filter MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace PLaplaceGenus

variable {X E F V H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A pointwise field relation between two ambient spaces. The second coordinate
specifies the actual Lp output, so the field need not be bounded. -/
def lpFieldGraph (D : V →L[ℝ] Lp E p μ) (P : H →L[ℝ] Lp F p μ)
    (A : X → E →L[ℝ] F) : Submodule ℝ (V × H) where
  carrier := {z | ∀ᵐ x ∂μ, A x (D z.1 x) = P z.2 x}
  zero_mem' := by
    change ∀ᵐ x ∂μ, A x (D 0 x) = P 0 x
    rw [map_zero, map_zero]
    filter_upwards [Lp.coeFn_zero E p μ, Lp.coeFn_zero F p μ] with x h₁ h₂
    rw [h₁, h₂, Pi.zero_apply, Pi.zero_apply, map_zero]
  add_mem' {u v} hu hv := by
    change ∀ᵐ x ∂μ, A x (D (u.1 + v.1) x) = P (u.2 + v.2) x
    rw [map_add, map_add]
    filter_upwards [hu, hv, Lp.coeFn_add (D u.1) (D v.1), Lp.coeFn_add (P u.2) (P v.2)]
      with x hu hv hd hp
    rw [hd, hp, Pi.add_apply, Pi.add_apply, map_add, hu, hv]
  smul_mem' c u hu := by
    change ∀ᵐ x ∂μ, A x (D (c • u.1) x) = P (c • u.2) x
    rw [map_smul, map_smul]
    filter_upwards [hu, Lp.coeFn_smul c (D u.1), Lp.coeFn_smul c (P u.2)]
      with x hu hd hp
    rw [hd, hp, Pi.smul_apply, Pi.smul_apply, map_smul, hu]

@[simp] theorem mem_lpFieldGraph (D : V →L[ℝ] Lp E p μ) (P : H →L[ℝ] Lp F p μ)
    (A : X → E →L[ℝ] F) (z : V × H) :
    z ∈ lpFieldGraph D P A ↔ ∀ᵐ x ∂μ, A x (D z.1 x) = P z.2 x :=
  Iff.rfl

/-- Multiplication by a possibly unbounded field lies in Lp exactly when
its graph has a second coordinate. -/
theorem exists_lpFieldGraph_iff_memLp (D : V →L[ℝ] Lp E p μ) (A : X → E →L[ℝ] F) (v : V) :
    (∃ y, (v, y) ∈ lpFieldGraph D (ContinuousLinearMap.id ℝ (Lp F p μ)) A) ↔
      MemLp (fun x => A x (D v x)) p μ := by
  constructor
  · rintro ⟨y, hy⟩
    have heq : (fun x => A x (D v x)) =ᵐ[μ] y := (mem_lpFieldGraph _ _ _ _).mp hy
    exact (memLp_congr_ae heq.symm).mp (Lp.memLp y)
  · intro hy
    exact ⟨hy.toLp _, (mem_lpFieldGraph _ _ _ _).mpr (MemLp.coeFn_toLp hy).symm⟩

/-- Bounded norm masks test the graph identity. Their countable union
covers the space, including when the original field is only measurable a.e. -/
theorem lpFieldGraph_localRestrictions (D : V →L[ℝ] Lp E p μ) (P : H →L[ℝ] Lp F p μ)
    (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) :
    ∃ (U : ℕ → V →L[ℝ] Lp F p μ) (W : ℕ → H →L[ℝ] Lp F p μ),
      ∀ z, z ∈ lpFieldGraph D P A ↔ ∀ n, U n z.1 = W n z.2 := by
  classical
  let A₀ := hA.mk A
  let S (n : ℕ) : Set X := {x | ‖A₀ x‖ ≤ (n : ℝ)}
  have hS (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le hA.stronglyMeasurable_mk.norm.measurable measurable_const
  have hB (n : ℕ) : ∀ᵐ x ∂μ, ‖(S n).indicator A x‖ ≤ ((n : ℝ≥0) : ℝ) := by
    filter_upwards [hA.ae_eq_mk] with x hx
    by_cases h : x ∈ S n
    · rw [indicator_of_mem h, hx]
      exact_mod_cast h
    · rw [indicator_of_notMem h, norm_zero]
      positivity
  let U (n : ℕ) := (lpFieldMap ((S n).indicator A) (hA.indicator (hS n)) n (hB n)).comp D
  let W (n : ℕ) := (lpMaskL (hS n)).comp P
  have hU (n : ℕ) (v : V) : U n v =ᵐ[μ] fun x => (S n).indicator A x (D v x) :=
    lpFieldMap_ae ((S n).indicator A) (hA.indicator (hS n)) n (hB n) (D v)
  have hW (n : ℕ) (y : H) : W n y =ᵐ[μ] (S n).indicator (fun x => P y x) :=
    lpMask_ae (P y) (hS n)
  refine ⟨U, W, fun z => ?_⟩
  have hiff (n : ℕ) :
      U n z.1 = W n z.2 ↔ ∀ᵐ x ∂μ, x ∈ S n → A x (D z.1 x) = P z.2 x := by
    constructor
    · intro h
      have hW' := hW n z.2
      rw [← h] at hW'
      filter_upwards [hU n z.1, hW'] with x hu hw hx
      exact (by simpa only [indicator_of_mem hx] using hu.symm.trans hw)
    · intro h
      apply Lp.ext
      filter_upwards [hU n z.1, hW n z.2, h] with x hu hw hx
      rw [hu, hw]
      by_cases hm : x ∈ S n
      · simpa only [indicator_of_mem hm] using hx hm
      · simp only [indicator_of_notMem hm, _root_.zero_apply]
  rw [mem_lpFieldGraph]
  simp_rw [hiff]
  constructor
  · intro h n
    exact h.mono fun _ hx _ => hx
  · intro h
    filter_upwards [ae_all_iff.mpr h] with x hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖A₀ x‖
    exact hx n hn

/-- Closedness of the graph of pointwise multiplication, including after
pulling both sides back by bounded linear maps. -/
theorem isClosed_lpFieldGraph (D : V →L[ℝ] Lp E p μ) (P : H →L[ℝ] Lp F p μ)
    (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) :
    IsClosed (lpFieldGraph D P A : Set (V × H)) := by
  obtain ⟨U, W, hmem⟩ := lpFieldGraph_localRestrictions D P A hA
  have h := isClosed_weightedGradient_graph (⊤ : Submodule ℝ V) (by simp) U W
  convert h using 1
  ext z
  change z ∈ lpFieldGraph D P A ↔ z.1 ∈ (⊤ : Submodule ℝ V) ∧ ∀ n, U n z.1 = W n z.2
  simpa only [Submodule.mem_top, true_and] using hmem z

/-- The graph assembled from a family of chart multiplication identities.
The ambient target can be a Hilbert product with bounded chart projections. -/
def lpFieldFamilyGraph {ι : Type*} (ν : ι → Measure X)
    (D : ∀ i, V →L[ℝ] Lp E p (ν i)) (P : ∀ i, H →L[ℝ] Lp F p (ν i))
    (A : ι → X → E →L[ℝ] F) : Submodule ℝ (V × H) :=
  ⨅ i, lpFieldGraph (D i) (P i) (A i)

@[simp] theorem mem_lpFieldFamilyGraph {ι : Type*} (ν : ι → Measure X)
    (D : ∀ i, V →L[ℝ] Lp E p (ν i)) (P : ∀ i, H →L[ℝ] Lp F p (ν i))
    (A : ι → X → E →L[ℝ] F) (z : V × H) :
    z ∈ lpFieldFamilyGraph ν D P A ↔ ∀ i, ∀ᵐ x ∂ν i, A i x (D i z.1 x) = P i z.2 x := by
  simp only [lpFieldFamilyGraph, Submodule.mem_iInf, mem_lpFieldGraph]

theorem isClosed_lpFieldFamilyGraph {ι : Type*} (ν : ι → Measure X)
    (D : ∀ i, V →L[ℝ] Lp E p (ν i)) (P : ∀ i, H →L[ℝ] Lp F p (ν i))
    (A : ι → X → E →L[ℝ] F) (hA : ∀ i, AEStronglyMeasurable (A i) (ν i)) :
    IsClosed (lpFieldFamilyGraph ν D P A : Set (V × H)) := by
  convert isClosed_iInter (fun i => isClosed_lpFieldGraph (D i) (P i) (A i) (hA i)) using 1
  ext z
  simp only [SetLike.mem_coe, mem_iInter, mem_lpFieldFamilyGraph, mem_lpFieldGraph]

/-- A finite family of Lp outputs determines a unique element of the
product graph. This applies in particular to a product of L² spaces. -/
theorem existsUnique_lpFieldFamilyGraph_iff_memLp {ι : Type*} [Fintype ι]
    (ν : ι → Measure X) (D : ∀ i, V →L[ℝ] Lp E p (ν i))
    (A : ι → X → E →L[ℝ] F) (v : V) :
    (∃! y, (v, y) ∈ lpFieldFamilyGraph ν D
      (PiLp.proj 2 (fun i => Lp F p (ν i))) A) ↔
      ∀ i, MemLp (fun x => A i x (D i v x)) p (ν i) := by
  constructor
  · rintro ⟨y, hy, _⟩ i
    have heq : (fun x => A i x (D i v x)) =ᵐ[ν i] y i :=
      (mem_lpFieldFamilyGraph _ _ _ _ _).mp hy i
    exact (memLp_congr_ae heq.symm).mp (Lp.memLp (y i))
  · intro h
    let y : PiLp 2 (fun i => Lp F p (ν i)) := WithLp.toLp 2 (fun i => (h i).toLp _)
    have hy (i : ι) : (fun x => A i x (D i v x)) =ᵐ[ν i] y i := (MemLp.coeFn_toLp (h i)).symm
    refine ⟨y, (mem_lpFieldFamilyGraph _ _ _ _ _).mpr hy, ?_⟩
    intro z hz
    apply WithLp.ofLp_injective 2
    funext i
    apply Lp.ext
    have hz' : (fun x => A i x (D i v x)) =ᵐ[ν i] z i :=
      (mem_lpFieldFamilyGraph _ _ _ _ _).mp hz i
    exact hz'.symm.trans (hy i)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_lpFieldGraph_iff_memLp
#print axioms PLaplaceGenus.lpFieldGraph_localRestrictions
#print axioms PLaplaceGenus.isClosed_lpFieldGraph
#print axioms PLaplaceGenus.isClosed_lpFieldFamilyGraph
#print axioms PLaplaceGenus.existsUnique_lpFieldFamilyGraph_iff_memLp
