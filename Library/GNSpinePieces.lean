import GNSpineFaces

/-!
# Spines, II: private points from private pieces, and smooth roses

For the loops of `GNChain.P5LoopTopology` built from an embedded graph, each loop owns a whole
*private piece* (a cotree edge, or a petal of a rose): a smooth piece, regular on `(0,1)`,
whose interior points are met by no other piece and only once by itself. This file turns such a
piece into the two private regular points demanded by `P5LoopTopology`.

* `exists_privatePoints_of_privatePieces`: one private regular piece per loop gives the
  `κ, τ` data of `P5LoopTopology` (at the parameters `1/3` and `2/3`).
* `GNChain.p5LoopTopology_of_privatePieces`: `P5LoopTopology` from generating smooth-piece loops
  with one private regular piece each and no holes.
* `GNChain.SmoothRose d b`: a finite family of smooth petals at one point of the punctured
  double, regular and embedded on `(0,1)`, disjoint away from the base point, generating `π₁`,
  whose union has no holes (a smooth spine); `GNChain.p5LoopTopology_of_smoothRose`.
-/

noncomputable section
open Set Function Topology TauCeti
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X]

/-- **Two private points from one private piece.** If each loop `i` owns a piece `c i`, regular
on `(0,1)`, whose interior points are met by no other piece and only once by itself on `[0,1]`,
then the parameters `1/3, 2/3` on these pieces are private regular points as required by
`GNChain.P5LoopTopology`. -/
theorem exists_privatePoints_of_privatePieces {ι : Type*} {n : ι → ℕ}
    {z : ∀ i, Fin (n i + 1) → X} (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
    (c : ∀ i, Fin (n i))
    (hreg : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, Manifold.curveVelocity I₂ (Q i (c i)).extend t ≠ 0)
    (hpriv : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j k, ∀ t ∈ Icc (0 : ℝ) 1,
      (Q j k).extend t = (Q i (c i)).extend s → (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨i, c i⟩ ∧ t = s) :
    ∃ (κ : ∀ a : ι × Fin 2, Fin (n a.1)) (τ : ι × Fin 2 → ℝ),
      (∀ a, τ a ∈ Ioo (0 : ℝ) 1) ∧
      (∀ a, Manifold.curveVelocity I₂ (Q a.1 (κ a)).extend (τ a) ≠ 0) ∧
      (∀ a j k, ∀ t ∈ Icc (0 : ℝ) 1,
        (Q j k).extend t = (Q a.1 (κ a)).extend (τ a) →
          (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨a.1, κ a⟩ ∧ t = τ a) ∧
      Injective (fun a => (Q a.1 (κ a)).extend (τ a)) := by
  let τ : ι × Fin 2 → ℝ := fun a => if a.2 = 0 then 1 / 3 else 2 / 3
  have hτ : ∀ a, τ a ∈ Ioo (0 : ℝ) 1 := by
    intro a
    simp only [τ]
    split_ifs <;> constructor <;> norm_num
  refine ⟨fun a => c a.1, τ, hτ, fun a => hreg a.1 (τ a) (hτ a),
    fun a j k t ht h => hpriv a.1 (τ a) (hτ a) j k t ht h, ?_⟩
  rintro ⟨i, m⟩ ⟨j, m'⟩ h
  have hmem : τ (i, m) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hτ (i, m))
  obtain ⟨h1, h2⟩ := hpriv j (τ (j, m')) (hτ (j, m')) i (c i) (τ (i, m)) hmem h
  have hij : i = j := congrArg Sigma.fst h1
  subst hij
  refine Prod.ext rfl ?_
  simp only [τ] at h2
  fin_cases m <;> fin_cases m' <;> simp_all <;> norm_num at h2

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **`P5LoopTopology` from private pieces.** Generating smooth-piece loops at one base point,
each owning one private piece that is regular on `(0,1)`, whose pieces have a union without
holes. -/
theorem p5LoopTopology_of_privatePieces (d : Data M) (b : Boundary M) (o : Punctured d b)
    (ι : Type v) [Fintype ι] (n : ι → ℕ) (z : ∀ i, Fin (n i + 1) → Punctured d b)
    (h₀ : ∀ i, z i 0 = o) (h₁ : ∀ i, z i (Fin.last (n i)) = o)
    (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
    (hQ : ∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Q i k).extend)
    (hgen : Subgroup.closure (range (fun i => FundamentalGroup.fromPath
      ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤)
    (c : ∀ i, Fin (n i))
    (hreg : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, Manifold.curveVelocity I₂ (Q i (c i)).extend t ≠ 0)
    (hpriv : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ j k, ∀ t ∈ Icc (0 : ℝ) 1,
      (Q j k).extend t = (Q i (c i)).extend s → (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨i, c i⟩ ∧ t = s)
    (hholes : NoHoles (⋃ i, ⋃ k, range (Q i k))) : P5LoopTopology d b := by
  obtain ⟨κ, τ, hτ, hr, honce, hinj⟩ := exists_privatePoints_of_privatePieces Q c hreg hpriv
  exact ⟨o, ι, inferInstance, n, z, h₀, h₁, Q, hQ, hgen, κ, τ, hτ, hr, honce, hinj, hholes⟩

/-- **A smooth rose spine** in the punctured double: finitely many smooth petals at `o`, regular
on `(0,1)`, each meeting the whole family at an interior parameter only there, generating `π₁`,
whose union has no holes. -/
def SmoothRose (d : Data M) (b : Boundary M) : Prop :=
  ∃ (o : Punctured d b) (ι : Type v) (_ : Fintype ι) (P : ι → Path o o),
    (∀ i, ContMDiff 𝓘(ℝ) I₂ ∞ (P i).extend) ∧
    (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, Manifold.curveVelocity I₂ (P i).extend t ≠ 0) ∧
    (∀ i j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (P j).extend t = (P i).extend s → i = j ∧ t = s) ∧
    Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦P i⟧)) = ⊤ ∧
    NoHoles (⋃ i, range (P i))

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **A smooth rose spine gives the loop topology of P5**: each petal is a one-piece loop and
its own private piece. -/
theorem p5LoopTopology_of_smoothRose (d : Data M) (b : Boundary M) (h : SmoothRose d b) :
    P5LoopTopology d b := by
  obtain ⟨o, ι, hι, P, hP, hreg, hpriv, hgen, hholes⟩ := h
  let z : ∀ i : ι, Fin (1 + 1) → Punctured d b := fun _ _ => o
  let Q : ∀ i (k : Fin 1), Path (z i k.castSucc) (z i k.succ) := fun i _ => P i
  have hcat : ∀ i, FundamentalGroup.fromPath
      ⟦(Path.concat (z i) (Q i)).cast (rfl : o = z i 0).symm.symm
        (rfl : o = z i (Fin.last 1)).symm.symm⟧ = FundamentalGroup.fromPath ⟦P i⟧ := by
    intro i
    congr 1
    exact Quotient.sound (Path.Homotopic.concat_one (z i) (Q i))
  refine p5LoopTopology_of_privatePieces d b o ι (fun _ => 1) z (fun _ => rfl) (fun _ => rfl) Q
    (fun i _ => hP i) ?_ (fun _ => 0) (fun i => hreg i) ?_ ?_
  · simpa only [hcat] using hgen
  · intro i s hs j k t ht he
    obtain ⟨rfl, rfl⟩ := hpriv i j s hs t ht he
    refine ⟨?_, rfl⟩
    rw [Subsingleton.elim k 0]
  · have e : ∀ i, (⋃ k : Fin ((fun _ : ι => 1) i), range (Q i k)) = range (P i) :=
      fun i => Subset.antisymm (iUnion_subset fun _ => subset_rfl)
        (subset_iUnion_of_subset (0 : Fin 1) subset_rfl)
    rw [iUnion_congr e]
    exact hholes

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.exists_privatePoints_of_privatePieces
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopTopology_of_privatePieces
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopTopology_of_smoothRose
