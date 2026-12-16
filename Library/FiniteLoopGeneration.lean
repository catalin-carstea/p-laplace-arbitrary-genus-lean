import TauCeti.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section

open Set Function CategoryTheory FundamentalGroupoid
open scoped Topology unitInterval

namespace PLaplaceGenus.PeriodTopology

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
  {x : X} {a b : X}

private theorem homotopic_of_ranges_subset_simplyConnected {V : Set X}
    (hV : IsSimplyConnected V) (p q : Path a b)
    (hp : range p ⊆ V) (hq : range q ⊆ V) : p.Homotopic q := by
  have ha : a ∈ V := hp ⟨0, p.source⟩
  have hb : b ∈ V := hp ⟨1, p.target⟩
  let : SimplyConnectedSpace V := hV
  let p' : Path (⟨a, ha⟩ : V) ⟨b, hb⟩ := p.codRestrict (fun t => hp (mem_range_self t))
  let q' : Path (⟨a, ha⟩ : V) ⟨b, hb⟩ := q.codRestrict (fun t => hq (mem_range_self t))
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p' q'
  have hh : (p'.map continuous_subtype_val).Homotopic (q'.map continuous_subtype_val) :=
    ⟨H.map (ContinuousMap.subtypeVal V)⟩
  simpa only [p', q', Path.map_codRestrict] using hh

private def pathClass (p : Path a b) : mk a ⟶ mk b := Path.Homotopic.Quotient.mk p

private theorem pathClass_trans {c : X} (p : Path a b) (q : Path b c) :
    pathClass (p.trans q) = pathClass p ≫ pathClass q := rfl

private theorem pathClass_refl (z : X) : pathClass (Path.refl z) = 𝟙 (mk z) := rfl

private theorem pathClass_eq {p q : Path a b} (h : p.Homotopic q) :
    pathClass p = pathClass q := Path.Homotopic.Quotient.eq.mpr h

private theorem end_comp_mem {H : Subgroup (FundamentalGroup X x)}
    {p q : mk x ⟶ mk x} (hp : End.of p ∈ H) (hq : End.of q ∈ H) :
    End.of (p ≫ q) ∈ H := H.mul_mem hq hp

variable [PathConnectedSpace X]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact-core cover computation. For each pair of intersecting local
sets, a single transition loop at a chosen intersection point suffices.
The overlap need not be connected if the unions sit in simply connected
comparison neighborhoods. -/
theorem exists_generating_loops_of_small_cover 
    (S : Set X) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hpath : ∀ i, IsPathConnected (U i))
    (hcomparison : ∀ i j, (U i ∩ U j).Nonempty →
      ∃ V : Set X, IsSimplyConnected V ∧ U i ∪ U j ⊆ V)
    (hcover : S ⊆ ⋃ i, U i)
    (hrep : ∀ p : Path x x, ∃ q : Path x x, range q ⊆ S ∧ q.Homotopic p) :
    ∃ γ : ι × ι → Path x x,
      Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ := by
  classical
  choose c hc using fun i => (hpath i).nonempty
  have hlocal (i : ι) (z : U i) : ∃ p : Path (c i) z, range p ⊆ U i := by
    obtain ⟨p, hp⟩ := (hpath i).joinedIn (c i) (hc i) z.val z.property
    exact ⟨p, fun _ ⟨t, ht⟩ => ht ▸ hp t⟩
  choose δ hδ using hlocal
  let R (i : ι) : mk x ⟶ mk (c i) := pathClass (PathConnectedSpace.somePath x (c i))
  let α (i : ι) (z : U i) : mk x ⟶ mk z.val := R i ≫ pathClass (δ i z)
  let transition (i j : ι) (z : ↑(U i ∩ U j)) : FundamentalGroup X x :=
    End.of (α i ⟨z, z.property.1⟩ ≫ inv (α j ⟨z, z.property.2⟩))
  let gen (ij : ι × ι) : FundamentalGroup X x :=
    if h : Nonempty ↑(U ij.1 ∩ U ij.2) then
      transition ij.1 ij.2 (Classical.choice h)
    else 1
  let H := Subgroup.closure (range gen)
  have local_relation {V : Set X} (hV : IsSimplyConnected V) (i : ι)
      (hsub : U i ⊆ V) (z w : U i) (q : Path z.val w.val) (hq : range q ⊆ V) :
      α i z ≫ pathClass q = α i w := by
    have htrans : range ((δ i z).trans q) ⊆ V := by
      rw [Path.trans_range]
      exact union_subset ((hδ i z).trans hsub) hq
    have heq : (pathClass (δ i z) : mk (c i) ⟶ mk z.val) ≫ (pathClass q : mk z.val ⟶ mk w.val) = pathClass (δ i w) := by
      rw [← pathClass_trans]
      exact pathClass_eq
        (homotopic_of_ranges_subset_simplyConnected hV _ _ htrans ((hδ i w).trans hsub))
    simp only [α, Category.assoc, heq]
  have transition_constant (i j : ι) (z w : ↑(U i ∩ U j)) :
      transition i j z = transition i j w := by
    obtain ⟨V, hV, hsub⟩ := hcomparison i j ⟨z, z.property⟩
    obtain ⟨q, hq⟩ := (hV.isPathConnected.joinedIn z.val (hsub (Or.inl z.property.1))
      w.val (hsub (Or.inl w.property.1)))
    have hq' : range q ⊆ V := fun _ ⟨t, ht⟩ => ht ▸ hq t
    have hi := local_relation hV i ((subset_union_left).trans hsub)
      ⟨z, z.property.1⟩ ⟨w, w.property.1⟩ q hq'
    have hj := local_relation hV j ((subset_union_right).trans hsub)
      ⟨z, z.property.2⟩ ⟨w, w.property.2⟩ q hq'
    dsimp only [transition]
    simp [← hi, ← hj]
  have transition_mem (i j : ι) (z : ↑(U i ∩ U j)) : transition i j z ∈ H := by
    have hz : Nonempty ↑(U i ∩ U j) := ⟨z⟩
    rw [transition_constant i j z (Classical.choice hz)]
    apply Subgroup.subset_closure
    exact ⟨(i,j), dite_eq_left hz⟩
  let selected (z : ↑(⋃ i, U i)) : ι := Classical.choose (mem_iUnion.mp z.property)
  have hselected (z : ↑(⋃ i, U i)) : z.val ∈ U (selected z) :=
    Classical.choose_spec (mem_iUnion.mp z.property)
  let transport : ∀ z : X, mk x ⟶ mk z := fun z =>
    if h : z ∈ (⋃ i, U i) then α (selected ⟨z,h⟩) ⟨z, hselected ⟨z,h⟩⟩
    else pathClass (PathConnectedSpace.somePath x z)
  have enter (i : ι) (z : U i) : End.of (transport z ≫ inv (α i z)) ∈ H := by
    have hz : z.val ∈ ⋃ j, U j := mem_iUnion_of_mem i z.property
    rw [show transport z = α (selected ⟨z,hz⟩) ⟨z, hselected ⟨z,hz⟩⟩ by exact dite_eq_left hz]
    exact
      transition_mem (selected ⟨z,hz⟩) i ⟨z, hselected ⟨z,hz⟩, z.property⟩
  have leave (i : ι) (z : U i) : End.of (α i z ≫ inv (transport z)) ∈ H := by
    have hz : z.val ∈ ⋃ j, U j := mem_iUnion_of_mem i z.property
    rw [show transport z = α (selected ⟨z,hz⟩) ⟨z, hselected ⟨z,hz⟩⟩ by exact dite_eq_left hz]
    exact
      transition_mem i (selected ⟨z,hz⟩) ⟨z, z.property, hselected ⟨z,hz⟩⟩
  have local_mem {y z : X} (q : Path y z) (i : ι) (hq : range q ⊆ U i) :
      End.of (transport y ≫ pathClass q ≫ inv (transport z)) ∈ H := by
    let y' : U i := ⟨y, hq ⟨0, q.source⟩⟩
    let z' : U i := ⟨z, hq ⟨1, q.target⟩⟩
    obtain ⟨V, hV, hsub⟩ := hcomparison i i ⟨y, y'.property, y'.property⟩
    have hsub' : U i ⊆ V := subset_union_left.trans hsub
    have heq := local_relation hV i hsub' y' z' q (hq.trans hsub')
    have h := end_comp_mem (enter i y') (leave i z')
    rw [← heq] at h
    simpa [Category.assoc] using h
  have concat_mem {n : ℕ} (z : Fin (n + 1) → X)
      (Q : (k : Fin n) → Path (z k.castSucc) (z k.succ))
      (hQ : ∀ k, ∃ i, range (Q k) ⊆ U i) :
      End.of (transport (z 0) ≫ pathClass (Path.concat z Q) ≫ inv (transport (z (Fin.last n)))) ∈ H := by
    induction n with
    | zero =>
        rw [Path.concat_zero, pathClass_refl]
        change End.of (transport (z 0) ≫ 𝟙 _ ≫ inv (transport (z 0))) ∈ H
        simpa only [Category.id_comp, Category.comp_id, IsIso.hom_inv_id] using
          (show End.of (𝟙 (mk x)) ∈ H from H.one_mem)
    | succ n ih =>
        obtain ⟨i, hi⟩ := hQ (Fin.last n)
        have h₁ := ih (z ∘ Fin.castSucc) (fun k => Q k.castSucc)
          (fun k => hQ k.castSucc)
        have h₂ := local_mem _ i hi
        have h := end_comp_mem h₁ h₂
        simpa [Path.concat_succ, pathClass_trans, Category.assoc] using h
  have all_conjugates (p : Path x x) : End.of (transport x ≫ pathClass p ≫ inv (transport x)) ∈ H := by
    obtain ⟨q, hq, hpq⟩ := hrep p
    rw [← pathClass_eq hpq]
    obtain ⟨n, t, ht0, htn, _, ht⟩ := q.exists_monotone_range_subpath_subset
      (U := U) fun s => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (hq (mem_range_self s)))
        exact ⟨i, q.continuous.continuousAt.preimage_mem_nhds ((hU i).mem_nhds hi)⟩
    have h := concat_mem (q ∘ t) (fun k => q.subpath (t k.castSucc) (t k.succ)) ht
    rw [pathClass_eq (Path.Homotopic.concat_subpath q t)] at h
    have h0 : q (t 0) = x := ht0 ▸ q.source
    have h1 : q (t (Fin.last n)) = x := htn ▸ q.target
    have hcast {y z : X} (r : Path y z) (hy : y = x) (hz : z = x)
        (hr : End.of (transport y ≫ pathClass r ≫ inv (transport z)) ∈ H) :
        End.of (transport x ≫ pathClass (r.cast hy.symm hz.symm) ≫ inv (transport x)) ∈ H := by
      subst y
      subst z
      exact hr
    have hqeq : ∀ (u v : I) (hu : u = 0) (hv : v = 1),
        q = (q.subpath u v).cast (hu ▸ q.source).symm (hv ▸ q.target).symm := by
      rintro _ _ rfl rfl
      rw [Path.subpath_zero_one]
      rfl
    rw [hqeq _ _ ht0 htn]
    exact hcast _ h0 h1 h
  have htop : H = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective
      (inv (transport x) ≫ g.asHom ≫ transport x : mk x ⟶ mk x)
    have he : pathClass p = inv (transport x) ≫ g.asHom ≫ transport x := hp
    simpa [he, Category.assoc] using all_conjugates p
  let γ (ij : ι × ι) : Path x x := Quotient.out (gen ij).toPath
  refine ⟨γ, ?_⟩
  have hγ (i : ι × ι) : FundamentalGroup.fromPath ⟦γ i⟧ = gen i :=
    congrArg End.of (Quotient.out_eq ((gen i).toPath))
  simpa only [hγ] using htop

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_generating_loops_of_small_cover
