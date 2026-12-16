import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section

open Function Set

namespace PLaplaceGenus.Wolff


/-- The two chart changes transport the same physical inverse read
between a fixed reference window and its moving adapted image. -/
theorem adaptedTransition_read
    {M E : Type*} [TopologicalSpace E] (T : OpenPartialHomeomorph E E) (F : E ≃ₜ E)
    (g r : E → E) (readRef readDev : E → M)
    {U : Set E} (hU : U ⊆ T.source)
    (hg : EqOn g T U) (hr : EqOn r T.symm (T '' U))
    (hRead : EqOn (readDev ∘ T) readRef U) :
    let V := F '' (T '' U)
    let Φf : E → E := F ∘ g
    let Φb : E → E := r ∘ F.symm
    let readMoved := readDev ∘ F.symm
    InjOn Φf U ∧ MapsTo Φf U V ∧ InjOn Φb V ∧ MapsTo Φb V U ∧
      EqOn readRef (readMoved ∘ Φf) U ∧ EqOn readMoved (readRef ∘ Φb) V := by
  intro V Φf Φb readMoved
  have hBack (q : E) (hq : q ∈ U) : Φb (F (T q)) = q := by
    change r (F.symm (F (T q))) = q
    rw [F.symm_apply_apply,hr (mem_image_of_mem T hq)]
    exact T.left_inv (hU hq)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    change F (g x) = F (g y) at hxy
    rw [hg hx,hg hy] at hxy
    exact T.injOn (hU hx) (hU hy) (F.injective hxy)
  · intro x hx
    change F (g x) ∈ F '' (T '' U)
    rw [hg hx]
    exact mem_image_of_mem _ (mem_image_of_mem T hx)
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ hxy
    rw [hBack x hx,hBack y hy] at hxy
    rw [hxy]
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [hBack x hx]
  · intro x hx
    change readRef x = readDev (F.symm (F (g x)))
    rw [F.symm_apply_apply,hg hx]
    exact (hRead hx).symm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    change readDev (F.symm (F (T x))) = readRef (Φb (F (T x)))
    rw [F.symm_apply_apply,hBack x hx]
    exact hRead hx

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.adaptedTransition_read
