import HadwigerConstant.Graph.Woven

/-!
# The rooted-clique consequence of wovenness

A district supplies the fresh rooted clique host used by Lemma10.5.
Taking no prescribed pairs in its woven property gives a complete model
at every injection of the branch labels. All root names are retained.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u v
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Wovenness supplies exactly the rooted-complete host property used in
attachment, on any finite label type of the required order. -/
theorem Woven.rooted_complete {a b : ℕ} (hG : Woven G a b)
    (I : Type v) [Fintype I] (hI : Fintype.card I = a) : RootedComplete G I := by
  intro r hr
  let R : Finset V := Finset.univ.image r
  have hR : R.card = a := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_univ, hI]
  let ends : Fin 0 → Bool → V := fun i => Fin.elim0 i
  have hd : DisjointPairEnds ends := by intro i; exact Fin.elim0 i
  obtain ⟨W⟩ := hG R hR 0 (Nat.zero_le _) ends hd
  let e : I ↪ R :=
    { toFun := fun i => ⟨r i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      inj' := fun _ _ h => hr (congrArg Subtype.val h) }
  exact ⟨W.model.reindex_complete e, fun i => W.rooted (e i)⟩

end HadwigerConstant.Graph
