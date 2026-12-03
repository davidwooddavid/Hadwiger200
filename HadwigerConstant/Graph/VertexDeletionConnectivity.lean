import HadwigerConstant.Graph.ConnectivityInstances

/-! # The exact loss of vertex connectivity under vertex deletion -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}

lemma VertexConnected.mono_edges {k : ℕ} (h : VertexConnected G k) (hGH : G ≤ H) :
    VertexConnected H k := by
  refine ⟨h.1, ?_⟩
  intro Z hZ
  let f : G.induce {v | v ∉ Z} →g H.induce {v | v ∉ Z} :=
    { toFun := id, map_rel' := fun h => hGH h }
  exact (h.2 Z hZ).map f Function.surjective_id

lemma VertexConnected.delete {k : ℕ} (hG : VertexConnected G k)
    (D : Finset V) (hD : D.card ≤ k) :
    VertexConnected (G.induce {v | v ∉ D}) (k-D.card) := by
  let A : Set V := {v | v ∉ D}
  have hCardA : Fintype.card A = Fintype.card V-D.card := by
    let e : A ≃ {x : V // x ∉ D} :=
      { toFun := fun x => ⟨x.val, x.property⟩
        invFun := fun x => ⟨x.val, x.property⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    have h := Fintype.card_subtype_compl (fun v : V => v ∈ D)
    rw [Fintype.card_coe] at h
    have he := Nat.card_congr e
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact he.trans (by simpa only [← Nat.card_eq_fintype_card] using h)

  have hOrder := hG.1
  refine ⟨by rw [hCardA]; omega, ?_⟩
  intro Z hZ
  let E := D ∪ Z.image Subtype.val
  have hDImage : Disjoint D (Z.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro v hvD hvZ
    obtain ⟨w, _hw, rfl⟩ := Finset.mem_image.mp hvZ
    exact w.property hvD
  have hE : E.card < k := by
    rw [Finset.card_union_of_disjoint hDImage, Finset.card_image_of_injective _ Subtype.val_injective]
    omega
  let f : G.induce {v | v ∉ E} →g (G.induce A).induce {v | v ∉ Z} :=
    { toFun := fun v => ⟨⟨v.val, fun hvD => v.property (Finset.mem_union_left _ hvD)⟩, by
        intro hvZ
        exact v.property (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hvZ, rfl⟩))⟩
      map_rel' := fun h => h }
  apply (hG.2 E hE).map f
  intro v
  have hvE : v.val.val ∉ E := by
    intro hv
    rcases Finset.mem_union.mp hv with hvD | hvZ
    · exact v.val.property hvD
    · obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hvZ
      exact v.property ((Subtype.ext he : w = v.val) ▸ hw)
  exact ⟨⟨v.val.val, hvE⟩, rfl⟩

assert_no_sorry VertexConnected.mono_edges
assert_no_sorry VertexConnected.delete
#print axioms VertexConnected.delete
end HadwigerConstant.Graph
