import HadwigerConstant.SmallGraphs.ConnectedAttachments
import HadwigerConstant.Graph.MinorModel

/-! # Literal clique-model gluing at the end of thinning -/

namespace HadwigerConstant.SmallGraphs
open Graph
universe u v
variable {V : Type u} {O : Type v} {G : SimpleGraph V} {t : ℕ}

/-- The final branch for a label is exactly its knitted connected set
and all private branches carrying that label. The supplied edge witnesses
are the actual anchor-to-selected-neighbour edges. -/
def assemble_private_model (piece : O → Set V) (label : O → Fin t)
    (hpiece : ∀ o, (G.induce (piece o)).Connected)
    (hdisjoint : Pairwise fun o p => Disjoint (piece o) (piece p))
    (base : MinorModel G (⊥ : SimpleGraph (Fin t)))
    (hbase : ∀ a o, Disjoint (base.branch a) (piece o))
    (hAttach : ∀ o, ∃ x ∈ base.branch (label o), ∃ y ∈ piece o, G.Adj x y)
    (hPair : ∀ a b : Fin t, a ≠ b → ∃ o p, label o = a ∧ label p = b ∧
      ∃ x ∈ piece o, ∃ y ∈ piece p, G.Adj x y) : CliqueModel G t where
  branch a := base.branch a ∪ {x | ∃ o, label o = a ∧ x ∈ piece o}
  connected a := by
    let index := {o : O // label o = a}
    have hconn := connected_union_with_edges (base.branch a) (fun o : index => piece o.val)
      (base.connected a) (fun o => hpiece o.val) (by
        intro o
        have h := hAttach o.val
        rw [o.property] at h
        exact h)
    have hset : (base.branch a ∪ {x | ∃ o : index, x ∈ piece o.val}) =
        base.branch a ∪ {x | ∃ o, label o = a ∧ x ∈ piece o} := by
      ext x
      constructor
      · rintro (hx | ⟨o, hx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨o.val, o.property, hx⟩
      · rintro (hx | ⟨o, ho, hx⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨⟨o, ho⟩, hx⟩
    rw [hset] at hconn
    exact hconn
  disjoint := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    rcases hxa with ha | ⟨o, ho, hxo⟩ <;> rcases hxb with hb | ⟨p, hp, hxp⟩
    · exact Set.disjoint_left.mp (base.disjoint hab) ha hb
    · exact Set.disjoint_left.mp (hbase a p) ha hxp
    · exact Set.disjoint_left.mp (hbase b o) hb hxo
    · have hop : o ≠ p := fun he => hab (ho.symm.trans ((congrArg label he).trans hp))
      exact Set.disjoint_left.mp (hdisjoint hop) hxo hxp
  adjacent a b hab := by
    obtain ⟨o, p, ho, hp, x, hx, y, hy, hxy⟩ := hPair a b hab
    exact ⟨x, Or.inr ⟨o, ho, hx⟩, y, Or.inr ⟨p, hp, hy⟩, hxy⟩

end HadwigerConstant.SmallGraphs
