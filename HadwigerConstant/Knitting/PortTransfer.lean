import HadwigerConstant.Graph.GroupPorts

/-!
# Reattaching retained components after changing the inside graph

Section4's completion observation changes only edges inside the separator.
All retained components and their port edges therefore remain genuine edges
of the original graph. This lemma transports the checked port construction
across precisely that edge agreement.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
universe u
variable {V : Type u} {G H : SimpleGraph V}

/-- The outside connected patches and port edges survive when their source
edges are present in the target graph. The destination inside set may use
an entirely different connected realisation. -/
theorem BranchPortData.connected_union_of_edge_agreement {C F : Set V} {S : Finset V}
    (P : Graph.BranchPortData H C F S) (D : Set V) (hD : (G.induce D).Connected)
    (hcontains : ∀ p ∈ P.terminals, p.val ∈ D)
    (hedge : ∀ v ∈ P.retained, ∀ w, H.Adj v w → G.Adj v w) :
    (G.induce (D ∪ P.retained)).Connected := by
  apply connected_with_attached_sets D P.retained hD
  intro v hv
  obtain ⟨T, hTR, hT, hvT, z, hz, p, hp, hzp⟩ := P.attached v hv
  let hmap : H.induce T →g G.induce T :=
    { toFun := id
      map_rel' := by
        intro a b hab
        exact hedge a.val (hTR a.property) b.val hab }
  have hTG : (G.induce T).Connected := hT.map hmap Function.surjective_id
  exact ⟨T, hTR, hTG, hvT, z, hz, p.val, hcontains p hp,
    hedge z (hTR hz) p.val hzp⟩

end HadwigerConstant.Knitting
