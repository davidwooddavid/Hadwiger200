import HadwigerConstant.Knitting.GoodTransport
import HadwigerConstant.Paths.ConnectedPacking

/-!
# A universal piece in a connected host

This is Section4's transport observation combined with its stated Menger
application. Every terminal is moved by its own path into a universal induced
piece. The end sets are allowed to overlap, and the zero-length cases are
covered by the already checked strict Menger convention.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths Paths.Menger
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Reindex a full terminal path system by its actual start vertices. -/
noncomputable def startEquiv {S B : Finset V} (Q : PathSystem G (S : Set V) (B : Set V) S.card) :
    Fin S.card ≃ S := by
  let f : Fin S.card → S := fun i => ⟨(Q.path i).start, Q.start_mem i⟩
  have hinj : Function.Injective f := by
    intro i j heq
    exact starts_injective Q (congrArg Subtype.val heq)
  have hsurj : Function.Surjective f := by
    by_contra hno
    have hcard := Fintype.card_lt_of_injective_not_surjective f hinj hno
    simp at hcard
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

omit [Fintype V] in
lemma startEquiv_apply {S B : Finset V}
    (Q : PathSystem G (S : Set V) (B : Set V) S.card) (i : Fin S.card) :
    (startEquiv Q i).val = (Q.path i).start := rfl

/-- The Menger-based transport into a universal induced subgraph used by Section4. -/
theorem good_of_universal_piece {m a s : ℕ} (hG : VertexConnected G m) (K : Set V)
    (hK : Universal (G.induce K) m a s) (S : Finset V) (hS : S.card ≤ m) :
    Good G S a s := by
  have hB : S.card ≤ K.toFinset.card := by
    simpa using hS.trans hK.1
  obtain ⟨Q, hQ⟩ := hasABPaths_of_vertexConnected hG S K.toFinset hS hB
  let e := startEquiv Q
  let path (x : S) := Q.path (e.symm x)
  have hstart (x : S) : (path x).start = x.val := by
    calc
      (path x).start = (e (e.symm x)).val := (startEquiv_apply Q _).symm
      _ = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have hfinish (x : S) : (path x).finish ∈ K := by
    simpa using Q.finish_mem (e.symm x)
  have hstrict (x : S) (v : V) (hv : v ∈ (path x).vertices) (hvK : v ∈ K) :
      v = (path x).finish :=
    (hQ (e.symm x)).2.2.2 v hv (by simpa using hvK)
  have hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices := by
    intro x y hxy
    exact Q.disjoint (fun h => hxy (e.symm.injective h))
  exact good_of_paths_to_universal_piece hK hS path hstart hfinish hstrict hdisjoint

/-- An m-connected graph with a universal induced piece is itself universal. -/
theorem universal_of_universal_piece {m a s : ℕ} (hG : VertexConnected G m) (K : Set V)
    (hK : Universal (G.induce K) m a s) : Universal G m a s :=
  ⟨hG.1.le, fun S hS => good_of_universal_piece hG K hK S hS⟩

end HadwigerConstant.Knitting
