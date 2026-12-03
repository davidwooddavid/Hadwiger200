import HadwigerConstant.Paths.MengerExtraction
import HadwigerConstant.Paths.Maps
import HadwigerConstant.Graph.VertexConnectivity

/-!
# Disjoint paths from vertex connectivity

This is the Menger application in Section4's transport observation and in
Lemma `root:knittingtransfer`. Deletion may remove vertices of either end
set. Strict A--B paths, including length-zero intersection paths, are retained.
-/

set_option autoImplicit false
namespace HadwigerConstant.Paths

open Graph Menger
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A connecting walk in the deleted graph yields a strict surviving A--B path. -/
theorem survives_of_reachable_delete {A B : Set V} (Z : Finset V)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (hreach : (G.induce {v | v ∉ Z}).Reachable ⟨a, haZ⟩ ⟨b, hbZ⟩) :
    Survives G A B Z := by
  obtain ⟨walk⟩ := hreach
  let H := G.induce {v | v ∉ Z}
  let A' : Set {v | v ∉ Z} := {x | x.val ∈ A}
  let B' : Set {v | v ∉ Z} := {x | x.val ∈ B}
  let p := GraphPath.ofWalk walk
  let Q : PathSystem H A' B' 1 :=
    { path := fun _ => p
      start_mem := fun _ => ha
      finish_mem := fun _ => hb
      disjoint := by
        intro i j hij
        exact (hij (Subsingleton.elim _ _)).elim }
  obtain ⟨R, hR⟩ := hasABPaths_of_endpoint_system (Nonempty.intro Q)
  let r := R.path 0
  have hr : IsABPath A' B' r := hR 0
  let f : H →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  let lifted := r.mapInjective f Subtype.val_injective
  have hverts : lifted.vertices = Subtype.val '' r.vertices :=
    r.vertices_mapInjective f Subtype.val_injective
  refine ⟨lifted, ⟨hr.1, hr.2.1, ?_, ?_⟩, ?_⟩
  · intro x hx hxA
    rw [hverts] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg Subtype.val (hr.2.2.1 y hy hxA)
  · intro x hx hxB
    rw [hverts] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg Subtype.val (hr.2.2.2 y hy hxB)
  · intro x hx
    rw [hverts] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property

/-- The vertex-connectivity/Menger packing used to move terminal partitions
into a universal subgraph. The end set may overlap the terminal set. -/
theorem hasABPaths_of_vertexConnected [Fintype V] {k : ℕ}
    (hG : VertexConnected G k) (A B : Finset V) (hA : A.card ≤ k) (hB : A.card ≤ B.card) :
    HasABPaths G (A : Set V) (B : Set V) A.card := by
  apply Extraction.vertex_menger
  intro Z hZ
  have hZA : Z.card < A.card := hZ
  have hZB : Z.card < B.card := lt_of_lt_of_le hZ hB
  obtain ⟨a, ha, haZ⟩ := Finset.exists_mem_notMem_of_card_lt_card hZA
  obtain ⟨b, hb, hbZ⟩ := Finset.exists_mem_notMem_of_card_lt_card hZB
  apply survives_of_reachable_delete Z ha hb haZ hbZ
  exact (hG.2 Z (lt_of_lt_of_le hZ hA)).preconnected _ _

end HadwigerConstant.Paths
