import HadwigerConstant.Knitting.Families
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Util.AssertNoSorry

/-!
# Minimal terminal trees for the partial-forest argument

Every finite connected candidate containing a nonempty terminal set can
be pruned to a vertex-minimal connected candidate and then given an
actual spanning-tree edge set. The tree's leaves are terminals. Thus the
later exchanges retain the forests and terminal-leaf convention of the
paper, while their order calculations use exact finite vertex supports.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

theorem connected_finset_singleton (v : V) : (G.induce (({v} : Finset V) : Set V)).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨v, by simp⟩⟩ }
  intro x y
  have hx : x.val = v := by simpa using x.property
  have hy : y.val = v := by simpa using y.property
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst y
  exact SimpleGraph.Reachable.refl x

/-- An actual tree, with its exact ambient vertex support and terminal set. -/
structure TerminalTree (G : SimpleGraph V) (R : Finset V) where
  vertices : Finset V
  contains : R ⊆ vertices
  terminal_nonempty : R.Nonempty
  tree : SimpleGraph (vertices : Set V)
  le_induced : tree ≤ G.induce (vertices : Set V)
  isTree : tree.IsTree
  minimal : ∀ D : Finset V, D ⊆ vertices → R ⊆ D → (G.induce (D : Set V)).Connected → vertices ⊆ D

theorem TerminalTree.connected {R : Finset V} (T : TerminalTree G R) :
    (G.induce (T.vertices : Set V)).Connected := T.isTree.connected.mono T.le_induced

theorem exists_terminalTree (R A : Finset V) (hR : R.Nonempty) (hRA : R ⊆ A)
    (hA : (G.induce (A : Set V)).Connected) :
    ∃ T : TerminalTree G R, T.vertices ⊆ A := by
  have hex : ∃ n : ℕ, ∃ B : Finset V, B ⊆ A ∧ R ⊆ B ∧
      (G.induce (B : Set V)).Connected ∧ B.card = n :=
    ⟨A.card, A, Finset.Subset.refl _, hRA, hA, rfl⟩
  obtain ⟨B, hBA, hRB, hB, hcard⟩ := Nat.find_spec hex
  obtain ⟨tree, hle, htree⟩ := hB.exists_isTree_le
  refine ⟨⟨B, hRB, hR, tree, hle, htree, ?_⟩, hBA⟩
  intro D hDB hRD hD
  have hmin : B.card ≤ D.card := by
    rw [hcard]
    exact Nat.find_min' hex ⟨D, hDB.trans hBA, hRD, hD, rfl⟩
  exact (Finset.eq_of_subset_of_card_le hDB hmin).symm.subset

/-- A one-terminal minimal tree is exactly that terminal vertex. -/
theorem TerminalTree.singleton_vertices {v : V} (T : TerminalTree G {v}) : T.vertices = {v} := by
  apply Finset.Subset.antisymm
  · apply T.minimal {v} T.contains (Finset.Subset.refl _)
    exact connected_finset_singleton v
  · exact T.contains

/-- Every leaf of the actual spanning tree is a prescribed terminal. -/
theorem TerminalTree.leaf_is_terminal {R : Finset V} (T : TerminalTree G R)
    (v : (T.vertices : Set V)) (hdeg : T.tree.degree v = 1) : v.val ∈ R := by
  by_contra hvR
  let D := T.vertices.erase v.val
  have hRD : R ⊆ D := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨fun h => hvR (h ▸ hr), T.contains hr⟩
  have hconn := T.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg
  let f : (T.tree.induce ({v}ᶜ : Set (T.vertices : Set V))) →g G.induce (D : Set V) :=
    { toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr
        ⟨(fun h => x.property (Subtype.ext h)), x.val.property⟩⟩
      map_rel' := fun h => T.le_induced h }
  have hsurj : Function.Surjective f := by
    intro x
    let y : (T.vertices : Set V) := ⟨x.val, Finset.mem_of_mem_erase x.property⟩
    have hy : y ≠ v := by
      intro h
      have hv := congrArg Subtype.val h
      exact (Finset.mem_erase.mp x.property).1 hv
    refine ⟨⟨y, hy⟩, ?_⟩
    exact Subtype.ext rfl
  have hD : (G.induce (D : Set V)).Connected := hconn.map f hsurj
  have hsub := T.minimal D (Finset.erase_subset _ _) hRD hD
  have hvD := hsub v.property
  exact Finset.notMem_erase _ _ hvD

noncomputable def singletonTerminalTree (G : SimpleGraph V) (v : V) : TerminalTree G {v} :=
  (exists_terminalTree {v} {v} (Finset.singleton_nonempty v) (Finset.Subset.refl _)
    (connected_finset_singleton (G := G) v)).choose

@[simp] theorem singletonTerminalTree_vertices (v : V) :
    (singletonTerminalTree G v).vertices = {v} := TerminalTree.singleton_vertices _

assert_no_sorry exists_terminalTree
assert_no_sorry TerminalTree.singleton_vertices
assert_no_sorry TerminalTree.leaf_is_terminal
#print axioms exists_terminalTree

end HadwigerConstant.Knitting
