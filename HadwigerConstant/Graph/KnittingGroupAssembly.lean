import HadwigerConstant.Knitting.KnittingTransfer

/-!
# Clique-model assembly from the paper's numerical hypotheses

This completes Corollary10.8. The exact connectivity and list-colouring
threshold supply the four-terminal realisations required by the proved
occurrence selection and marked-component gluing construction. No
small-terminal realisation property remains an assumed input.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Paper10.8, its unrooted conclusion with at most four occurrences. -/
theorem unrooted_group_assembly {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hG : VertexConnected G (4 * n)) (hchi : 112 * n + 176 ≤ listChromaticNumber G)
    (F : Fin p → Finset V)
    (hF : Pairwise fun i j => Disjoint (F i : Set V) (F j : Set V))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hcover : ∀ x, ∃ i, x ∈ A i)
    (hpair : ∀ x y, x ≠ y → ∃ i, x ∈ A i ∧ y ∈ A i)
    (hW : ∀ i, GroupWoven (G.induce (F i : Set V)) (A i).card (4 * n - (A i).card))
    (hsize : ∀ i, n + (A i).card < (F i).card)
    (hcount : ∀ x, (GroupGlue.occurrenceIndices A x).card ≤ 4) : HasCliqueMinor G n :=
  GroupAssembly.unrooted_assembly hn hp F hF A hA hcover hpair hW hsize hcount
    (Knitting.four_terminal_realisable hn hG hchi)

/-- Paper10.8, its rooted conclusion with at most three occurrences.
Each prescribed root remains in the branch with its original label. -/
theorem rooted_group_assembly {n p : ℕ} (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hG : VertexConnected G (4 * n)) (hchi : 112 * n + 176 ≤ listChromaticNumber G)
    (F : Fin p → Finset V)
    (hF : Pairwise fun i j => Disjoint (F i : Set V) (F j : Set V))
    (A : Fin p → Finset (Fin n)) (hA : ∀ i, (A i).Nonempty)
    (hcover : ∀ x, ∃ i, x ∈ A i)
    (hpair : ∀ x y, x ≠ y → ∃ i, x ∈ A i ∧ y ∈ A i)
    (hW : ∀ i, GroupWoven (G.induce (F i : Set V)) (A i).card (4 * n - (A i).card))
    (hsize : ∀ i, n + (A i).card < (F i).card)
    (hcount : ∀ x, (GroupGlue.occurrenceIndices A x).card ≤ 3)
    (r : Fin n → V) (hinj : Function.Injective r) :
    ∃ M : CliqueModel G n, ∀ x, r x ∈ M.branch x :=
  GroupAssembly.rooted_assembly hn hp F hF A hA hcover hpair hW hsize hcount
    (Knitting.four_terminal_realisable hn hG hchi) r hinj

end HadwigerConstant.Graph
