import HadwigerConstant.Graph.Separation
import HadwigerConstant.Graph.MinorModel
import HadwigerConstant.Knitting.Minimality

/-!
# The exact protected-spare input and output of paper10.1

Input sets may be disconnected only when every component meets a root.
Every spare output must retain an entire distinct original input set.
All output sets, roots and adjacency witnesses are actual graph data.
-/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell : ℕ}

noncomputable def rootSet (roots : Fin k → V) : Finset V := Finset.univ.image roots

@[simp] lemma mem_rootSet (roots : Fin k → V) (v : V) :
    v ∈ rootSet roots ↔ ∃ i, roots i = v := by simp [rootSet]

lemma rootSet_card (roots : Fin k → V) (hinj : Function.Injective roots) : (rootSet roots).card = k := by
  rw [rootSet, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

def AdjacentSets (G : SimpleGraph V) (A B : Set V) : Prop := ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

lemma AdjacentSets.symm {A B : Set V} (h : AdjacentSets G A B) : AdjacentSets G B A := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨y, hy, x, hx, hxy.symm⟩

def RootAttached (G : SimpleGraph V) (R C : Finset V) : Prop :=
  ∀ v : (C : Set V), ∃ r : (C : Set V), r.val ∈ R ∧ (G.induce (C : Set V)).Reachable v r

structure InputFamily (G : SimpleGraph V) (roots : Fin k → V) (ell : ℕ) where
  set : Fin ell → Finset V
  nonempty : ∀ i, (set i).Nonempty
  disjoint : Pairwise fun i j => Disjoint (set i) (set j)
  components : ∀ i, (G.induce (set i : Set V)).Connected ∨ RootAttached G (rootSet roots) (set i)

namespace InputFamily
variable {roots : Fin k → V} (C : InputFamily G roots ell)

noncomputable def freeIndices : Finset (Fin ell) := Finset.univ.filter fun j => Disjoint (C.set j) (rootSet roots)

@[simp] theorem mem_freeIndices (i : Fin ell) : i ∈ C.freeIndices ↔ Disjoint (C.set i) (rootSet roots) := by
  simp [freeIndices]

lemma free_connected (i : Fin ell) (hi : i ∈ C.freeIndices) :
    (G.induce (C.set i : Set V)).Connected := by
  rcases C.components i with hc | hr
  · exact hc
  · obtain ⟨v, hv⟩ := C.nonempty i
    obtain ⟨r, hrR, _⟩ := hr ⟨v, hv⟩
    exact (Finset.disjoint_left.mp ((C.mem_freeIndices i).mp hi) r.property hrR).elim

variable [Fintype V] [DecidableEq V]

def Hypotheses (Δ : ℕ) : Prop :=
  (∀ i, (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
    ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)).card ≤ Δ) ∧
  ∀ T : Separation G, rootSet roots ⊆ T.left → T.order < k →
    (Finset.univ.filter fun i => Disjoint (C.set i) T.left).card ≤ Δ

end InputFamily

structure ProtectedOutput (roots : Fin k → V) (C : Fin ell → Finset V) (Δ r : ℕ) where
  model : MinorModel G (⊥ : SimpleGraph (Fin k ⊕ Fin r))
  rooted : ∀ i, roots i ∈ model.branch (.inl i)
  source : Fin r ↪ Fin ell
  contains : ∀ h, (C (source h) : Set V) ⊆ model.branch (.inr h)
  avoids_roots : ∀ h, Disjoint (C (source h)) (rootSet roots)
  misses : ∀ i, (Finset.univ.filter fun h => ¬ AdjacentSets G (model.branch (.inl i)) (model.branch (.inr h))).card ≤ Δ

/-- The sum-type output labels have exactly the manuscript's m vertices. -/
lemma protected_output_count {k ell : ℕ} (h : 3 * k / 2 ≤ ell) :
    k + (ell - 3 * k / 2) = ell - k / 2 := by omega

assert_no_sorry protected_output_count
assert_no_sorry rootSet_card
assert_no_sorry AdjacentSets.symm
assert_no_sorry InputFamily.mem_freeIndices
assert_no_sorry InputFamily.free_connected
end HadwigerConstant.RootedHosts
