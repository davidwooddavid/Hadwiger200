import HadwigerConstant.Graph.Linkedness
import HadwigerConstant.Graph.RootedComplete

/-!
# Clique-and-linkage wovenness

Section8 permits roots to be prescribed pair ends and permits a pair's
two ends to coincide. The intersection condition is recorded on actual
path and branch supports. Root labels are the actual vertices of the
prescribed finite root set, which is the paper's labelled K_a convention.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- The union of the prescribed pairs' end sets, with repeated ends in
one pair counted once. -/
noncomputable def pairEnds {p : ℕ} (ends : Fin p → Bool → V) : Finset V :=
  Finset.univ.biUnion fun i => {ends i false, ends i true}

/-- Different pairs have disjoint end sets. Coincident ends in one pair
are allowed, as required by the paper's one-vertex-path convention. -/
def DisjointPairEnds {p : ℕ} (ends : Fin p → Bool → V) : Prop :=
  Pairwise fun i j => Disjoint ({ends i false, ends i true} : Finset V)
    {ends j false, ends j true}

/-- The exact rooted clique and compatible prescribed linkage of Section8. -/
structure WovenRealisation (G : SimpleGraph V) (R : Finset V) {p : ℕ}
    (ends : Fin p → Bool → V) where
  model : MinorModel G (⊤ : SimpleGraph R)
  rooted : model.RootedAt Subtype.val
  linkage : Linkage G ends
  intersection : ∀ i v, v ∈ (linkage.path i).vertices →
    (∃ r : R, v ∈ model.branch r) →
    v ∈ R ∧ (v = ends i false ∨ v = ends i true)

/-- The paper's (a,b)-woven property, with at most b prescribed pairs. -/
def Woven (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ R : Finset V, R.card = a → ∀ p : ℕ, p ≤ b →
    ∀ ends : Fin p → Bool → V, DisjointPairEnds ends →
      Nonempty (WovenRealisation G R ends)

lemma pairEnds_card_le {p : ℕ} (ends : Fin p → Bool → V) : (pairEnds ends).card ≤ 2 * p := by
  calc
    (pairEnds ends).card ≤ ∑ i : Fin p, ({ends i false, ends i true} : Finset V).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin p, (2 : ℕ) := Finset.sum_le_sum (fun i _ => (Finset.card_insert_le _ _).trans (by simp))
    _ = 2 * p := by simp [Nat.mul_comm]

lemma left_mem_pairEnds {p : ℕ} (ends : Fin p → Bool → V) (i : Fin p) :
    ends i false ∈ pairEnds ends := Finset.mem_biUnion.mpr
  ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩

lemma right_mem_pairEnds {p : ℕ} (ends : Fin p → Bool → V) (i : Fin p) :
    ends i true ∈ pairEnds ends := Finset.mem_biUnion.mpr
  ⟨i, Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

end HadwigerConstant.Graph
