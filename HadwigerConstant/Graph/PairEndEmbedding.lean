import HadwigerConstant.Graph.Woven

/-!
# Labelling prescribed pair ends

Lemma8.7 assigns each actual pair end to its matching edge in
`K_s + ell K_2`. Coincident ends of one pair are represented once.
The disjoint-end-set hypothesis between different pairs makes the
owner index unique and the resulting endpoint labelling injective.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V]

lemma mem_pairEnds_iff {p : ℕ} (ends : Fin p → Bool → V) (v : V) :
    v ∈ pairEnds ends ↔ ∃ i, v = ends i false ∨ v = ends i true := by
  simp only [pairEnds, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]

lemma pairEnd_owner_unique {p : ℕ} {ends : Fin p → Bool → V}
    (hdisj : DisjointPairEnds ends) {i j : Fin p} {v : V}
    (hi : v = ends i false ∨ v = ends i true)
    (hj : v = ends j false ∨ v = ends j true) : i = j := by
  by_contra hne
  apply Finset.disjoint_left.mp (hdisj hne)
  · simpa only [Finset.mem_insert, Finset.mem_singleton] using hi
  · simpa only [Finset.mem_insert, Finset.mem_singleton] using hj

/-- An actual injection into the matching labels, including the exact
labels of both distinct ends. -/
structure PairEndEmbedding {p : ℕ} (ends : Fin p → Bool → V) (ell : ℕ) (hp : p ≤ ell) where
  map : (pairEnds ends) ↪ (Fin ell × Bool)
  index : ∀ i b, (map ⟨ends i b, by cases b; exact left_mem_pairEnds ends i; exact right_mem_pairEnds ends i⟩).1 =
    ⟨i.val, lt_of_lt_of_le i.isLt hp⟩
  left : ∀ i, (map ⟨ends i false, left_mem_pairEnds ends i⟩).2 = false
  right : ∀ i, ends i false ≠ ends i true →
    (map ⟨ends i true, right_mem_pairEnds ends i⟩).2 = true

/-- The precise pair-end injection used before applying the rooted
clique-and-matching model hypothesis in8.7. -/
theorem exists_pair_end_embedding {p ell : ℕ} (ends : Fin p → Bool → V)
    (hdisj : DisjointPairEnds ends) (hp : p ≤ ell) :
    Nonempty (PairEndEmbedding ends ell hp) := by
  classical
  let Z := pairEnds ends
  have hex (v : Z) : ∃ i, v.val = ends i false ∨ v.val = ends i true :=
    (mem_pairEnds_iff ends v.val).mp v.property
  let owner (v : Z) : Fin p := Classical.choose (hex v)
  have howner (v : Z) : v.val = ends (owner v) false ∨ v.val = ends (owner v) true :=
    Classical.choose_spec (hex v)
  let bit (v : Z) : Bool := if v.val = ends (owner v) false then false else true
  have hvalue (v : Z) : v.val = ends (owner v) (bit v) := by
    dsimp only [bit]
    split_ifs with h
    · exact h
    · exact (howner v).resolve_left h
  have howner_end (i : Fin p) (b : Bool)
      (hv : ends i b ∈ Z) : owner ⟨ends i b, hv⟩ = i := by
    apply pairEnd_owner_unique hdisj (howner _)
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  let f (v : Z) : Fin ell × Bool := (⟨(owner v).val, lt_of_lt_of_le (owner v).isLt hp⟩, bit v)
  have hfi : Function.Injective f := by
    intro v w heq
    have ho : owner v = owner w := Fin.ext (congrArg (fun x : Fin ell × Bool => x.1.val) heq)
    have hb : bit v = bit w := congrArg Prod.snd heq
    exact Subtype.ext (by rw [hvalue v, hvalue w, ho, hb])
  refine ⟨{
    map := ⟨f, hfi⟩
    index := ?_
    left := ?_
    right := ?_ }⟩
  · intro i b
    apply Fin.ext
    change (owner _).val = i.val
    rw [howner_end]
  · intro i
    change bit _ = false
    simp [bit, howner_end]
  · intro i hi
    change bit _ = true
    simp [bit, howner_end, Ne.symm hi]

end HadwigerConstant.Graph
