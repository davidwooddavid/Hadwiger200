import HadwigerConstant.Nguyen.AllLandmarks
import HadwigerConstant.Nguyen.SuffixParts

/-!
# Exact reduction of one independent class

This is the constructive content of Nguyen Claim4.7. The removed vertices
are actually coloured, their forbidden weight pays for the used colours,
and the remaining vertices have the exact carry-plus-tail partition.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

/-- Actual output of reducing one original independent class. Empty
original classes are permitted and leave one empty residual part. -/
structure PieceReduction (G : SimpleGraph V) (C : Finset ℕ) (F : V → Finset ℕ)
    (P B : Finset V) (base : V → ℕ) (k : ℕ) where
  q : ℕ
  q_le : q ≤ forbiddenWeight F P / k
  removed : Finset V
  removed_subset : removed ⊆ P
  colour : V → ℕ
  proper : IsPartialColoring G (fun _ => C) (B ∪ removed) colour
  base_fixed : ∀ x ∈ B, colour x = base x
  forbidden : ∀ x ∈ removed, colour x ∉ F x
  free : ∀ x ∈ removed, colour x ∉ B.image base
  colour_bound : (removed.image colour).card ≤ q
  weight_bound : q * k ≤ forbiddenWeight F removed
  n : ℕ
  count : n = forbiddenWeight F P / k - q + 1
  part : Fin n → Finset V
  disjoint : Pairwise fun i j => Disjoint (part i) (part j)
  cover : Finset.univ.biUnion part = P \ removed
  fit : ∀ i, forbiddenWeight F (part i) < k

/-- The final landmark gives the full actual reduction for a nonempty
independent class, with no padding vertices or unproved colouring input. -/
theorem reduce_nonempty_independent_piece (G : SimpleGraph V) (C : Finset ℕ)
    (F : V → Finset ℕ) (P B : Finset V) (base : V → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hPnonempty : P.Nonempty) (hP : G.IsIndepSet (P : Set V))
    (hweight : ∀ x ∈ P, (F x).card < k) (hBP : Disjoint B P)
    (hfree : k ≤ (C \ B.image base).card)
    (hbase : IsPartialColoring G (fun _ => C) B base) :
    Nonempty (PieceReduction G C F P B base k) := by
  obtain ⟨Q⟩ := exists_critical_fit_sequence P (fun v => (F v).card) k hPnonempty hweight
  let last : Fin Q.landmarkCount :=
    ⟨Q.landmarkCount - 1, Nat.sub_lt Q.landmarkCount_pos (by omega)⟩
  obtain ⟨state⟩ := all_landmark_colourings Q hk hP hBP hfree hbase last
  let a := Q.landmark last
  refine ⟨{
    q := Q.landmarkQ last
    q_le := Q.landmarkQ_le_total last
    removed := prefixVertices Q.part state.perm a.val
    removed_subset := Q.prefixVertices_subset state.perm a.val
    colour := state.colour
    proper := state.proper
    base_fixed := state.base_fixed
    forbidden := state.forbidden
    free := state.free
    colour_bound := state.colour_bound
    weight_bound := Q.coloured_prefix_weight_ge state.perm last state.tail_fixed
    n := Q.n - a.val
    count := ?_
    part := suffixPart Q.part state.perm a
    disjoint := suffixPart_disjoint Q.part Q.disjoint state.perm a
    cover := suffixPart_cover Q.part Q.disjoint P Q.cover state.perm a
    fit := fun i => Q.fit (state.perm (suffixIndex a i)) }⟩
  have h := Q.last_residual_count hk
  change Q.n = (forbiddenWeight F P / k - Q.landmarkQ last) + a.val + 1 at h
  omega

/-- Empty independent classes are represented faithfully by one empty
residual part, without changing the original graph or palette. -/
theorem reduce_empty_piece (G : SimpleGraph V) (C : Finset ℕ)
    (F : V → Finset ℕ) (B : Finset V) (base : V → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hbase : IsPartialColoring G (fun _ => C) B base) :
    Nonempty (PieceReduction G C F ∅ B base k) := by
  refine ⟨{
    q := 0
    q_le := Nat.zero_le _
    removed := ∅
    removed_subset := Finset.empty_subset _
    colour := base
    proper := by simpa using hbase
    base_fixed := fun _ _ => rfl
    forbidden := by simp
    free := by simp
    colour_bound := by simp
    weight_bound := by simp [forbiddenWeight]
    n := 1
    count := by simp [forbiddenWeight]
    part := fun _ => ∅
    disjoint := by simp
    cover := by simp
    fit := by intro i; simpa [forbiddenWeight] using (show 0 < k by omega) }⟩

/-- Claim4.7 for any original class, including an empty class in a fixed
finite colouring palette. -/
theorem reduce_independent_piece (G : SimpleGraph V) (C : Finset ℕ)
    (F : V → Finset ℕ) (P B : Finset V) (base : V → ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hP : G.IsIndepSet (P : Set V))
    (hweight : ∀ x ∈ P, (F x).card < k) (hBP : Disjoint B P)
    (hfree : k ≤ (C \ B.image base).card)
    (hbase : IsPartialColoring G (fun _ => C) B base) :
    Nonempty (PieceReduction G C F P B base k) := by
  rcases P.eq_empty_or_nonempty with h | h
  · subst P
    exact reduce_empty_piece G C F B base k hk hbase
  · exact reduce_nonempty_independent_piece G C F P B base k hk h hP hweight hBP hfree hbase

end
end HadwigerConstant.Nguyen
