import HadwigerConstant.Nguyen.PieceReduction
import HadwigerConstant.Nguyen.TemplateBudgets

/-!
# The simultaneous reduction of all original colour classes

An explicit finite induction retains all original vertex colours while
reducing successive independent classes. The global floor-weight budget
guarantees at least k free colours at each step.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped BigOperators Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V]

/-- The graph-independent residual data of one actually reduced class. -/
structure ReducedPiece (F : V → Finset ℕ) (P : Finset V) (k : ℕ) where
  q : ℕ
  q_le : q ≤ forbiddenWeight F P / k
  removed : Finset V
  removed_subset : removed ⊆ P
  weight_bound : q * k ≤ forbiddenWeight F removed
  n : ℕ
  count : n = forbiddenWeight F P / k - q + 1
  part : Fin n → Finset V
  disjoint : Pairwise fun i j => Disjoint (part i) (part j)
  cover : Finset.univ.biUnion part = P \ removed
  fit : ∀ i, forbiddenWeight F (part i) < k

def PieceReduction.data {G : SimpleGraph V} {C : Finset ℕ} {F : V → Finset ℕ}
    {P B : Finset V} {base : V → ℕ} {k : ℕ}
    (R : PieceReduction G C F P B base k) : ReducedPiece F P k :=
  ⟨R.q, R.q_le, R.removed, R.removed_subset, R.weight_bound,
    R.n, R.count, R.part, R.disjoint, R.cover, R.fit⟩

/-- The final colouring is shared by all classes, rather than separately
chosen colours that might conflict between different original classes. -/
structure FamilyReduction (G : SimpleGraph V) (C : Finset ℕ) (F : V → Finset ℕ)
    {m : ℕ} (P : Fin m → Finset V) (B : Finset V) (base : V → ℕ) (k : ℕ) where
  data : ∀ i, ReducedPiece F (P i) k
  colour : V → ℕ
  proper : IsPartialColoring G (fun _ => C)
    (B ∪ Finset.univ.biUnion (fun i => (data i).removed)) colour
  base_fixed : ∀ x ∈ B, colour x = base x
  forbidden : ∀ i, ∀ x ∈ (data i).removed, colour x ∉ F x
  colour_bound : ∀ i, (((data i).removed).image colour).card ≤ (data i).q

/-- An exact head-tail identity for actual finite vertex unions. -/
theorem fin_biUnion_succ {m : ℕ} (P : Fin (m + 1) → Finset V) :
    Finset.univ.biUnion P = P 0 ∪ Finset.univ.biUnion (fun i : Fin m => P i.succ) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  exact Fin.exists_fin_succ

/-- Nguyen Lemma4.5's actual colouring reduction. The budget is expressed
using colours already used on the fixed base, so the theorem can be
iterated without replacing the graph or its forbidden sets. -/
theorem reduce_independent_family (G : SimpleGraph V) (C : Finset ℕ)
    (F : V → Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ C.card)
    (m : ℕ) (P : Fin m → Finset V) (B : Finset V) (base : V → ℕ)
    (hP : ∀ i, G.IsIndepSet (P i : Set V))
    (hdisjoint : Pairwise fun i j => Disjoint (P i) (P j))
    (hweight : ∀ i, ∀ x ∈ P i, (F x).card < k)
    (hBP : ∀ i, Disjoint B (P i))
    (hbase : IsPartialColoring G (fun _ => C) B base)
    (hbudget : (B.image base).card + (∑ i, forbiddenWeight F (P i) / k) ≤ 2 * k - 1) :
    Nonempty (FamilyReduction G C F P B base k) := by
  induction m generalizing B base with
  | zero =>
    refine ⟨{
      data := fun i => Fin.elim0 i
      colour := base
      proper := by simpa using hbase
      base_fixed := fun _ _ => rfl
      forbidden := fun i => Fin.elim0 i
      colour_bound := fun i => Fin.elim0 i }⟩
  | succ m ih =>
    have hfree : k ≤ (C \ B.image base).card :=
      free_palette_card_ge C B base k hk hC (by omega)
    obtain ⟨head⟩ := reduce_independent_piece G C F (P 0) B base k hk (hP 0)
      (hweight 0) (hBP 0) hfree hbase
    let B' := B ∪ head.removed
    have hBP' (i : Fin m) : Disjoint B' (P i.succ) := by
      apply Finset.disjoint_union_left.mpr
      refine ⟨hBP i.succ, ?_⟩
      have hne : (0 : Fin (m + 1)) ≠ i.succ := by
        intro h
        have h' := congrArg Fin.val h
        simp only [Fin.val_zero, Fin.val_succ] at h'
        omega
      exact (hdisjoint hne).mono_left head.removed_subset
    have hbaseImage : B.image head.colour = B.image base :=
      Finset.image_congr (fun x hx => head.base_fixed x hx)
    have hnewImage : (B'.image head.colour).card ≤ (B.image base).card + head.q := by
      change ((B ∪ head.removed).image head.colour).card ≤ _
      rw [Finset.image_union, hbaseImage]
      have h := Finset.card_union_le (B.image base) (head.removed.image head.colour)
      have hc := head.colour_bound
      omega
    have hnewBudget : (B'.image head.colour).card +
        (∑ i : Fin m, forbiddenWeight F (P i.succ) / k) ≤ 2 * k - 1 := by
      rw [Fin.sum_univ_succ] at hbudget
      have hq := head.q_le
      omega
    obtain ⟨tail⟩ := ih (fun i : Fin m => P i.succ) B' head.colour
      (fun i => hP i.succ)
      (fun i j hij => hdisjoint (fun heq => hij (Fin.succ_injective _ heq)))
      (fun i => hweight i.succ) hBP' head.proper hnewBudget
    let data : ∀ i : Fin (m + 1), ReducedPiece F (P i) k :=
      Fin.cases head.data (fun i => tail.data i)
    have hdata0 : data 0 = head.data := rfl
    have hdataSucc (i : Fin m) : data i.succ = tail.data i := rfl
    have hunion : Finset.univ.biUnion (fun i => (data i).removed) =
        head.removed ∪ Finset.univ.biUnion (fun i => (tail.data i).removed) := by
      rw [fin_biUnion_succ]
      rfl
    refine ⟨{
      data := data
      colour := tail.colour
      proper := ?_
      base_fixed := ?_
      forbidden := ?_
      colour_bound := ?_ }⟩
    · rw [hunion, ← Finset.union_assoc]
      exact tail.proper
    · intro x hx
      exact (tail.base_fixed x (Finset.mem_union_left head.removed hx)).trans (head.base_fixed x hx)
    · intro i
      refine Fin.cases ?_ (fun j => tail.forbidden j) i
      intro x hx
      change x ∈ head.removed at hx
      rw [tail.base_fixed x (Finset.mem_union_right B hx)]
      exact head.forbidden x hx
    · intro i
      refine Fin.cases ?_ (fun j => tail.colour_bound j) i
      change (head.removed.image tail.colour).card ≤ head.q
      have heq : head.removed.image tail.colour = head.removed.image head.colour :=
        Finset.image_congr (fun x hx => tail.base_fixed x (Finset.mem_union_right B hx))
      rw [heq]
      exact head.colour_bound

end
end HadwigerConstant.Nguyen
