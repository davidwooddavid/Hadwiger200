import HadwigerConstant.Extraction.PartialColoring
import Mathlib

/-!
# The complement matching partition in small-order list colouring

Paper Lemma `ext2:small-order` (7.3) uses independent pairs together
with a clique of unmatched vertices. We construct a maximal matching
in the complement by repeatedly deleting a nonadjacent pair until the
remaining vertices form a clique. The proof only requires maximality,
which is also the property of the paper's maximum matching that is used.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- A partition into independent nonempty parts of order at most two,
as supplied by a matching in the complement in7.3. -/
structure PairPartition (G : SimpleGraph V) (U : Finset V) where
  parts : Finset (Finset V)
  cover : parts.biUnion id = U
  nonempty : ∀ p ∈ parts, p.Nonempty
  size_le : ∀ p ∈ parts, p.card ≤ 2
  disjoint : ∀ p ∈ parts, ∀ q ∈ parts, p ≠ q → Disjoint p q
  independent : ∀ p ∈ parts, G.IsIndepSet (p : Set V)

namespace PairPartition

/-- Each actual matching part lies in the vertex set that it partitions. -/
theorem part_subset {U : Finset V} (P : PairPartition G U) {p : Finset V}
    (hp : p ∈ P.parts) : p ⊆ U := by
  intro x hx
  have hm : x ∈ P.parts.biUnion id := Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
  simpa only [P.cover] using hm

end PairPartition

omit [DecidableEq V] in
/-- Every clique in a K_h-subgraph-free graph has fewer than h vertices. -/
theorem clique_card_lt {h : ℕ} (hfree : G.CliqueFree h) (U : Finset V)
    (hclique : G.IsClique (U : Set V)) : U.card < h := by
  by_contra hn
  obtain ⟨S, hSU, hS⟩ := Finset.exists_subset_card_eq (Nat.le_of_not_gt hn)
  exact hfree S ⟨fun x hx y hy hxy => hclique (hSU hx) (hSU hy) hxy, hS⟩

/-- The exact part-count estimate from the complement matching in7.3.
The recursive pairs form a matching, and the final unmatched set is a
clique of order below h. -/
theorem exists_pairPartition (h : ℕ) (_hh : 2 ≤ h) (hfree : G.CliqueFree h) :
    ∀ U : Finset V, ∃ P : PairPartition G U,
      2 * P.parts.card ≤ U.card + (h - 1) := by
  classical
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hclique : G.IsClique (U : Set V)
    · let P := U.image (fun x => ({x} : Finset V))
      have hcard : P.card = U.card := Finset.card_image_of_injective _
        (fun x y heq => Finset.singleton_injective heq)
      have hsmall := clique_card_lt hfree U hclique
      refine ⟨{
        parts := P
        cover := ?_
        nonempty := ?_
        size_le := ?_
        disjoint := ?_
        independent := ?_ }, ?_⟩
      · ext x
        simp [P]
      · intro p hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.singleton_nonempty x
      · intro p hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        simp
      · intro p hp q hq hpq
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hq
        simpa using (show x ≠ y from fun he => hpq (he ▸ rfl))
      · intro p hp
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        simp [SimpleGraph.IsIndepSet]
      · change 2 * P.card ≤ _
        rw [hcard]
        omega
    · obtain ⟨x, y, hxy, hnonadj⟩ := G.not_isClique_iff.mp hclique
      let p : Finset V := {x.val, y.val}
      have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
      have hpU : p ⊆ U := by
        intro z hz
        rcases (show z = x.val ∨ z = y.val by simpa [p] using hz) with rfl | rfl
        · exact x.property
        · exact y.property
      have hpcard : p.card = 2 := by simp [p, hne]
      let W := U \ p
      have hWcard : W.card + 2 = U.card := by
        simpa only [W, hpcard] using Finset.card_sdiff_add_card_eq_card hpU
      have hWlt : W ⊂ U := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun he => by have hc := congrArg Finset.card he; omega⟩
      obtain ⟨Q, hQ⟩ := ih W hWlt
      have hpnot : p ∉ Q.parts := by
        intro hp
        have hxW := Q.part_subset hp (show x.val ∈ p by simp [p])
        exact (Finset.mem_sdiff.mp hxW).2 (by simp [p])
      have hpDisjoint : ∀ q ∈ Q.parts, Disjoint p q := by
        intro q hq
        apply Finset.disjoint_left.mpr
        intro z hzp hzq
        exact (Finset.mem_sdiff.mp (Q.part_subset hq hzq)).2 hzp
      have hpInd : G.IsIndepSet (p : Set V) := by
        intro a ha b hb hab
        simp only [p, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hnonadj
        · exact fun hedge => hnonadj hedge.symm
        · exact (hab rfl).elim
      refine ⟨{
        parts := insert p Q.parts
        cover := ?_
        nonempty := ?_
        size_le := ?_
        disjoint := ?_
        independent := ?_ }, ?_⟩
      · rw [Finset.biUnion_insert, Q.cover]
        exact Finset.union_sdiff_of_subset hpU
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨x.val, by simp [p]⟩
        · exact Q.nonempty q hq
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hpcard.le
        · exact Q.size_le q hq
      · intro q hq r hr hqr
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hpDisjoint r ((Finset.mem_insert.mp hr).resolve_left (Ne.symm hqr))
        · rcases Finset.mem_insert.mp hr with rfl | hr
          · exact (hpDisjoint q hq).symm
          · exact Q.disjoint q hq r hr hqr
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hpInd
        · exact Q.independent q hq
      · change 2 * (insert p Q.parts).card ≤ _
        rw [Finset.card_insert_of_notMem hpnot]
        omega

end HadwigerConstant.Extraction
