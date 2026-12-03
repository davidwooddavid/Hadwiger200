import HadwigerConstant.Graph.Elementary
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Greedy list colouring from degeneracy

This file proves paper Lemma `del:elementary` (iii), using the preceding
real-parameter definition of degeneracy over every non-null subgraph.
The subgraph and induced-subgraph conditions are proved equivalent.
The one-vertex extension forbids at most one colour per neighbour and chooses
a remaining list colour. Finite-set induction then constructs the colouring
in reverse deletion order. No elimination-order equivalence or degeneracy
colouring theorem is assumed. The integer bound is `floor(d) + 1`, which also
gives the paper's real upper bound `d + 1`.
-/

namespace HadwigerConstant.Graph

open scoped Classical

universe u v

variable {V : Type u} {α : Type v} {G : SimpleGraph V}

/-- Elementary degree interface for the definition preceding `del:elementary`.
The cardinality form permits comparison independently of finite-enumeration instances. -/
theorem degree_eq_nat_card_neighborSet {W : Type*} (H : SimpleGraph W) (x : W)
    [Fintype (H.neighborSet x)] : H.degree x = Nat.card (H.neighborSet x) := by
  rw [← H.card_neighborSet_eq_degree x, Nat.card_eq_fintype_card]

/-- Elementary interface for `del:elementary` (iii): changing the expression for
an equal induced vertex set does not change the cardinality of a neighbourhood. -/
theorem induced_neighbor_card_congr {S T : Set V} (hST : S = T)
    (x : S) (y : T) (hxy : x.val = y.val) :
    Nat.card ((G.induce S).neighborSet x) = Nat.card ((G.induce T).neighborSet y) := by
  subst T
  have heq : x = y := Subtype.ext hxy
  subst y
  rfl

/-- Elementary interface for `del:elementary` (iii): transport a list colouring
between two equal expressions for its induced vertex set. -/
theorem listColorable_induce_congr (L : V → Finset α) {S T : Set V} (hST : S = T) :
    ListColorable (G.induce S) (fun x => L x.val) ↔
      ListColorable (G.induce T) (fun x => L x.val) := by
  subst T
  rfl

variable [Fintype V]

/-- The real-parameter degeneracy definition preceding paper `del:elementary`.
The parameter is nonnegative, and every non-null actual subgraph has a vertex
whose degree in that subgraph is at most the parameter. -/
def Degenerate (G : SimpleGraph V) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∀ H : G.Subgraph, H.verts.Nonempty →
    ∃ x : H.verts, (H.coe.degree x : ℝ) ≤ d

/-- Elementary interface for paper `del:elementary` (iii): induced subgraphs
suffice because deleting edges cannot increase vertex degrees. -/
theorem degenerate_iff_induced (d : ℝ) :
    Degenerate G d ↔ 0 ≤ d ∧ ∀ S : Set V, S.Nonempty →
      ∃ x : S, ((G.induce S).degree x : ℝ) ≤ d := by
  constructor
  · rintro ⟨hd, hsub⟩
    refine ⟨hd, ?_⟩
    intro S hS
    have h := hsub ((⊤ : G.Subgraph).induce S) hS
    simp only [degree_eq_nat_card_neighborSet] at h ⊢
    rw [G.induce_eq_coe_induce_top S]
    exact h
  · rintro ⟨hd, hinduced⟩
    refine ⟨hd, ?_⟩
    intro H hH
    obtain ⟨x, hx⟩ := hinduced H.verts hH
    refine ⟨x, ?_⟩
    have hle : H.coe ≤ G.induce H.verts := fun _ _ hxy => H.adj_sub hxy
    exact (Nat.cast_le.mpr (H.coe.degree_le_of_le (v := x) hle)).trans hx

/-- Paper `del:elementary` (iii), its greedy one-vertex extension step.
The vertex `a` is added after the rest of the induced graph has been coloured. -/
theorem listColorable_insert_vertex (S : Set V) (a : V) (ha : a ∉ S)
    (L : V → Finset α)
    (hrest : ListColorable (G.induce S) (fun x => L x.val))
    (hdegree : (G.induce (insert a S)).degree ⟨a, Set.mem_insert a S⟩ < (L a).card) :
    ListColorable (G.induce (insert a S)) (fun x => L x.val) := by
  classical
  obtain ⟨cR, hcR⟩ := hrest
  let T : Set V := insert a S
  let added : T := ⟨a, Set.mem_insert a S⟩
  have neighbor_mem (x : (G.induce T).neighborFinset added) : x.val.val ∈ S := by
    have hadj := ((G.induce T).mem_neighborFinset added x.val).mp x.property
    have hne : x.val.val ≠ a := fun heq => hadj.ne (Subtype.ext heq.symm)
    exact (Set.mem_insert_iff.mp x.val.property).resolve_left hne
  let forbidden : Finset α := ((G.induce T).neighborFinset added).attach.image
    (fun x => cR ⟨x.val.val, neighbor_mem x⟩)
  have forbidden_card : forbidden.card ≤ (G.induce T).degree added := by
    calc
      forbidden.card ≤ ((G.induce T).neighborFinset added).attach.card :=
        Finset.card_image_le
      _ = (G.induce T).degree added := by simp
  obtain ⟨colour, hcolour, hnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (forbidden_card.trans_lt hdegree)
  have mem_forbidden (x : S) (hax : G.Adj a x.val) : cR x ∈ forbidden := by
    let y : T := ⟨x.val, Set.mem_insert_of_mem a x.property⟩
    have hy : y ∈ (G.induce T).neighborFinset added :=
      ((G.induce T).mem_neighborFinset added y).mpr hax
    exact Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
  let c (x : T) : α := if hx : x.val = a then colour
    else cR ⟨x.val, (Set.mem_insert_iff.mp x.property).resolve_left hx⟩
  have rest_unchanged (x : S) :
      c ⟨x.val, Set.mem_insert_of_mem a x.property⟩ = cR x := by
    have hx : x.val ≠ a := fun heq => ha (heq ▸ x.property)
    simp [c, hx]
  refine ⟨SimpleGraph.Coloring.mk c ?_, ?_⟩
  · intro x y hxy heq
    have hambient : G.Adj x.val y.val := hxy
    by_cases hx : x.val = a
    · by_cases hy : y.val = a
      · exact hxy.ne (Subtype.ext (hx.trans hy.symm))
      · apply hnot
        have heq' : colour = cR ⟨y.val, (Set.mem_insert_iff.mp y.property).resolve_left hy⟩ := by
          simpa [c, hx, hy] using heq
        rw [heq']
        exact mem_forbidden _ (by simpa only [hx] using hambient)
    · by_cases hy : y.val = a
      · apply hnot
        have heq' : cR ⟨x.val, (Set.mem_insert_iff.mp x.property).resolve_left hx⟩ = colour := by
          simpa [c, hx, hy] using heq
        rw [← heq']
        exact mem_forbidden _ (by simpa only [hy] using hambient.symm)
      · apply cR.valid (show (G.induce S).Adj
          ⟨x.val, (Set.mem_insert_iff.mp x.property).resolve_left hx⟩
          ⟨y.val, (Set.mem_insert_iff.mp y.property).resolve_left hy⟩ from hambient)
        exact (rest_unchanged
          ⟨x.val, (Set.mem_insert_iff.mp x.property).resolve_left hx⟩).symm.trans
            (heq.trans (rest_unchanged
              ⟨y.val, (Set.mem_insert_iff.mp y.property).resolve_left hy⟩))
  · intro x
    change c x ∈ L x.val
    by_cases hx : x.val = a
    · simpa [c, hx] using hcolour
    · simpa [c, hx] using hcR
        ⟨x.val, (Set.mem_insert_iff.mp x.property).resolve_left hx⟩

/-- Paper `del:elementary` (iii), the finite reverse-deletion induction.
Remove a low-degree vertex, colour the smaller set, then add that vertex back
using the greedy one-vertex extension. This works over any palette type. -/
theorem listColorable_of_induced_degree_bound (q : ℕ)
    (hdegree : ∀ S : Set V, S.Nonempty → ∃ x : S, (G.induce S).degree x ≤ q)
    (L : V → Finset α) (hL : ∀ x, q + 1 ≤ (L x).card) : ListColorable G L := by
  classical
  have colour_on (S : Finset V) :
      ListColorable (G.induce (S : Set V)) (fun x => L x.val) := by
    refine Finset.strongInductionOn S ?_
    intro S ih
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx⟩ := hdegree (S : Set V) hS
      have hxS : x.val ∈ S := x.property
      have hrest := ih (S.erase x.val) (Finset.erase_ssubset hxS)
      have hset : insert x.val (↑(S.erase x.val) : Set V) = (S : Set V) := by
        simpa only [Finset.coe_insert] using
          congrArg (fun T : Finset V => (T : Set V)) (Finset.insert_erase hxS)
      have hx' : Nat.card ((G.induce (S : Set V)).neighborSet x) ≤ q := by
        simpa only [degree_eq_nat_card_neighborSet] using hx
      have hstrict : Nat.card ((G.induce (S : Set V)).neighborSet x) < (L x.val).card :=
        (Nat.lt_succ_of_le hx').trans_le (hL x.val)
      have hstep : Nat.card ((G.induce (insert x.val (↑(S.erase x.val) : Set V))).neighborSet
          ⟨x.val, Set.mem_insert x.val _⟩) < (L x.val).card := by
        rw [induced_neighbor_card_congr hset ⟨x.val, Set.mem_insert x.val _⟩ x rfl]
        exact hstrict
      have hextend := listColorable_insert_vertex (G := G)
        (↑(S.erase x.val) : Set V) x.val (by simp) L hrest
          (by simpa only [degree_eq_nat_card_neighborSet] using hstep)
      exact (listColorable_induce_congr (G := G) L hset).mp hextend
    · letI : IsEmpty (S : Set V) := ⟨fun x => hS ⟨x.val, x.property⟩⟩
      exact ⟨SimpleGraph.Coloring.ofIsEmpty, fun x => isEmptyElim x⟩
  obtain ⟨c, hc⟩ := colour_on Finset.univ
  refine ⟨SimpleGraph.Coloring.mk (fun x => c ⟨x, Finset.mem_univ x⟩) ?_,
    fun x => hc ⟨x, Finset.mem_univ x⟩⟩
  intro x y hxy
  exact c.valid hxy

/-- Paper `del:elementary` (iii), integer predicate form of the greedy bound. -/
theorem choosable_of_induced_degree_bound (q : ℕ)
    (hdegree : ∀ S : Set V, S.Nonempty → ∃ x : S, (G.induce S).degree x ≤ q) :
    Choosable G (q + 1) := by
  intro L hL
  exact listColorable_of_induced_degree_bound q hdegree L hL

/-- Paper `del:elementary` (iii): integer degrees permit flooring the real parameter. -/
theorem Degenerate.choosable_floor {d : ℝ} (h : Degenerate G d) :
    Choosable G (⌊d⌋₊ + 1) := by
  apply choosable_of_induced_degree_bound ⌊d⌋₊
  intro S hS
  obtain ⟨x, hx⟩ := ((degenerate_iff_induced d).mp h).2 S hS
  exact ⟨x, Nat.le_floor hx⟩

/-- Paper `del:elementary` (iii), with the strongest immediate integer upper bound. -/
theorem Degenerate.listChromaticNumber_le_floor {d : ℝ} (h : Degenerate G d) :
    listChromaticNumber G ≤ ⌊d⌋₊ + 1 :=
  listChromaticNumber_le_iff_choosable.mpr h.choosable_floor

/-- Paper `del:elementary` (iii), exactly its real-parameter conclusion. -/
theorem Degenerate.listChromaticNumber_le {d : ℝ} (h : Degenerate G d) :
    (listChromaticNumber G : ℝ) ≤ d + 1 := by
  calc
    (listChromaticNumber G : ℝ) ≤ ((⌊d⌋₊ + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h.listChromaticNumber_le_floor
    _ = (⌊d⌋₊ : ℝ) + 1 := by simp
    _ ≤ d + 1 := add_le_add (Nat.floor_le h.1) le_rfl

end HadwigerConstant.Graph
