import HadwigerConstant.Graph.Density

/-!
# The interval-counting step of the path-density lemma

In paper `path:density`, min-cost-flow potentials give positive-length
intervals, divided among `q` paths with disjoint interiors on each path.
Graph edges imply interval intersection. This file formalises the final
edge-counting step. Constructing the potentials is a separate obligation.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Neighbours with smaller left endpoint, charged to the later endpoint. -/
noncomputable def earlierNeighbors (left : V → ℝ) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ left w < left v

/-- Neighbours with larger left endpoint, paired with the earlier-neighbour sum. -/
noncomputable def laterNeighbors (left : V → ℝ) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ left v < left w

/-- Neighbours in the same equal-left-endpoint group. -/
noncomputable def equalNeighbors (left : V → ℝ) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ left w = left v

lemma earlier_later_sum_eq (left : V → ℝ) :
    (∑ v, (earlierNeighbors G left v).card) = ∑ v, (laterNeighbors G left v).card := by
  simp only [earlierNeighbors, laterNeighbors, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  simp only [G.adj_comm]

lemma degree_partition (left : V → ℝ) (v : V) :
    G.degree v = (earlierNeighbors G left v).card + (laterNeighbors G left v).card +
      (equalNeighbors G left v).card := by
  classical
  rw [← G.card_neighborFinset_eq_degree v]
  have hset : G.neighborFinset v =
      (earlierNeighbors G left v ∪ laterNeighbors G left v) ∪ equalNeighbors G left v := by
    ext w
    simp only [G.mem_neighborFinset, Finset.mem_union, earlierNeighbors, laterNeighbors,
      equalNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      rcases lt_trichotomy (left w) (left v) with h | h | h
      · exact Or.inl (Or.inl ⟨hw, h⟩)
      · exact Or.inr ⟨hw, h⟩
      · exact Or.inl (Or.inr ⟨hw, h⟩)
    · tauto
  have h₁ : Disjoint (earlierNeighbors G left v) (laterNeighbors G left v) := by
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    simp only [earlierNeighbors, laterNeighbors, Finset.mem_filter, Finset.mem_univ,
      true_and] at hw₁ hw₂
    exact lt_asymm hw₁.2 hw₂.2
  have h₂ : Disjoint (earlierNeighbors G left v ∪ laterNeighbors G left v)
      (equalNeighbors G left v) := by
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    obtain ⟨_, heq⟩ := Finset.mem_filter.mp hw₂ |>.2
    rcases Finset.mem_union.mp hw₁ with hearly | hlate
    · exact (ne_of_lt ((Finset.mem_filter.mp hearly).2.2)) heq
    · exact (ne_of_lt ((Finset.mem_filter.mp hlate).2.2)) heq.symm
  rw [hset, Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁]

/-- The charging calculation in `path:density`, separated from the interval construction. -/
theorem edge_count_of_ordered_bounds (left : V → ℝ) (q : ℕ)
    (hearly : ∀ v, (earlierNeighbors G left v).card ≤ q)
    (hequal : ∀ v, (equalNeighbors G left v).card + 1 ≤ q) :
    2 * edgeCount G ≤ (3 * q - 1) * Fintype.card V := by
  classical
  have hsumearly : (∑ v, (earlierNeighbors G left v).card) ≤ q * Fintype.card V := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun v _ => hearly v)
  have hsumequal : (∑ v, (equalNeighbors G left v).card) + Fintype.card V ≤
      q * Fintype.card V := by
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using
      Finset.sum_le_sum (s := Finset.univ) (fun v _ => hequal v)
  have hsum := congrArg (fun f : V → ℕ => ∑ v, f v) (funext (degree_partition G left))
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_degrees_eq_twice_edgeCount, ← earlier_later_sum_eq] at hsum
  have hmain : 2 * edgeCount G + Fintype.card V ≤ 3 * q * Fintype.card V := by
    nlinarith
  rw [Nat.sub_mul, Nat.one_mul]
  exact Nat.le_sub_of_add_le hmain

/-- Interval data supplied by the flow-potential argument in `path:density`.
The same-family condition is precisely the disjoint-interior ordering, and
all intervals have strictly positive length. -/
structure IntervalRepresentation (q : ℕ) where
  left : V → ℝ
  right : V → ℝ
  family : V → Fin q
  positive : ∀ v, left v < right v
  ordered : ∀ v w, v ≠ w → family v = family w → right v ≤ left w ∨ right w ≤ left v
  intersects : ∀ v w, G.Adj v w → left v ≤ right w ∧ left w ≤ right v

namespace IntervalRepresentation
variable {G} {q : ℕ} (I : IntervalRepresentation G q)

/-- At most one earlier interval from each path can contain the current left endpoint. -/
lemma earlier_card_le (v : V) : (earlierNeighbors G I.left v).card ≤ q := by
  have hinj : Set.InjOn I.family (earlierNeighbors G I.left v) := by
    intro a ha b hb hab
    by_contra hne
    obtain ⟨_, haedge, halt⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hbedge, hblt⟩ := Finset.mem_filter.mp hb
    have hva := (I.intersects v a haedge).1
    have hvb := (I.intersects v b hbedge).1
    rcases I.ordered a b hne hab with hab | hba <;> linarith
  have hcard := Finset.card_image_iff.mpr hinj
  have hbound := Finset.card_le_univ ((earlierNeighbors G I.left v).image I.family)
  rw [hcard] at hbound
  simpa using hbound

/-- An equal-left-endpoint group, including its chosen vertex, has at most q members. -/
lemma equal_card_add_one_le (v : V) : (equalNeighbors G I.left v).card + 1 ≤ q := by
  let S := insert v (equalNeighbors G I.left v)
  have hleft : ∀ a ∈ S, I.left a = I.left v := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rfl
    · exact (Finset.mem_filter.mp ha).2.2
  have hinj : Set.InjOn I.family S := by
    intro a ha b hb hab
    by_contra hne
    have hla := hleft a ha
    have hlb := hleft b hb
    rcases I.ordered a b hne hab with hab | hba
    · have hpos := I.positive a
      linarith
    · have hpos := I.positive b
      linarith
  have hv : v ∉ equalNeighbors G I.left v := by simp [equalNeighbors]
  have hcard := Finset.card_image_iff.mpr hinj
  have hbound := Finset.card_le_univ (S.image I.family)
  rw [hcard] at hbound
  simpa [S, Finset.card_insert_of_notMem hv] using hbound

/-- The final edge-count bound in `path:density`, given its proved interval data. -/
theorem edge_count_bound (I : IntervalRepresentation G q) : 2 * edgeCount G ≤ (3 * q - 1) * Fintype.card V :=
  edge_count_of_ordered_bounds G I.left q I.earlier_card_le I.equal_card_add_one_le

/-- Restrict the same interval data to an induced vertex set, as the paper does
when applying the count to every subset of the path-system vertices. -/
def induce (I : IntervalRepresentation G q) (S : Set V) :
    IntervalRepresentation (G.induce S) q where
  left v := I.left v.val
  right v := I.right v.val
  family v := I.family v.val
  positive v := I.positive v.val
  ordered v w hvw hfamily := I.ordered v.val w.val (fun h => hvw (Subtype.ext h)) hfamily
  intersects v w h := I.intersects v.val w.val h

/-- The real edge-count formulation used in `path:density`. -/
theorem real_edge_count_bound (I : IntervalRepresentation G q) (hq : 1 ≤ q) :
    (edgeCount G : ℝ) ≤ ((3 * (q : ℝ) - 1) / 2) * Fintype.card V := by
  have h := I.edge_count_bound
  have hn : 1 ≤ 3 * q := by omega
  have hreal : (2 : ℝ) * edgeCount G ≤ (3 * (q : ℝ) - 1) * Fintype.card V := by
    exact_mod_cast h
  linarith

/-- The exact interval-count consequence for every vertex subset in the paper. -/
theorem induced_real_edge_count_bound (I : IntervalRepresentation G q) (hq : 1 ≤ q)
    (S : Set V) :
    (edgeCount (G.induce S) : ℝ) ≤
      ((3 * (q : ℝ) - 1) / 2) * Fintype.card S :=
  (I.induce S).real_edge_count_bound hq

end IntervalRepresentation
end HadwigerConstant.Paths
