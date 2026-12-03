import HadwigerConstant.Graph.SeparationExistence

/-!
# The finite decomposition tree in the localisation proof

Paper `sg:localisation` recursively splits induced graphs at nontrivial
separations of order less than `k`. It stops exactly when a node has at most
`k` vertices or is `k`-connected. Every branch below stores the actual separation
and both actual induced child vertex sets. Lists of nodes retain multiplicity.
The manuscript's potential `max(|S|-k,0)` gives the stated `2|S|²+1` node bound.
-/

namespace HadwigerConstant.Graph

open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- Paper `sg:localisation`: an actual finite tree of induced-separation splits. -/
inductive SeparationDecomposition (G : SimpleGraph V) (k : ℕ) : Finset V → Type u
  | leaf (S : Finset V)
      (stop : S.card ≤ k ∨ VertexConnected (G.induce (S : Set V)) k) :
      SeparationDecomposition G k S
  | split {S : Finset V} (large : k < S.card)
      (T : Separation (G.induce (S : Set V)))
      (nontrivial : T.Nontrivial) (small : T.order < k)
      (left : SeparationDecomposition G k (T.left.image Subtype.val))
      (right : SeparationDecomposition G k (T.right.image Subtype.val)) :
      SeparationDecomposition G k S

namespace SeparationDecomposition

variable {k : ℕ} {S : Finset V}

omit [DecidableEq V] in
/-- The actual vertex type of an induced node has the displayed finite order
in the counting argument of paper `sg:localisation`. -/
private theorem card_induced_set (S : Finset V) : Fintype.card (S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The left induced child in `sg:localisation` has strictly fewer vertices. -/
theorem left_card_lt (T : Separation (G.induce (S : Set V))) (hT : T.Nontrivial) :
    (T.left.image Subtype.val).card < S.card := by
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  simpa only [Separation.flip, card_induced_set] using T.flip.right_card_lt hT.symm

/-- The right induced child in `sg:localisation` has strictly fewer vertices. -/
theorem right_card_lt (T : Separation (G.induce (S : Set V))) (hT : T.Nontrivial) :
    (T.right.image Subtype.val).card < S.card := by
  rw [Finset.card_image_of_injective _ Subtype.val_injective]
  simpa only [card_induced_set] using T.right_card_lt hT

/-- Both induced child sets in `sg:localisation` lie in their parent set. -/
theorem child_subset (T : Separation (G.induce (S : Set V))) :
    T.left.image Subtype.val ⊆ S ∧ T.right.image Subtype.val ⊆ S := by
  constructor <;> intro x hx <;> obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx <;> exact y.property

/-- The two child vertex sets cover the parent in `sg:localisation`. -/
theorem child_union (T : Separation (G.induce (S : Set V))) :
    T.left.image Subtype.val ∪ T.right.image Subtype.val = S := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (child_subset T).1 h
    · exact (child_subset T).2 h
  · intro hx
    rcases T.mem_left_or_right ⟨x, hx⟩ with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨x, hx⟩, h, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨x, hx⟩, h, rfl⟩)

/-- Exact vertex accounting for the potential argument in `sg:localisation`. -/
theorem child_card_sum (T : Separation (G.induce (S : Set V))) :
    (T.left.image Subtype.val).card + (T.right.image Subtype.val).card = S.card + T.order := by
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_image_of_injective _ Subtype.val_injective]
  have h := Finset.card_union_add_card_inter T.left T.right
  rw [T.cover, Finset.card_univ] at h
  simpa only [card_induced_set, Separation.order, Separation.separator] using h.symm

/-- A recursive decomposition exists before any sampling, as required in `sg:localisation`. -/
theorem exists_decomposition (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    Nonempty (SeparationDecomposition G k S) := by
  have aux (n : ℕ) : ∀ S : Finset V, S.card = n → Nonempty (SeparationDecomposition G k S) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hn
      by_cases hstop : S.card ≤ k ∨ VertexConnected (G.induce (S : Set V)) k
      · exact ⟨.leaf S hstop⟩
      · have hlarge : k < S.card := Nat.lt_of_not_ge (fun h => hstop (Or.inl h))
        have hnot : ¬ VertexConnected (G.induce (S : Set V)) k := fun h => hstop (Or.inr h)
        have hcard : k < Fintype.card (S : Set V) := by simpa only [card_induced_set] using hlarge
        obtain ⟨T, hT, hsmall⟩ := exists_separation_of_not_vertexConnected k hcard hnot
        obtain ⟨left⟩ := ih (T.left.image Subtype.val).card (by simpa only [← hn] using left_card_lt T hT)
          (T.left.image Subtype.val) rfl
        obtain ⟨right⟩ := ih (T.right.image Subtype.val).card (by simpa only [← hn] using right_card_lt T hT)
          (T.right.image Subtype.val) rfl
        exact ⟨.split hlarge T hT hsmall left right⟩
  exact aux S.card S rfl

/-- All node sets of `sg:localisation`, retaining repeated occurrences. -/
def nodeSets : {S : Finset V} → SeparationDecomposition G k S → List (Finset V)
  | _, .leaf S _ => [S]
  | S, .split _ _ _ _ left right => S :: (nodeSets left ++ nodeSets right)

/-- The leaf vertex sets in the decomposition of `sg:localisation`. -/
def leafSets : {S : Finset V} → SeparationDecomposition G k S → List (Finset V)
  | _, .leaf S _ => [S]
  | _, .split _ _ _ _ left right => leafSets left ++ leafSets right

/-- All separators before sampling in `sg:localisation`, retaining multiplicity. -/
def separatorSets : {S : Finset V} → SeparationDecomposition G k S → List (Finset V)
  | _, .leaf _ _ => []
  | _, .split _ T _ _ left right =>
      T.separator.image Subtype.val :: (separatorSets left ++ separatorSets right)

/-- The number of split nodes in the full binary tree of `sg:localisation`. -/
def internalCount : {S : Finset V} → SeparationDecomposition G k S → ℕ
  | _, .leaf _ _ => 0
  | _, .split _ _ _ _ left right => 1 + internalCount left + internalCount right

/-- A full binary decomposition has exactly twice as many total nodes as split
nodes, plus one, as used in paper `sg:localisation`. -/
theorem nodeSets_length (D : SeparationDecomposition G k S) :
    D.nodeSets.length = 2 * D.internalCount + 1 := by
  induction D with
  | leaf S hstop => simp [nodeSets, internalCount]
  | split hlarge T hT hsmall left right ihleft ihright =>
      simp only [nodeSets, List.length_cons, List.length_append, ihleft, ihright, internalCount]
      omega

/-- The manuscript's nonnegative potential does not increase in total across
the children of a split in `sg:localisation`. -/
theorem child_potential_sum_le (T : Separation (G.induce (S : Set V)))
    (hT : T.Nontrivial) (hsmall : T.order < k) :
    ((T.left.image Subtype.val).card - k) + ((T.right.image Subtype.val).card - k) ≤ S.card - k := by
  have hleft := left_card_lt T hT
  have hright := right_card_lt T hT
  have hsum := child_card_sum T
  omega

/-- The depth and level-potential argument of `sg:localisation`, written
inductively, bounds the number of split nodes by `|S| * max(|S|-k,0)`. -/
theorem internalCount_le_card_mul_potential (D : SeparationDecomposition G k S) :
    D.internalCount ≤ S.card * (S.card - k) := by
  induction D with
  | leaf S hstop => simp [internalCount]
  | @split S hlarge T hT hsmall left right ihleft ihright =>
      have hleft := left_card_lt T hT
      have hright := right_card_lt T hT
      have hpotential := child_potential_sum_le T hT hsmall
      have hmulleft := Nat.mul_le_mul_right ((T.left.image Subtype.val).card - k)
        (show (T.left.image Subtype.val).card ≤ S.card - 1 by omega)
      have hmulright := Nat.mul_le_mul_right ((T.right.image Subtype.val).card - k)
        (show (T.right.image Subtype.val).card ≤ S.card - 1 by omega)
      have hmulpotential := Nat.mul_le_mul_left (S.card - 1) hpotential
      have hpos : 1 ≤ S.card - k := by omega
      have hcardpos : 1 ≤ S.card := by omega
      simp only [internalCount]
      nlinarith [Nat.sub_add_cancel hcardpos]

/-- The exact total-node bound stated in paper `sg:localisation`. -/
theorem nodeSets_length_le (D : SeparationDecomposition G k S) :
    D.nodeSets.length ≤ 2 * S.card ^ 2 + 1 := by
  rw [D.nodeSets_length]
  have h := D.internalCount_le_card_mul_potential
  have hmul := Nat.mul_le_mul_left S.card (Nat.sub_le S.card k)
  nlinarith

/-- Every leaf stops for exactly one of the permitted reasons in `sg:localisation`. -/
theorem leaf_stop (D : SeparationDecomposition G k S) (L : Finset V) (hL : L ∈ D.leafSets) :
    L.card ≤ k ∨ VertexConnected (G.induce (L : Set V)) k := by
  induction D with
  | leaf S hstop =>
      have hLS : L = S := List.mem_singleton.mp hL
      subst L
      exact hstop
  | split hlarge T hT hsmall left right ihleft ihright =>
      rcases List.mem_append.mp hL with h | h
      · exact ihleft h
      · exact ihright h

/-- All leaves remain induced subsets of the original parent in `sg:localisation`. -/
theorem leaf_subset (D : SeparationDecomposition G k S) (L : Finset V) (hL : L ∈ D.leafSets) :
    L ⊆ S := by
  induction D with
  | leaf S hstop =>
      have hLS : L = S := List.mem_singleton.mp hL
      subst L
      exact Finset.Subset.refl S
  | split hlarge T hT hsmall left right ihleft ihright =>
      rcases List.mem_append.mp hL with h | h
      · exact (ihleft h).trans (child_subset T).1
      · exact (ihright h).trans (child_subset T).2

/-- Every separator in the original decomposition has fewer than `k` vertices,
as needed before sampling in paper `sg:localisation`. -/
theorem separator_small (D : SeparationDecomposition G k S) (Z : Finset V)
    (hZ : Z ∈ D.separatorSets) : Z.card < k := by
  induction D with
  | leaf S hstop => simp [separatorSets] at hZ
  | split hlarge T hT hsmall left right ihleft ihright =>
      rcases List.mem_cons.mp hZ with rfl | hZ
      · rw [Finset.card_image_of_injective _ Subtype.val_injective]
        exact hsmall
      · rcases List.mem_append.mp hZ with h | h
        · exact ihleft h
        · exact ihright h

/-- The family of all separators and all leaves in `sg:localisation` contains
exactly one item per node, with all repeated occurrences retained. -/
theorem separator_leaf_length (D : SeparationDecomposition G k S) :
    D.separatorSets.length + D.leafSets.length = D.nodeSets.length := by
  induction D with
  | leaf S hstop => simp [separatorSets, leafSets, nodeSets]
  | split hlarge T hT hsmall left right ihleft ihright =>
      simp only [separatorSets, leafSets, nodeSets, List.length_cons, List.length_append]
      omega

/-- The exact real-parameter event-family bound used in paper `sg:localisation`. -/
theorem separator_leaf_length_le (D : SeparationDecomposition G k S) (n : ℝ)
    (hcard : (S.card : ℝ) ≤ n) :
    ((D.separatorSets.length + D.leafSets.length : ℕ) : ℝ) ≤ 2 * n ^ 2 + 1 := by
  rw [D.separator_leaf_length]
  have hbound : (D.nodeSets.length : ℝ) ≤ 2 * (S.card : ℝ) ^ 2 + 1 := by
    exact_mod_cast D.nodeSets_length_le
  have hnonnegative : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith

end SeparationDecomposition

end

end HadwigerConstant.Graph
