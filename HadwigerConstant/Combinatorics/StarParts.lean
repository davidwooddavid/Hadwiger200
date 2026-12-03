import HadwigerConstant.Combinatorics.StarCounts

/-!
# Centres, leaves and neighbour demands of terminal parts

This file supplies the finite part data and exact counts used to
construct the endpoint pairs in Lemma `root:junctionstars` (10.4).
No graph-theoretic realisation is assumed in these combinatorial data.
-/

set_option autoImplicit false

namespace HadwigerConstant.JunctionStarParts

universe u v
variable {V : Type u} {I : Type v} [DecidableEq V]

/-- Non-singleton parts in Lemma10.4. -/
abbrev Large (groups : I → Finset V) := {i : I // 2 ≤ (groups i).card}

noncomputable instance largeFintype [Fintype I] (groups : I → Finset V) : Fintype (Large groups) :=
  Fintype.ofFinite _

/-- The union of the original terminal parts in Lemma10.4. -/
def terminalVertices [Fintype I] (groups : I → Finset V) : Finset V := Finset.univ.biUnion groups

/-- The cardinality `N` of the original terminal union in Lemma10.4. -/
theorem card_terminalVertices [Fintype I] (groups : I → Finset V)
    (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    (terminalVertices groups).card = JunctionStarCounts.terminals (fun i => (groups i).card) := by
  rw [terminalVertices, Finset.card_biUnion (fun i _ j _ hij => hd hij)]
  rfl

/-- A centre in each part and one other terminal in every non-singleton
part. The latter will be paired with its centre in Lemma10.4. -/
structure Centers (groups : I → Finset V) where
  center : I → V
  center_mem : ∀ i, center i ∈ groups i
  firstLeaf : (i : Large groups) → ↥((groups i.val).erase (center i.val))

/-- Choose exactly the centres and first leaves specified in the proof
of Lemma10.4, using nonemptiness of every terminal part. -/
theorem exists_centers (groups : I → Finset V) (hne : ∀ i, (groups i).Nonempty) :
    Nonempty (Centers groups) := by
  classical
  choose center hcenter using hne
  have hleaf (i : Large groups) : ((groups i.val).erase (center i.val)).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (hcenter i.val)]
    have h := i.property
    omega
  choose first hfirst using hleaf
  exact ⟨{ center := center, center_mem := hcenter, firstLeaf := fun i => ⟨first i, hfirst i⟩ }⟩

namespace Centers

variable {groups : I → Finset V} (S : Centers groups)

/-- The `r-1` terminals other than the centre of a non-singleton part. -/
def leaves (i : Large groups) : Finset V := (groups i.val).erase (S.center i.val)

/-- The `r-2` terminals whose pairing starts will be chosen neighbours
of the centre in Lemma10.4. -/
def demands (i : Large groups) : Finset V := (S.leaves i).erase (S.firstLeaf i).val

/-- Indices of the non-singleton pairs in Lemma10.4. -/
abbrev PairIndex := Σ i : Large groups, ↥(S.leaves i)

/-- Indices of the additional neighbour choices in Lemma10.4. -/
abbrev DemandIndex := Σ i : Large groups, ↥(S.demands i)

/-- The first leaf is one of the `r-1` non-centre terminals. -/
theorem firstLeaf_mem (i : Large groups) : (S.firstLeaf i).val ∈ S.leaves i :=
  (S.firstLeaf i).property

/-- Exact non-centre terminal count in Lemma10.4. -/
theorem card_leaves (i : Large groups) : (S.leaves i).card = (groups i.val).card - 1 :=
  Finset.card_erase_of_mem (S.center_mem i.val)

/-- Exact extra-neighbour count for one part in Lemma10.4. -/
theorem card_demands (i : Large groups) : (S.demands i).card = (groups i.val).card - 2 := by
  rw [demands, Finset.card_erase_of_mem (S.firstLeaf_mem i), S.card_leaves]
  omega

include S in
/-- Every part has size at least one, as used by the endpoint-count
identities of Lemma10.4. -/
theorem size_pos (i : I) : 1 ≤ (groups i).card :=
  Finset.card_pos.mpr ⟨S.center i, S.center_mem i⟩

/-- Total number of additional selected neighbours in Lemma10.4. -/
theorem card_DemandIndex [Fintype I] : Fintype.card S.DemandIndex =
    JunctionStarCounts.extraNeighbours (fun i => (groups i).card) := by
  classical
  simp only [DemandIndex, Fintype.card_sigma, Fintype.card_coe, S.card_demands]
  rw [← Finset.sum_subtype (F := largeFintype groups)
    (Finset.univ.filter fun i => 2 ≤ (groups i).card) (by simp)
      (fun i => (groups i).card - 2)]
  simp [JunctionStarCounts.extraNeighbours, Finset.sum_filter]

/-- Total number of pairs contributed by non-singleton parts in
Lemma10.4 is exactly `d=N-g`. -/
theorem card_PairIndex [Fintype I] : Fintype.card S.PairIndex =
    JunctionStarCounts.terminals (fun i => (groups i).card) - Fintype.card I := by
  classical
  simp only [PairIndex, Fintype.card_sigma, Fintype.card_coe, S.card_leaves]
  rw [← Finset.sum_subtype (F := largeFintype groups)
    (Finset.univ.filter fun i => 2 ≤ (groups i).card) (by simp)
      (fun i => (groups i).card - 1)]
  rw [Finset.sum_filter]
  have heq : (∑ i, if 2 ≤ (groups i).card then (groups i).card - 1 else 0) =
      ∑ i, ((groups i).card - 1) := by
    apply Finset.sum_congr rfl
    intro i _
    have h := S.size_pos i
    split_ifs <;> omega
  rw [heq]
  exact JunctionStarCounts.sum_excess _ S.size_pos

/-- Centres of different parts are distinct, by the partition
disjointness in Lemma10.4. -/
theorem center_injective (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Function.Injective S.center := by
  intro i j heq
  by_contra hij
  exact Finset.disjoint_left.mp (hd hij) (S.center_mem i) (heq.symm ▸ S.center_mem j)

/-- Singleton terminals to be protected by the separate pairs in
Lemma10.4. The unique terminal is its chosen centre. -/
def singletonVertices [Fintype I] : Finset V :=
  (Finset.univ.filter fun i => (groups i).card = 1).image S.center

/-- The singleton-terminal set has exactly the paper's count `g_1`. -/
theorem card_singletonVertices [Fintype I]
    (hd : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    S.singletonVertices.card = JunctionStarCounts.singletons (fun i => (groups i).card) := by
  rw [singletonVertices, Finset.card_image_of_injective _ (S.center_injective hd)]
  rfl

/-- Every protected singleton is an original terminal in Lemma10.4. -/
theorem singletonVertices_subset [Fintype I] : S.singletonVertices ⊆ terminalVertices groups := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, S.center_mem i⟩

/-- The singleton-terminal set contains every vertex of each singleton
part, for the protection clause of the star scheme in Lemma10.4. -/
theorem mem_singletonVertices [Fintype I] (i : I) (hi : (groups i).card = 1)
    (v : V) (hv : v ∈ groups i) : v ∈ S.singletonVertices := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hi
  have hcenter : S.center i = z := by simpa [hz] using S.center_mem i
  have hvz : v = z := by simpa [hz] using hv
  apply Finset.mem_image.mpr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hcenter.trans hvz.symm⟩

end Centers
end HadwigerConstant.JunctionStarParts
