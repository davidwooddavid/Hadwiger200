import HadwigerConstant.Knitting.PartialForestDegree
import HadwigerConstant.Knitting.PartialForestRealisation
import Mathlib.Data.Nat.Find

/-!
# Proper partial knits and the three further Liu--Rolek--Yu choices

This is the initial extremal choice in the proof of Theorem 2 of Liu,
Rolek and Yu (arXiv:1811.07482v2). A partial knit is represented by its
actual terminal trees. The order bound is exactly one less than the
ambient graph order. After the two forest minima, an ordered pair of
separated terminals maximises the two nonemptiness priorities and then
the number of vertices at outside distance at most two from that pair.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
open PartialForest

universe u v
variable {V : Type u} [Fintype V] {I : Type v}
  {G : SimpleGraph V} {groups : I → Finset V}

/-- An ordered pair of terminals in distinct components of one owner,
with the paper's two minimum partial-knit criteria. -/
structure Configuration (G : SimpleGraph V) (groups : I → Finset V) where
  forest : PartialForest G groups
  minimum : forest.IsMinimum (Fintype.card V - 1)
  left : ForestPiece G groups
  right : ForestPiece G groups
  left_mem : left ∈ forest.components
  right_mem : right ∈ forest.components
  distinct : left ≠ right
  same_owner : left.owner = right.owner
  x : V
  y : V
  x_root : x ∈ left.roots
  y_root : y ∈ right.roots

namespace Configuration

variable (C : Configuration G groups)

lemma order_lt (hn : 0 < Fintype.card V) : C.forest.order < Fintype.card V := by
  have h := C.minimum.1
  omega

lemma outside_nonempty (hn : 0 < Fintype.card V) :
    (Finset.univ \ C.forest.vertices).Nonempty := by
  apply Finset.card_pos.mp
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have h := C.order_lt hn
  change C.forest.vertices.card < Fintype.card V at h
  omega

lemma x_mem : C.x ∈ C.forest.vertices :=
  C.forest.component_subset C.left C.left_mem (C.left.tree.contains C.x_root)

lemma y_mem : C.y ∈ C.forest.vertices :=
  C.forest.component_subset C.right C.right_mem (C.right.tree.contains C.y_root)

lemma x_ne_y : C.x ≠ C.y := by
  intro h
  exact Finset.disjoint_left.mp
    (C.forest.disjoint C.left C.left_mem C.right C.right_mem C.distinct)
    (C.left.tree.contains C.x_root) (h ▸ C.right.tree.contains C.y_root)

/-- The first outside neighbourhood of an endpoint. -/
noncomputable def first (z : V) : Finset V := G.neighborFinset z \ C.forest.vertices

/-- The next outside layer, with the first layer and forest removed. -/
noncomputable def second (z : V) : Finset V :=
  (Finset.univ.biUnion fun a : V =>
    if a ∈ C.first z then G.neighborFinset a else ∅) \ (C.first z ∪ C.forest.vertices)

noncomputable def regions : Finset V :=
  C.first C.x ∪ C.second C.x ∪ C.first C.y ∪ C.second C.y

lemma mem_first (z a : V) : a ∈ C.first z ↔ G.Adj z a ∧ a ∉ C.forest.vertices := by
  simp [first, SimpleGraph.mem_neighborFinset]

lemma mem_second (z a : V) : a ∈ C.second z ↔
    a ∉ C.first z ∧ a ∉ C.forest.vertices ∧ ∃ b ∈ C.first z, G.Adj b a := by
  simp only [second, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨b, hb⟩, hna, hnF⟩
    by_cases hb' : b ∈ C.first z
    · exact ⟨hna, hnF, b, hb', (G.mem_neighborFinset b a).mp (by simpa only [if_pos hb'] using hb)⟩
    · simp only [if_neg hb', Finset.notMem_empty] at hb
  · rintro ⟨hna, hnF, b, hb, hba⟩
    exact ⟨⟨b, by simpa only [if_pos hb] using (G.mem_neighborFinset b a).mpr hba⟩, hna, hnF⟩

lemma regions_card_le : C.regions.card ≤ Fintype.card V := Finset.card_le_univ _

/-- Encoding the three successive maxima as one bounded natural number. -/
noncomputable def score : ℕ :=
  (if (C.first C.x).Nonempty then 2 * (Fintype.card V + 1) else 0) +
  (if (C.first C.y).Nonempty then Fintype.card V + 1 else 0) + C.regions.card

lemma score_le : C.score ≤ 4 * (Fintype.card V + 1) := by
  have h := C.regions_card_le
  unfold score
  split_ifs <;> omega

end Configuration

/-- The initial singleton forest makes a proper partial knit whenever
there are fewer terminals than vertices. Failure of realisation then
supplies the two separated terminals. -/
theorem exists_configuration [Fintype I]
    (hdisj : Pairwise fun i j => Disjoint (groups i) (groups j))
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hproper : (Finset.univ.biUnion groups).card < Fintype.card V)
    (hnot : ¬ Nonempty (TerminalRealisation G groups)) :
    Nonempty (Configuration G groups) := by
  obtain ⟨F, hF⟩ := exists_minimum_of_terminal_count (G := G)
    (Fintype.card V - 1) hdisj (by omega)
  obtain ⟨A, hA, B, hB, x, hx, y, hy, hne, howner, _⟩ :=
    F.terminals_in_distinct_components hnonempty hnot
  exact ⟨⟨F, hF, A, B, hA, hB, hne, howner, x, y, hx, hy⟩⟩

/-- A bounded natural-valued function on a nonempty type attains its maximum. -/
theorem exists_nat_maximum {α : Type*} (f : α → ℕ) (bound : ℕ)
    (hα : Nonempty α) (hbound : ∀ a, f a ≤ bound) :
    ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨a₀⟩ := hα
  let P : ℕ → Prop := fun n => ∃ a, f a = n
  have hmax := Nat.findGreatest_spec (P := P) (hbound a₀) (show P (f a₀) from ⟨a₀, rfl⟩)
  obtain ⟨a, ha⟩ := hmax
  refine ⟨a, fun b => ?_⟩
  by_contra h
  have hlt : Nat.findGreatest P bound < f b := by omega
  exact (Nat.findGreatest_is_greatest hlt (hbound b)) ⟨b, rfl⟩

/-- The three further extremal choices in the primary proof. -/
def IsExtremal (C : Configuration G groups) : Prop :=
  ∀ D : Configuration G groups, D.score ≤ C.score

theorem exists_extremal_configuration [Fintype I]
    (hdisj : Pairwise fun i j => Disjoint (groups i) (groups j))
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hproper : (Finset.univ.biUnion groups).card < Fintype.card V)
    (hnot : ¬ Nonempty (TerminalRealisation G groups)) :
    ∃ C : Configuration G groups, IsExtremal C := by
  exact exists_nat_maximum Configuration.score (4 * (Fintype.card V + 1))
    (exists_configuration hdisj hnonempty hproper hnot) Configuration.score_le

namespace IsExtremal

variable {C : Configuration G groups} (hC : IsExtremal C)
include hC

lemma first_left_priority (D : Configuration G groups) (hD : (D.first D.x).Nonempty) :
    (C.first C.x).Nonempty := by
  by_contra h
  have hs := hC D
  have hc := C.regions_card_le
  have hd := D.regions_card_le
  unfold Configuration.score at hs
  simp only [if_pos hD, if_neg h] at hs
  split_ifs at hs <;> omega

lemma first_right_priority (D : Configuration G groups)
    (hDx : (D.first D.x).Nonempty) (hDy : (D.first D.y).Nonempty) :
    (C.first C.y).Nonempty := by
  have hCx := hC.first_left_priority D hDx
  by_contra h
  have hs := hC D
  have hc := C.regions_card_le
  have hd := D.regions_card_le
  unfold Configuration.score at hs
  simp only [if_pos hDx, if_pos hDy, if_pos hCx, if_neg h] at hs
  omega

lemma regions_maximum (D : Configuration G groups)
    (hx : (D.first D.x).Nonempty ↔ (C.first C.x).Nonempty)
    (hy : (D.first D.y).Nonempty ↔ (C.first C.y).Nonempty) :
    D.regions.card ≤ C.regions.card := by
  have hs := hC D
  unfold Configuration.score at hs
  have hx' : (if (D.first D.x).Nonempty then 2 * (Fintype.card V + 1) else 0) =
      (if (C.first C.x).Nonempty then 2 * (Fintype.card V + 1) else 0) := if_congr hx rfl rfl
  have hy' : (if (D.first D.y).Nonempty then Fintype.card V + 1 else 0) =
      (if (C.first C.y).Nonempty then Fintype.card V + 1 else 0) := if_congr hy rfl rfl
  rw [hx', hy'] at hs
  omega

end IsExtremal

end HadwigerConstant.Knitting.LRY
