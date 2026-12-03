import HadwigerConstant.Graph.ContractionCounts
import HadwigerConstant.Graph.Massed
import HadwigerConstant.Graph.RootAugmentation

/-!
# Actual edge deletion, separator restoration and incident counts

The non-root edge deletion in Section4 creates no new small rooted
separation, because every common neighbour of crossed edge ends would
have to lie in the separator. Deleting the actual edge also lowers the
incident non-root count by exactly one.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Delete exactly the unordered pair uv from the graph. -/
def deleteSingleEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G.deleteEdges {s(u, v)}

omit [Fintype V] [DecidableEq V] in
@[simp] lemma deleteSingleEdge_adj (u v x y : V) :
    (deleteSingleEdge G u v).Adj x y ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  simp [deleteSingleEdge]

omit [Fintype V] [DecidableEq V] in
lemma deleteSingleEdge_le (u v : V) : deleteSingleEdge G u v ≤ G :=
  G.deleteEdges_le _

/-- If deletion lets uv cross a separator, each original common neighbour
is in that separator. Both edges to the neighbour survive deletion. -/
theorem commonNeighbours_subset_separator_of_deleted_cross {u v : V} (huv : G.Adj u v)
    (T : Separation (deleteSingleEdge G u v))
    (huL : u ∈ T.left) (huR : u ∉ T.right) (hvR : v ∈ T.right) (hvL : v ∉ T.left) :
    commonNeighbours G u v ⊆ T.separator := by
  intro w hw
  obtain ⟨huw, hvw⟩ := (mem_commonNeighbours G u v w).mp hw
  have huw' : (deleteSingleEdge G u v).Adj u w := by
    apply (deleteSingleEdge_adj u v u w).mpr
    refine ⟨huw, ?_⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact hvw.ne h.2.symm
    · exact huv.ne h.1
  have hvw' : (deleteSingleEdge G u v).Adj v w := by
    apply (deleteSingleEdge_adj u v v w).mpr
    refine ⟨hvw, ?_⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with h | h
    · exact huv.ne h.1.symm
    · exact huw.ne h.2.symm
  have hwL : w ∈ T.left := by
    by_contra hn
    have hwR := (T.mem_left_or_right w).resolve_left hn
    exact T.no_cross u huL huR w hwR hn huw'
  have hwR : w ∈ T.right := by
    by_contra hn
    exact T.no_cross w hwL hn v hvR hvL hvw'.symm
  exact Finset.mem_inter.mpr ⟨hwL, hwR⟩

/-- More common neighbours than separator vertices restore the deleted
edge without changing either side, separator or order. -/
def Separation.restoreDeletedEdge {u v : V} (huv : G.Adj u v)
    (T : Separation (deleteSingleEdge G u v))
    (hmany : T.order < (commonNeighbours G u v).card) : Separation G where
  left := T.left
  right := T.right
  cover := T.cover
  no_cross := by
    intro x hx hxr y hy hyl hxy
    by_cases heq : s(x, y) = s(u, v)
    · have hbound : (commonNeighbours G u v).card ≤ T.order := by
        rcases Sym2.eq_iff.mp heq with h | h
        · exact Finset.card_le_card (commonNeighbours_subset_separator_of_deleted_cross huv T
            (h.1 ▸ hx) (h.1 ▸ hxr) (h.2 ▸ hy) (h.2 ▸ hyl))
        · have hsub := commonNeighbours_subset_separator_of_deleted_cross huv T.flip
            (h.2 ▸ hy) (h.2 ▸ hyl) (h.1 ▸ hx) (h.1 ▸ hxr)
          have hc := Finset.card_le_card hsub
          simpa only [Separation.order, Separation.separator, Separation.flip, Finset.inter_comm] using hc
      exact not_lt_of_ge hbound hmany
    · exact T.no_cross x hx hxr y hy hyl ((deleteSingleEdge_adj u v x y).mpr ⟨hxy, heq⟩)

/-- The incident-edge set loses precisely the deleted edge when it was counted. -/
lemma incidentEdges_deleteSingleEdge (u v : V) (Y : Finset V) :
    incidentEdges (deleteSingleEdge G u v) Y = (incidentEdges G Y).erase s(u, v) := by
  ext ⟨⟨x, y⟩⟩
  simp only [mem_incidentEdges_pair, deleteSingleEdge_adj, Finset.mem_erase]
  tauto

/-- Deleting an edge never increases an incident-edge count. -/
lemma rho_deleteSingleEdge_le (u v : V) (Y : Finset V) :
    rho (deleteSingleEdge G u v) Y ≤ rho G Y := by
  unfold rho
  rw [incidentEdges_deleteSingleEdge]
  exact Finset.card_erase_le

/-- The exact one-edge incident loss, including an edge joining two
non-roots, which is counted once. -/
lemma rho_deleteSingleEdge_add_one {u v : V} (huv : G.Adj u v) (Y : Finset V)
    (hY : u ∈ Y ∨ v ∈ Y) :
    rho (deleteSingleEdge G u v) Y + 1 = rho G Y := by
  have he : s(u, v) ∈ incidentEdges G Y := (mem_incidentEdges_pair G Y u v).mpr ⟨huv, hY⟩
  unfold rho
  rw [incidentEdges_deleteSingleEdge]
  exact Finset.card_erase_add_one he

/-- The literal second-mass preservation under edge deletion. Every
small rooted separation restores to an original separation on the same
vertices, so the original second condition applies unchanged. -/
theorem second_mass_deleteSingleEdge {u v : V} (huv : G.Adj u v)
    (roots : Finset V) (mass : ℝ)
    (hsecond : ∀ T : Separation G, T.Nontrivial → roots ⊆ T.left → T.order < roots.card →
      (rho G (T.right \ T.left) : ℝ) ≤ mass * (T.right \ T.left).card)
    (hcommon : roots.card ≤ (commonNeighbours G u v).card) :
    ∀ T : Separation (deleteSingleEdge G u v), T.Nontrivial → roots ⊆ T.left →
      T.order < roots.card →
      (rho (deleteSingleEdge G u v) (T.right \ T.left) : ℝ) ≤ mass * (T.right \ T.left).card := by
  intro T hT hrooted horder
  let R := T.restoreDeletedEdge huv (horder.trans_le hcommon)
  have hbound := hsecond R hT hrooted horder
  have hle := rho_deleteSingleEdge_le (G := G) u v (T.right \ T.left)
  exact (show (rho (deleteSingleEdge G u v) (T.right \ T.left) : ℝ) ≤
    (rho G (T.right \ T.left) : ℝ) by exact_mod_cast hle).trans hbound

end HadwigerConstant.Graph
