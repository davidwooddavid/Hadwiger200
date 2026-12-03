import HadwigerConstant.Graph.Linkedness
import HadwigerConstant.Graph.DistinctNeighbours

/-!
# The linked star construction

This file follows Lemma `root:junctionstars` (10.4). A star scheme records
the actual endpoint pairs produced by the paper's neighbour choices and
singleton protection. Given its linkage, whole path vertex sets form the
connected disjoint realisation. Construction of the scheme and its exact
pair count are separate obligations until proved below.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u v w
variable {V : Type u} {I : Type v} {E : Type w} {G : SimpleGraph V}

/-- Endpoint data in the proof of Lemma `root:junctionstars`.
Owned pairs form the non-singleton stars. Unowned pairs protect
singleton terminals and their path interiors will be discarded. -/
structure JunctionStarScheme (G : SimpleGraph V) (groups : I → Finset V) (E : Type w) where
  ends : E → Bool → V
  ends_injective : Function.Injective (Function.uncurry ends)
  owner : E → Option I
  center : I → V
  center_mem : ∀ i, center i ∈ groups i
  center_end : ∀ i, 2 ≤ (groups i).card →
    ∃ e, owner e = some i ∧ ends e false = center i
  start_adjacent : ∀ e i, owner e = some i →
    ends e false = center i ∨ G.Adj (center i) (ends e false)
  terminal_end : ∀ i, 2 ≤ (groups i).card → ∀ x ∈ groups i,
    x = center i ∨ ∃ e, owner e = some i ∧ ends e true = x
  singleton_end : ∀ i, (groups i).card = 1 → ∀ x ∈ groups i,
    ∃ e b, ends e b = x ∧ owner e = none

namespace JunctionStarScheme

variable {groups : I → Finset V} (S : JunctionStarScheme G groups E)

/-- The union of linkage paths belonging to a non-singleton part in
the star construction of Lemma10.4. Star edges add no new vertices. -/
def ownedVertices (Q : Linkage G S.ends) (i : I) : Set V :=
  {x | ∃ e, S.owner e = some i ∧ x ∈ (Q.path e).vertices}

/-- The centre belongs to its group's path union, because one of the
prescribed pairs uses the centre as an end. -/
theorem center_mem_owned (Q : Linkage G S.ends) (i : I) (hi : 2 ≤ (groups i).card) :
    S.center i ∈ S.ownedVertices Q i := by
  obtain ⟨e, he, hend⟩ := S.center_end i hi
  refine ⟨e, he, ?_⟩
  rw [← hend, ← Q.start_eq]
  exact (Q.path e).start_mem

/-- The union of the paths and the star edges at its centre is connected,
as required for a non-singleton part in Lemma10.4. -/
theorem connected_ownedVertices (Q : Linkage G S.ends) (i : I) (hi : 2 ≤ (groups i).card) :
    (G.induce (S.ownedVertices Q i)).Connected := by
  have hc := S.center_mem_owned Q i hi
  apply G.induce_connected_of_patches (S.center i) hc
  rintro x ⟨e, he, hx⟩
  have hsub : (Q.path e).vertices ⊆ S.ownedVertices Q i := fun _ hv => ⟨e, he, hv⟩
  have hstart : S.ends e false ∈ (Q.path e).vertices := by
    rw [← Q.start_eq]
    exact (Q.path e).start_mem
  rcases S.start_adjacent e i he with hend | hadj
  · have hcpath : S.center i ∈ (Q.path e).vertices := hend ▸ hstart
    exact ⟨(Q.path e).vertices, hsub, hcpath, hx,
      (Q.path e).connected_vertices.preconnected ⟨_, hcpath⟩ ⟨_, hx⟩⟩
  · have hsingleton : (G.induce ({S.center i} : Set V)).Connected :=
      (singletonCliqueModel G (S.center i)).connected 0
    have hconn := SimpleGraph.connected_induce_union hsingleton.preconnected
      (Q.path e).connected_vertices.preconnected (Set.mem_singleton _) hstart hadj
    exact ⟨{S.center i} ∪ (Q.path e).vertices,
      Set.union_subset (Set.singleton_subset_iff.mpr hc) hsub,
      Or.inl (Set.mem_singleton _), Or.inr hx,
      hconn.preconnected ⟨_, Or.inl (Set.mem_singleton _)⟩ ⟨_, Or.inr hx⟩⟩

/-- Every terminal of a non-singleton part belongs to its realised path
union in Lemma10.4. -/
theorem terminals_in_ownedVertices (Q : Linkage G S.ends) (i : I)
    (hi : 2 ≤ (groups i).card) : (groups i : Set V) ⊆ S.ownedVertices Q i := by
  intro x hx
  rcases S.terminal_end i hi x hx with hxc | ⟨e, he, hend⟩
  · exact hxc ▸ S.center_mem_owned Q i hi
  · refine ⟨e, he, ?_⟩
    rw [← hend, ← Q.finish_eq]
    exact (Q.path e).finish_mem

/-- Different parts use disjoint linkage paths in the construction of
Lemma10.4, so their path unions are disjoint. -/
theorem ownedVertices_disjoint (Q : Linkage G S.ends) :
    Pairwise fun i j => Disjoint (S.ownedVertices Q i) (S.ownedVertices Q j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨e, he, hx⟩ ⟨f, hf, hy⟩
  have hef : e ≠ f := by
    intro hef
    subst f
    exact hij (Option.some.inj (he.symm.trans hf))
  exact Set.disjoint_left.mp (Q.disjoint hef) hx hy

/-- A protected singleton terminal cannot lie on an owned path of a
different non-singleton part. The protecting path may later be discarded. -/
theorem singleton_avoids_owned (Q : Linkage G S.ends) (i : I)
    (hi : (groups i).card = 1) (x : V) (hx : x ∈ groups i) (j : I) :
    x ∉ S.ownedVertices Q j := by
  obtain ⟨e, b, hend, he⟩ := S.singleton_end i hi x hx
  have hxpath : x ∈ (Q.path e).vertices := by
    cases b with
    | false => rw [← hend, ← Q.start_eq]; exact (Q.path e).start_mem
    | true => rw [← hend, ← Q.finish_eq]; exact (Q.path e).finish_mem
  rintro ⟨f, hf, hxf⟩
  have hef : e ≠ f := by
    intro hef
    subst f
    have hbad := he.symm.trans hf
    simp at hbad
  exact Set.disjoint_left.mp (Q.disjoint hef) hxpath hxf

/-- The final path/star union argument of Lemma `root:junctionstars`.
All singleton terminals are protected, and their branch sets keep only
the singleton itself. No bound on a non-singleton part's size is imposed. -/
def toTerminalRealisation (Q : Linkage G S.ends)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Knitting.TerminalRealisation G groups := by
  classical
  let B (i : I) : Set V :=
    if 2 ≤ (groups i).card then S.ownedVertices Q i else (groups i : Set V)
  have hsmall (i : I) (hi : ¬ 2 ≤ (groups i).card) : (groups i).card = 1 := by
    have hpos := Finset.card_pos.mpr (hnonempty i)
    omega
  refine
    { model :=
        { branch := B
          connected := ?_
          disjoint := ?_
          adjacent := by intro i j h; exact h.elim }
      contains := ?_ }
  · intro i
    by_cases hi : 2 ≤ (groups i).card
    · have hdef : B i = S.ownedVertices Q i := if_pos hi
      rw [hdef]
      exact S.connected_ownedVertices Q i hi
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hsmall i hi)
      have hdef : B i = ({x} : Set V) := by simp [B, hx]
      rw [hdef]
      exact (singletonCliqueModel G x).connected 0
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    by_cases hi : 2 ≤ (groups i).card
    · have hxown : x ∈ S.ownedVertices Q i := by simpa only [B, if_pos hi] using hxi
      by_cases hj : 2 ≤ (groups j).card
      · have hyown : x ∈ S.ownedVertices Q j := by simpa only [B, if_pos hj] using hxj
        exact Set.disjoint_left.mp (S.ownedVertices_disjoint Q hij) hxown hyown
      · have hxgroup : x ∈ groups j := by simpa only [B, if_neg hj, Finset.mem_coe] using hxj
        exact S.singleton_avoids_owned Q j (hsmall j hj) x hxgroup i hxown
    · have hxgroup : x ∈ groups i := by simpa only [B, if_neg hi, Finset.mem_coe] using hxi
      by_cases hj : 2 ≤ (groups j).card
      · have hyown : x ∈ S.ownedVertices Q j := by simpa only [B, if_pos hj] using hxj
        exact S.singleton_avoids_owned Q i (hsmall i hi) x hxgroup j hyown
      · have hygroup : x ∈ groups j := by simpa only [B, if_neg hj, Finset.mem_coe] using hxj
        exact Finset.disjoint_left.mp (hdisjoint hij) hxgroup hygroup
  · intro i x hx
    change x ∈ B i
    by_cases hi : 2 ≤ (groups i).card
    · simpa only [B, if_pos hi] using S.terminals_in_ownedVertices Q i hi hx
    · simpa only [B, if_neg hi] using hx

include S in
/-- Apply the exact linkedness input to the star scheme, including the
proved padding step when fewer pairs are needed than the linkedness. -/
theorem realisable_of_linked [Fintype V] [DecidableEq V] [Fintype E]
    {j : ℕ} (hlinked : Linked G j) (hcount : Fintype.card E ≤ j)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j)) :
    Nonempty (Knitting.TerminalRealisation G groups) := by
  obtain ⟨Q⟩ := hlinked.linkage_of_card_le hcount S.ends S.ends_injective
  exact ⟨S.toTerminalRealisation Q hnonempty hdisjoint⟩

end JunctionStarScheme
end HadwigerConstant.Graph
