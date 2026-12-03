import HadwigerConstant.Extraction.PairChoosability

/-!
# Small-order list colouring without a clique

This is the full paper Lemma `ext2:small-order` (7.3). The complement
matching partition is coloured by the proved Erdos-Rubin-Taylor
induction. Its exact number of parts gives the paper's floor bound.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open Graph

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Paper7.3 in choosability form. The integer division is the floor
of `(v(G)+h-1)/2`, with no omitted parity case. -/
theorem choosable_of_cliqueFree (G : SimpleGraph V) (h : ℕ) (hh : 2 ≤ h)
    (hfree : G.CliqueFree h) : Choosable G ((Fintype.card V + h - 1) / 2) := by
  classical
  obtain ⟨P, hP⟩ := exists_pairPartition h hh hfree (Finset.univ : Finset V)
  have hcount : P.parts.card ≤ (Fintype.card V + h - 1) / 2 := by
    simp only [Finset.card_univ] at hP
    omega
  intro L hL
  have hsize : ∀ x ∈ P.parts.biUnion id, P.parts.card ≤ (L x).card :=
    fun x _ => hcount.trans (hL x)
  obtain ⟨g, hg⟩ := colorable_pair_parts G P.parts P.nonempty P.size_le P.independent L hsize
  have hguniv : IsPartialColoring G L Finset.univ g := by simpa only [P.cover] using hg
  exact ⟨SimpleGraph.Coloring.mk g (fun {x y} hxy =>
    hguniv.2 x (Finset.mem_univ x) y (Finset.mem_univ y) hxy),
    fun x => hguniv.1 x (Finset.mem_univ x)⟩

/-- The whole statement of paper `ext2:small-order`7.3. -/
theorem small_order_listChromaticNumber (G : SimpleGraph V) (h : ℕ) (hh : 2 ≤ h)
    (hfree : G.CliqueFree h) :
    listChromaticNumber G ≤ (Fintype.card V + h - 1) / 2 :=
  listChromaticNumber_le_iff_choosable.mpr (choosable_of_cliqueFree G h hh hfree)

end HadwigerConstant.Extraction
