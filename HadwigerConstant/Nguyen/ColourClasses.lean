import HadwigerConstant.Nguyen.Templates
import HadwigerConstant.Graph.RealParameters

/-!
# The actual original independent colour classes

Nguyen's chromatic argument uses one fixed proper colouring of the actual
induced graph. These classes partition its actual vertex domain. Empty
classes are harmless and may be retained, so no isolated graph vertices need
to be added merely to make an auxiliary class nonempty.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- The original independent colour class, as a literal subset of U. -/
def colourClass (U : Finset V) {m : ℕ} (c : (G.induce (U : Set V)).Coloring (Fin m))
    (i : Fin m) : Finset V := U.filter (fun v => ∃ hv : v ∈ U, c ⟨v, hv⟩ = i)

/-- Every original colour class lies in the actual induced vertex domain. -/
theorem colourClass_subset (U : Finset V) {m : ℕ} (c : (G.induce (U : Set V)).Coloring (Fin m))
    (i : Fin m) : colourClass U c i ⊆ U := Finset.filter_subset _ _

/-- A class member has exactly its named colour in the original colouring. -/
theorem colourClass_colour (U : Finset V) {m : ℕ} (c : (G.induce (U : Set V)).Coloring (Fin m))
    (i : Fin m) (v : V) (hv : v ∈ colourClass U c i) :
    c ⟨v, colourClass_subset U c i hv⟩ = i := by
  obtain ⟨_, hw, hi⟩ := Finset.mem_filter.mp hv
  exact hi

/-- Distinct colour classes contain disjoint actual vertex sets. -/
theorem colourClass_disjoint (U : Finset V) {m : ℕ} (c : (G.induce (U : Set V)).Coloring (Fin m)) :
    Pairwise fun i j => Disjoint (colourClass U c i) (colourClass U c j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  exact hij ((colourClass_colour U c i v hvi).symm.trans (colourClass_colour U c j v hvj))

/-- The original colouring covers exactly U, including the null domain case. -/
theorem colourClass_cover (U : Finset V) {m : ℕ} (c : (G.induce (U : Set V)).Coloring (Fin m)) :
    Finset.univ.biUnion (colourClass U c) = U := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact colourClass_subset U c i hi
  · intro hv
    refine Finset.mem_biUnion.mpr ⟨c ⟨v, hv⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_filter.mpr ⟨hv, hv, rfl⟩

/-- Every original class is independent in the actual ambient graph. -/
theorem colourClass_independent (U : Finset V) {m : ℕ} (c : (G.induce (U : Set V)).Coloring (Fin m))
    (i : Fin m) : G.IsIndepSet ((colourClass U c i : Finset V) : Set V) := by
  apply G.isIndepSet_iff.mpr
  intro v hv w hw _ hAdj
  have hne := c.valid (show (G.induce (U : Set V)).Adj
    ⟨v, colourClass_subset U c i hv⟩ ⟨w, colourClass_subset U c i hw⟩ from hAdj)
  exact hne ((colourClass_colour U c i v hv).trans (colourClass_colour U c i w hw).symm)

/-- Removing the old precolours leaves the uncoloured classes used in
Nguyen Section4. The class indices stay exactly the original colour indices. -/
def uncolouredClass (U S : Finset V) {m : ℕ}
    (c : (G.induce (U : Set V)).Coloring (Fin m)) (i : Fin m) : Finset V := colourClass U c i \ S

/-- The actual uncoloured classes remain pairwise disjoint. -/
theorem uncolouredClass_disjoint (U S : Finset V) {m : ℕ}
    (c : (G.induce (U : Set V)).Coloring (Fin m)) :
    Pairwise fun i j => Disjoint (uncolouredClass U S c i) (uncolouredClass U S c j) := by
  intro i j hij
  exact (colourClass_disjoint U c hij).mono Finset.sdiff_subset Finset.sdiff_subset

/-- The uncoloured classes cover exactly the original uncoloured domain. -/
theorem uncolouredClass_cover (U S : Finset V) {m : ℕ}
    (c : (G.induce (U : Set V)).Coloring (Fin m)) :
    Finset.univ.biUnion (uncolouredClass U S c) = U \ S := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvi, hvS⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨colourClass_subset U c i hvi, hvS⟩
  · intro hv
    obtain ⟨hvU, hvS⟩ := Finset.mem_sdiff.mp hv
    refine Finset.mem_biUnion.mpr ⟨c ⟨v, hvU⟩, Finset.mem_univ _, ?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvU, hvU, rfl⟩, hvS⟩

end

end HadwigerConstant.Nguyen
