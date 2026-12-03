import HadwigerConstant.Graph.RealParameters

/-!
# Clique blow-ups and multiple colourings

Paper `sg:localisation` replaces each vertex by a clique of size `m` and every
original edge by all cross edges. A multiple colouring gives each vertex at
least `m` distinct colours, and adjacent vertices receive disjoint palettes.
The two constructions below prove the actual correspondence with proper
colourings of this clique blow-up. The paper credits the fractional/multiple
colouring correspondence to Section 3.1 of Scheinerman and Ullman's book.
-/

namespace HadwigerConstant.Graph

open scoped Classical

noncomputable section

universe u v

variable {V : Type u} {α : Type v} {G : SimpleGraph V}

/-- Paper `sg:localisation`: replace every vertex by a clique of order `m`. -/
def cliqueBlowup (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨hv, hi⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hv.symm, hi.symm⟩⟩
  loopless := ⟨by intro x h; rcases h with h | h; exact G.loopless.irrefl x.1 h; exact h.2 rfl⟩

/-- Paper `sg:localisation`: each vertex has at least `m` available colours,
and palettes at adjacent vertices are disjoint. -/
structure MultipleColoring (G : SimpleGraph V) (m : ℕ) (α : Type v) where
  palette : V → Finset α
  card_ge : ∀ x, m ≤ (palette x).card
  adj_disjoint : ∀ ⦃x y⦄, G.Adj x y → Disjoint (palette x) (palette y)

namespace MultipleColoring

variable {m : ℕ}

/-- Choose distinct colours for each of the `m` copies in paper `sg:localisation`. -/
def vertexEmbedding (c : MultipleColoring G m α) (x : V) : Fin m ↪ c.palette x :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using c.card_ge x))

/-- The distinct available colours properly colour the actual clique blow-up
in paper `sg:localisation`. -/
def toBlowupColoring (c : MultipleColoring G m α) : (cliqueBlowup G m).Coloring α :=
  SimpleGraph.Coloring.mk (fun x => (c.vertexEmbedding x.1 x.2).val) (by
    intro x y hxy heq
    rcases hxy with hxy | ⟨hv, hi⟩
    · exact (Finset.disjoint_left.mp (c.adj_disjoint hxy))
        (c.vertexEmbedding x.1 x.2).property (heq ▸ (c.vertexEmbedding y.1 y.2).property)
    · rcases x with ⟨x, i⟩
      rcases y with ⟨y, j⟩
      dsimp at hv hi heq
      subst y
      exact hi ((c.vertexEmbedding x).injective (Subtype.ext heq)))

/-- A finite total palette bounds the chromatic number of the blow-up
in paper `sg:localisation`. -/
theorem blowup_colorable [Fintype α] (c : MultipleColoring G m α) :
    (cliqueBlowup G m).Colorable (Fintype.card α) := c.toBlowupColoring.colorable

end MultipleColoring

/-- The copies of one original vertex have pairwise distinct colours in `sg:localisation`. -/
theorem blowup_coloring_fiber_injective {m : ℕ} (c : (cliqueBlowup G m).Coloring α) (x : V) :
    Function.Injective (fun i : Fin m => c (x, i)) := by
  intro i j hij
  by_contra hne
  have hadj : (cliqueBlowup G m).Adj (x, i) (x, j) := Or.inr ⟨rfl, hne⟩
  exact c.valid hadj hij

/-- A proper colouring of the clique blow-up gives the available palettes
of paper `sg:localisation`, with exactly `m` colours at each vertex. -/
def multipleColoringOfBlowup {m : ℕ} (c : (cliqueBlowup G m).Coloring α) :
    MultipleColoring G m α where
  palette x := Finset.univ.image (fun i : Fin m => c (x, i))
  card_ge x := by
    simp [Finset.card_image_of_injective _ (blowup_coloring_fiber_injective c x)]
  adj_disjoint := by
    intro x y hxy
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hb
    exact c.valid (Or.inl hxy) (hi.trans hj.symm)

/-- Exactly `m` projected colour classes contain each vertex in paper `sg:localisation`. -/
theorem multipleColoringOfBlowup_card {m : ℕ} (c : (cliqueBlowup G m).Coloring α) (x : V) :
    ((multipleColoringOfBlowup c).palette x).card = m := by
  simp [multipleColoringOfBlowup,
    Finset.card_image_of_injective _ (blowup_coloring_fiber_injective c x)]

/-- The colouring/multiple-colouring correspondence used in `sg:localisation`. -/
theorem nonempty_blowup_coloring_iff_multipleColoring (m : ℕ) :
    Nonempty ((cliqueBlowup G m).Coloring α) ↔ Nonempty (MultipleColoring G m α) :=
  ⟨fun ⟨c⟩ => ⟨multipleColoringOfBlowup c⟩, fun ⟨c⟩ => ⟨c.toBlowupColoring⟩⟩

end

end HadwigerConstant.Graph
