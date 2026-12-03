import HadwigerConstant.Nguyen.PartialExtensions

/-!
# Simplicial elimination in the Reed--Seymour touching pattern

Reed and Seymour, Fractional Colouring and Hadwiger's Conjecture,
JCTB74 (1998),147--152, use chordal touching patterns in(1.5).
Their two explicit refinements preserve a simplicial elimination directly.
This module proves the exact colouring consequence of that elimination.
It does not assume that an arbitrary graph has such an elimination.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph Extraction
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

/-- The neighbours of v within A form a clique, as in source Section2. -/
def SimplicialOn (G : SimpleGraph V) (A : Finset V) (v : V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj v x → G.Adj v y → G.Adj x y

/-- Every nonempty induced finite vertex set has a simplicial vertex.
The source's explicit pattern refinements will construct this property. -/
def HasSimplicialElimination (G : SimpleGraph V) : Prop :=
  ∀ A : Finset V, A.Nonempty → ∃ v ∈ A, SimplicialOn G A v

omit [DecidableEq V] in
lemma SimplicialOn.mono {A B : Finset V} {v : V}
    (h : SimplicialOn G B v) (hAB : A ⊆ B) : SimplicialOn G A v :=
  fun x hx y hy hne hvx hvy => h x (hAB hx) y (hAB hy) hne hvx hvy

/-- The greedy colouring fact used after source(1.5), with a concrete
bound on every clique rather than an unproved perfect-graph assertion. -/
theorem colorable_of_simplicial_elimination [Fintype V]
    (hElim : HasSimplicialElimination G) (p : ℕ)
    (hClique : ∀ A : Finset V, G.IsClique (A : Set V) → A.card ≤ p) : G.Colorable p := by
  classical
  have hpartial (A : Finset V) : ∃ f : V → ℕ,
      IsPartialColoring G (fun _ => Finset.range p) A f := by
    refine Finset.strongInductionOn A ?_
    intro A ih
    rcases A.eq_empty_or_nonempty with hA | hA
    · subst A
      exact ⟨fun _ => 0, by constructor <;> simp⟩
    · obtain ⟨v, hv, hsimp⟩ := hElim A hA
      let B := A.erase v
      obtain ⟨f, hf⟩ := ih B (Finset.erase_ssubset hv)
      let N := B.filter (fun w => G.Adj v w)
      have hvN : v ∉ N := by simp [N, B]
      have hNsub : N ⊆ A := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      have hNClique : G.IsClique ((insert v N : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx
        · rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact (Finset.mem_filter.mp hy).2
        · rcases hy with rfl | hy
          · exact ((Finset.mem_filter.mp hx).2).symm
          · exact hsimp x (hNsub hx) y (hNsub hy) hxy
              (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      have hsize := hClique (insert v N) hNClique
      rw [Finset.card_insert_of_notMem hvN] at hsize
      have hbudget : (∅ : Finset ℕ).card + (B.filter (fun w => G.Adj v w)).card <
          (Finset.range p).card := by
        simp only [Finset.card_empty, zero_add, Finset.card_range]
        change N.card < p
        omega
      obtain ⟨g, hg, _, _⟩ := Nguyen.extend_one_avoiding_neighbours hf v
        (by simp [B]) ∅ hbudget
      have hcover : insert v B = A := Finset.insert_erase hv
      exact ⟨g, by simpa only [hcover] using hg⟩
  obtain ⟨f, hf⟩ := hpartial Finset.univ
  let c : V → Fin p := fun v => ⟨f v, Finset.mem_range.mp (hf.1 v (Finset.mem_univ _))⟩
  exact ⟨SimpleGraph.Coloring.mk c (by
    intro v w hvw heq
    exact hf.2 v (Finset.mem_univ _) w (Finset.mem_univ _) hvw (congrArg Fin.val heq))⟩

end HadwigerConstant.ReedSeymour
