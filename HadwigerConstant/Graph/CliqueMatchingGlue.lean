import HadwigerConstant.Graph.RootedTargets
import HadwigerConstant.Paths.EdgeSplit
import HadwigerConstant.Graph.LinkageMaps

/-!
# Attaching a clique minor and splitting the matching paths

This is the actual final rooted-model assembly in8.8. A clique model
inside S is joined to its prescribed roots by a linkage outside S.
The remaining linkage paths are split at their first edges to give the
matching branches. All original branch and path supports are retained.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The s clique-attachment pairs and ell matching pairs of8.8. -/
def cliqueAttachmentEnds {s ell : ℕ} (r : CliqueMatchingLabels s ell → V) (y : Fin s → V) :
    (Fin s ⊕ Fin ell) → Bool → V
  | .inl i, false => r (.inl i)
  | .inl i, true => y i
  | .inr j, b => r (.inr (j, b))

/-- The prescribed rooted K_s+ell K_2 model built in the last paragraph
of8.8, from the actual small clique minor and outside linkage. -/
theorem clique_matching_model_of_linkage {s ell : ℕ}
    (B : CliqueModel G s) (S : Set V) (hB : ∀ i, B.branch i ⊆ S)
    (r : CliqueMatchingLabels s ell → V) (hr : Function.Injective r)
    (y z : Fin s → V) (hz : ∀ i, z i ∈ B.branch i) (hzy : ∀ i, G.Adj (z i) (y i))
    (Q : Linkage G (cliqueAttachmentEnds r y))
    (hout : ∀ i, (Q.path i).vertices ⊆ Sᶜ) :
    ∃ M : MinorModel G (cliqueMatchingTarget s ell), M.RootedAt r := by
  classical
  have hex (j : Fin ell) : Nonempty (Paths.EndSplit (Q.path (.inr j))) := by
    apply Paths.exists_end_split
    rw [Q.start_eq, Q.finish_eq]
    change r (.inr (j, false)) ≠ r (.inr (j, true))
    intro heq
    have h := hr heq
    cases h
  let T (j : Fin ell) : Paths.EndSplit (Q.path (.inr j)) := Classical.choice (hex j)
  let branch : CliqueMatchingLabels s ell → Set V
    | .inl i => B.branch i ∪ (Q.path (.inl i)).vertices
    | .inr (j, b) => (T j).side b
  have hbase_path (i : Fin s) (j : Fin s ⊕ Fin ell) :
      Disjoint (B.branch i) (Q.path j).vertices := by
    apply Set.disjoint_left.mpr
    intro v hv hvp
    exact (hout j hvp) (hB i hv)
  have hclique_disjoint (i j : Fin s) (hij : i ≠ j) :
      Disjoint (branch (.inl i)) (branch (.inl j)) := by
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    rcases hvi with hvi | hvi <;> rcases hvj with hvj | hvj
    · exact Set.disjoint_left.mp (B.disjoint hij) hvi hvj
    · exact Set.disjoint_left.mp (hbase_path i (.inl j)) hvi hvj
    · exact Set.disjoint_left.mp (hbase_path j (.inl i)) hvj hvi
    · exact Set.disjoint_left.mp (Q.disjoint (fun h => hij (Sum.inl_injective h))) hvi hvj
  have hclique_matching_disjoint (i : Fin s) (j : Fin ell) (b : Bool) :
      Disjoint (branch (.inl i)) (branch (.inr (j, b))) := by
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    have hvp := (T j).within b hvj
    rcases hvi with hvB | hvp'
    · exact Set.disjoint_left.mp (hbase_path i (.inr j)) hvB hvp
    · exact Set.disjoint_left.mp (Q.disjoint (by simp)) hvp' hvp
  let M : MinorModel G (cliqueMatchingTarget s ell) :=
    { branch := branch
      connected := by
        intro v
        cases v with
        | inl i =>
            have hy : y i ∈ (Q.path (.inl i)).vertices := by
              simpa only [cliqueAttachmentEnds] using Q.end_mem_indexed (.inl i) true
            exact SimpleGraph.connected_induce_union (B.connected i).preconnected
              (Q.path (.inl i)).connected_vertices.preconnected (hz i) hy (hzy i)
        | inr jb => exact (T jb.1).connected jb.2
      disjoint := by
        intro v w hvw
        cases v with
        | inl i =>
            cases w with
            | inl j => exact hclique_disjoint i j (fun h => hvw (congrArg Sum.inl h))
            | inr jb => exact hclique_matching_disjoint i jb.1 jb.2
        | inr ib =>
            cases w with
            | inl j => exact (hclique_matching_disjoint j ib.1 ib.2).symm
            | inr jb =>
                by_cases hij : ib.1 = jb.1
                · obtain ⟨i, b⟩ := ib
                  obtain ⟨j, d⟩ := jb
                  dsimp at hij
                  subst j
                  have hbd : b ≠ d := fun h => hvw (by cases h; rfl)
                  cases b <;> cases d
                  · exact (hbd rfl).elim
                  · exact (T i).disjoint
                  · exact (T i).disjoint.symm
                  · exact (hbd rfl).elim
                · exact (Q.disjoint (fun h => hij (Sum.inr_injective h))).mono
                    ((T ib.1).within ib.2) ((T jb.1).within jb.2)
      adjacent := by
        intro v w hvw
        cases v with
        | inl i =>
            cases w with
            | inl j =>
                obtain ⟨x, hx, y, hy, hxy⟩ := B.adjacent i j hvw
                exact ⟨x, Or.inl hx, y, Or.inl hy, hxy⟩
            | inr jb => exact hvw.elim
        | inr ib =>
            cases w with
            | inl j => exact hvw.elim
            | inr jb =>
                obtain ⟨i, b⟩ := ib
                obtain ⟨j, d⟩ := jb
                obtain ⟨hij, hbd⟩ := hvw
                dsimp at hij hbd
                subst j
                cases b <;> cases d
                · exact (hbd rfl).elim
                · exact (T i).adjacent
                · obtain ⟨x, hx, y, hy, hxy⟩ := (T i).adjacent
                  exact ⟨y, hy, x, hx, hxy.symm⟩
                · exact (hbd rfl).elim }
  refine ⟨M, ?_⟩
  intro v
  cases v with
  | inl i =>
      exact Or.inr (by simpa only [cliqueAttachmentEnds] using Q.end_mem_indexed (.inl i) false)
  | inr jb =>
      obtain ⟨j, b⟩ := jb
      cases b
      · have h := (T j).start_mem
        rw [Q.start_eq] at h
        exact h
      · have h := (T j).finish_mem
        rw [Q.finish_eq] at h
        exact h

end HadwigerConstant.Graph
