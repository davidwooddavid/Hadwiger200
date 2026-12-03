import HadwigerConstant.Linkage.ClosureEnds
import HadwigerConstant.Combinatorics.DisjointCounts

/-! # Actual missed-pair degree counts in KKY Lemma3.1 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- A nonadjacent pair has at most2(n-2)-|S| total degree when no
vertex of S is adjacent to both ends. All exclusions are actual sets. -/
lemma pair_degree_sum_missed_set (s t : V) (hst : s ≠ t) (hnot : ¬ G.Adj s t)
    (S : Finset V) (hSs : s ∉ S) (hSt : t ∉ S)
    (hmiss : ∀ x ∈ S, ¬ (G.Adj s x ∧ G.Adj t x)) :
    G.degree s + G.degree t + S.card + 4 ≤ 2 * Fintype.card V := by
  let U : Finset V := Finset.univ \ {s, t}
  have hsub : G.neighborFinset s ∪ G.neighborFinset t ⊆ U := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases Finset.mem_union.mp hx with hx | hx
    · have hadj := (G.mem_neighborFinset _ _).mp hx
      exact ⟨hadj.ne.symm, fun he => hnot (he ▸ hadj)⟩
    · have hadj := (G.mem_neighborFinset _ _).mp hx
      exact ⟨fun he => hnot (he ▸ hadj).symm, hadj.ne.symm⟩
  have hSsub : S ⊆ U := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun he => hSs (he ▸ hx), fun he => hSt (he ▸ hx)⟩
  have hdisj : Disjoint (G.neighborFinset s ∩ G.neighborFinset t) S := by
    apply Finset.disjoint_left.mpr
    intro x hx hxS
    obtain ⟨hxs, hxt⟩ := Finset.mem_inter.mp hx
    exact hmiss x hxS ⟨(G.mem_neighborFinset _ _).mp hxs, (G.mem_neighborFinset _ _).mp hxt⟩
  have hCommonSub : G.neighborFinset s ∩ G.neighborFinset t ⊆ U :=
    Finset.Subset.trans Finset.inter_subset_left (Finset.Subset.trans Finset.subset_union_left hsub)
  have hcountCommon := Finset.card_le_card (Finset.union_subset hCommonSub hSsub)
  rw [Finset.card_union_of_disjoint hdisj] at hcountCommon
  have hcountUnion := Finset.card_le_card hsub
  have hsum := Finset.card_inter_add_card_union (G.neighborFinset s) (G.neighborFinset t)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hsum
  have hU := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) {s, t}
  rw [Finset.univ_inter, Finset.card_pair hst, Finset.card_univ] at hU
  change U.card + 2 = Fintype.card V at hU
  omega

/-- Missing at least one endpoint from each prescribed pair in Q gives
an actual injection into nonneighbours, and the exact resulting bound. -/
lemma degree_missed_pairs {k : ℕ} (ends : Fin k → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends)) (Q : Finset (Fin k))
    (x : V) (hx : x ∉ Graph.pairEnds ends)
    (hmiss : ∀ i ∈ Q, ¬ (G.Adj x (ends i false) ∧ G.Adj x (ends i true))) :
    G.degree x + Q.card + 1 ≤ Fintype.card V := by
  let b : Q → Bool := fun i => if G.Adj x (ends i.val false) then true else false
  let f : Q → V := fun i => ends i.val (b i)
  have hf : Function.Injective f := by
    intro a c hac
    have he : (a.val, b a) = (c.val, b c) := @hinj (a.val, b a) (c.val, b c) hac
    exact Subtype.ext (congrArg (fun z : Fin k × Bool => z.1) he)
  have hnon (i : Q) : ¬ G.Adj x (f i) := by
    by_cases hi : G.Adj x (ends i.val false)
    · simp only [f, b, if_pos hi]
      exact fun hit => hmiss i.val i.property ⟨hi, hit⟩
    · simpa only [f, b, if_neg hi] using hi
  have hroot (i : Q) : f i ∈ Graph.pairEnds ends := by
    change ends i.val (b i) ∈ Graph.pairEnds ends
    cases hb : b i
    · exact Graph.left_mem_pairEnds ends i.val
    · exact Graph.right_mem_pairEnds ends i.val
  let F : Finset V := Finset.univ.image f
  have hFc : F.card = Q.card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hNF : Disjoint (G.neighborFinset x) F := by
    apply Finset.disjoint_left.mpr
    intro y hyN hyF
    obtain ⟨i, _, hiy⟩ := Finset.mem_image.mp hyF
    exact hnon i (hiy.symm ▸ (G.mem_neighborFinset _ _).mp hyN)
  have hNx : Disjoint (G.neighborFinset x) ({x} : Finset V) := by simp
  have hFx : Disjoint F ({x} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro y hyF hyx
    obtain ⟨i, _, hiy⟩ := Finset.mem_image.mp hyF
    have hix : f i = x := hiy.trans (Finset.mem_singleton.mp hyx)
    exact hx (hix ▸ hroot i)
  have hc := HadwigerConstant.Combinatorics.four_disjoint_card_le
    (G.neighborFinset x) F {x} ∅ hNF hNx (by simp) hFx (by simp) (by simp)
  simpa only [G.card_neighborFinset_eq_degree, hFc, Finset.card_singleton, Finset.card_empty, add_zero] using hc

end HadwigerConstant.Linkage.DegreeCriterion
