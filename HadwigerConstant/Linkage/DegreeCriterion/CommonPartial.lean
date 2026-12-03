import HadwigerConstant.Linkage.DegreeCriterion.CommonMatching
import HadwigerConstant.Linkage.Partial

/-! # Actual two-edge partial linkages from common-neighbour matchings -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V}

/-- Turn the actual common-neighbour matching into disjoint actual
resolved paths, leaving all other pairs as their two singleton ends. -/
theorem exists_partial_of_common_matching
    (hinj : Function.Injective (Function.uncurry ends)) (S : Finset (Fin k)) (f : S → V)
    (hf : Function.Injective f) (hallowed : ∀ i, f i ∈ commonCandidates G ends i.val) :
    ∃ L : ThomasWollan.Partial G ends 2, L.resolvedCount = S.card := by
  have hpath (i : S) : ∃ p : GraphPath G,
      p.start = ends i.val false ∧ p.finish = ends i.val true ∧ p.length ≤ 2 ∧
      ∀ x ∈ p.vertices, x = ends i.val false ∨ x = ends i.val true ∨ x = f i := by
    have hc := (mem_commonCandidates G ends i.val (f i)).mp (hallowed i)
    exact ThomasWollan.two_edge_path hc.1.1 hc.1.2.symm
  choose path hs ht hlen hfoot using hpath
  let route : Fin k → Option (GraphPath G) := fun i => if hi : i ∈ S then some (path ⟨i, hi⟩) else none
  have hroot (i : Fin k) (b : Bool) : ends i b ∈ Graph.pairEnds ends := by
    cases b
    · exact Graph.left_mem_pairEnds ends i
    · exact Graph.right_mem_pairEnds ends i
  have hout (i : S) : f i ∉ Graph.pairEnds ends :=
    ((mem_commonCandidates G ends i.val (f i)).mp (hallowed i)).2
  have hrouteFoot (i : Fin k) (x : V) (hx : x ∈ ThomasWollan.routeSupport ends i (route i)) :
      (∃ b : Bool, x = ends i b) ∨ ∃ hi : i ∈ S, x = f ⟨i, hi⟩ := by
    by_cases hi : i ∈ S
    · simp only [route, dif_pos hi, ThomasWollan.routeSupport, List.mem_toFinset] at hx
      rcases hfoot ⟨i, hi⟩ x hx with hx | hx | hx
      · exact Or.inl ⟨false, hx⟩
      · exact Or.inl ⟨true, hx⟩
      · exact Or.inr ⟨hi, hx⟩
    · simp only [route, dif_neg hi, ThomasWollan.routeSupport, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · exact Or.inl ⟨false, hx⟩
      · exact Or.inl ⟨true, hx⟩
  let L : ThomasWollan.Partial G ends 2 :=
    { route := route
      start := by
        intro i q hq
        by_cases hi : i ∈ S
        · have heq : path ⟨i, hi⟩ = q := Option.some.inj (by simpa only [route, dif_pos hi] using hq)
          exact heq ▸ hs ⟨i, hi⟩
        · simp only [route, dif_neg hi, reduceCtorEq] at hq
      finish := by
        intro i q hq
        by_cases hi : i ∈ S
        · have heq : path ⟨i, hi⟩ = q := Option.some.inj (by simpa only [route, dif_pos hi] using hq)
          exact heq ▸ ht ⟨i, hi⟩
        · simp only [route, dif_neg hi, reduceCtorEq] at hq
      length := by
        intro i q hq
        by_cases hi : i ∈ S
        · have heq : path ⟨i, hi⟩ = q := Option.some.inj (by simpa only [route, dif_pos hi] using hq)
          exact heq ▸ hlen ⟨i, hi⟩
        · simp only [route, dif_neg hi, reduceCtorEq] at hq
      disjoint := by
        intro i j hij
        apply Finset.disjoint_left.mpr
        intro x hxi hxj
        rcases hrouteFoot i x hxi with ⟨b, hxb⟩ | ⟨hi, hxf⟩
        · rcases hrouteFoot j x hxj with ⟨c, hxc⟩ | ⟨hj, hxg⟩
          · exact hij (congrArg (fun z : Fin k × Bool => z.1) (@hinj (i, b) (j, c) (hxb.symm.trans hxc)))
          · have he : f ⟨j, hj⟩ = ends i b := hxg.symm.trans hxb
            exact hout ⟨j, hj⟩ (he.symm ▸ hroot i b)
        · rcases hrouteFoot j x hxj with ⟨c, hxc⟩ | ⟨hj, hxg⟩
          · have he : f ⟨i, hi⟩ = ends j c := hxf.symm.trans hxc
            exact hout ⟨i, hi⟩ (he.symm ▸ hroot j c)
          · have he : (⟨i, hi⟩ : S) = ⟨j, hj⟩ := hf (hxf.symm.trans hxg)
            exact hij (congrArg Subtype.val he) }
  refine ⟨L, ?_⟩
  have heq : L.resolved = S := by
    ext i
    by_cases hi : i ∈ S <;> simp [ThomasWollan.Partial.resolved, L, route, hi]
  exact congrArg Finset.card heq

/-- KKY Lemma3.1 for an actual maximum two-edge partial linkage. -/
theorem minimum_partial_room (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (hcond : Arithmetic.DegreeLinked.Condition (Fintype.card V) k G.minDegree)
    (L : ThomasWollan.Partial G ends 2) (hL : L.IsMinimum) :
    4 * k ≤ Fintype.card V + L.resolvedCount := by
  obtain ⟨S, f, hf, hallowed, hc⟩ := exists_large_common_matching G ends hinj hNonAdj hcond
  obtain ⟨K, hK⟩ := exists_partial_of_common_matching hinj S f hf hallowed
  have hm := hL.1 K
  rw [hK] at hm
  omega

end HadwigerConstant.Linkage.DegreeCriterion
