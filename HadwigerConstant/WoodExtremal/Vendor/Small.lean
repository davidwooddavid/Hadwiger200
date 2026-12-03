import HadwigerConstant.WoodExtremal.Vendor.Red1

/-!
# The cases `t = 2` and `t = 3` of Theorem 1

Section 4 of the paper: if `d(G) > 0` then `G` has an edge, so a `K_2` minor; if `d(G) > 1`
then `G` is not a forest, so it contains a cycle, and a cycle gives a `K_3` minor.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- An edge gives a `K_2` minor. -/
lemma hasK2_of_adj {x y : V} (h : G.Adj x y) : HasKMinor G 2 := by
  refine ⟨![{x}, {y}], ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [G.ne_of_adj h, (G.ne_of_adj h).symm]
  · intro i
    rw [connected_induce_iff]
    fin_cases i <;> exact ⟨Set.singleton_nonempty _, connIn_singleton _⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [h, h.symm]

/-- The vertex set of a walk induces a connected subgraph. -/
lemma connIn_support {x y : V} (q : G.Walk x y) : ConnIn G {v | v ∈ q.support} := by
  induction q with
  | nil => simpa using connIn_singleton _
  | @cons a b c hab q ih =>
    have : {v | v ∈ (SimpleGraph.Walk.cons hab q).support} = {a} ∪ {v | v ∈ q.support} := by
      ext v; simp
    rw [this]
    exact connIn_union (connIn_singleton a) ih ⟨a, rfl, b, q.start_mem_support, hab⟩

/-- A cycle gives a `K_3` minor: if the cycle is `a b w … a`, take the branch sets `{a}`, `{b}`
and the set of the remaining vertices of the cycle. -/
lemma hasK3_of_cycle {v : V} (c : G.Walk v v) (hc : c.IsCycle) : HasKMinor G 3 := by
  cases c with
  | nil => exact absurd hc (SimpleGraph.Walk.IsCycle.not_of_nil)
  | @cons _ b _ hab p =>
    -- `p : Walk b v` is v path not using the edge `ab`
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc
    obtain ⟨hp, hedge⟩ := hc
    cases p with
    | nil => exact absurd hab (G.loopless.irrefl _)
    | @cons _ w _ hbw p' =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      obtain ⟨hp', hb⟩ := hp
      -- `p' : Walk w v`, v path not containing `b`; `w ≠ v`
      have hwa : w ≠ v := by
        intro hwa
        subst hwa
        apply hedge
        rw [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
        exact List.mem_cons_self
      set P := p'.reverse with hP
      have hPpath : P.IsPath := hp'.reverse
      have hPnil : ¬ P.Nil := SimpleGraph.Walk.not_nil_of_ne hwa.symm
      set Z : Set V := {x | x ∈ P.tail.support} with hZ
      have hZsub : ∀ x ∈ Z, x ∈ p'.support := by
        intro x hx
        simp only [hZ, Set.mem_setOf_eq, SimpleGraph.Walk.support_tail_of_not_nil _ hPnil] at hx
        have := List.mem_of_mem_tail hx
        rwa [hP, SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      have haZ : v ∉ Z := by
        intro hx
        simp only [hZ, Set.mem_setOf_eq, SimpleGraph.Walk.support_tail_of_not_nil _ hPnil] at hx
        have hnd := hPpath.support_nodup
        rw [← SimpleGraph.Walk.cons_tail_support] at hnd
        exact (List.nodup_cons.mp hnd).1 hx
      have hbZ : b ∉ Z := fun hx => hb (hZsub b hx)
      have hsndZ : P.snd ∈ Z := by
        simp only [hZ, Set.mem_setOf_eq]; exact P.tail.start_mem_support
      have hwZ : w ∈ Z := by
        simp only [hZ, Set.mem_setOf_eq]; exact P.tail.end_mem_support
      have haP : G.Adj v P.snd := SimpleGraph.Walk.adj_snd hPnil
      refine ⟨![{v}, {b}, Z], ⟨?_, ?_, ?_, ?_⟩⟩
      · intro i; fin_cases i
        · exact Set.singleton_nonempty _
        · exact Set.singleton_nonempty _
        · exact ⟨_, hsndZ⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [Set.disjoint_singleton_left, Set.disjoint_singleton_right, G.ne_of_adj hab,
            (G.ne_of_adj hab).symm]
      · intro i
        rw [connected_induce_iff]
        fin_cases i
        · exact ⟨Set.singleton_nonempty _, connIn_singleton _⟩
        · exact ⟨Set.singleton_nonempty _, connIn_singleton _⟩
        · exact ⟨⟨_, hsndZ⟩, connIn_support G _⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        · exact ⟨v, rfl, b, rfl, hab⟩
        · exact ⟨v, rfl, P.snd, hsndZ, haP⟩
        · exact ⟨b, rfl, v, rfl, hab.symm⟩
        · exact ⟨b, rfl, w, hwZ, hbw⟩
        · exact ⟨P.snd, hsndZ, v, rfl, haP.symm⟩
        · exact ⟨w, hwZ, b, rfl, hbw.symm⟩

/-- A forest on `n ≥ 1` vertices has at most `n - 1` edges. -/
lemma IsAcyclic.eC_lt (hG : G.IsAcyclic) (hV : 0 < Fintype.card V) :
    eC G < Fintype.card V := by
  classical
  haveI : Nonempty V := Fintype.card_pos_iff.mp hV
  obtain ⟨F, hGF, -, hF⟩ :=
    (SimpleGraph.connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hG
  have h1 := hF.card_edgeFinset
  have h2 : G.edgeFinset.card ≤ F.edgeFinset.card :=
    card_le_card (SimpleGraph.edgeFinset_mono hGF)
  rw [eC_eq_card]
  omega

/-- **Theorem 1 for `t = 2`**: if `d(G) > 0`, then `G` has an edge, so a `K_2` minor. -/
theorem theorem_t2 (hd : 0 < density G) : HasKMinor G 2 := by
  classical
  have he : 0 < eC G := by
    unfold density densOf at hd
    by_contra h0
    have : eC G = 0 := by omega
    rw [this] at hd
    split_ifs at hd <;> simp at hd
  obtain ⟨e, he⟩ : G.edgeFinset.Nonempty := by rw [← card_pos, ← eC_eq_card]; exact he
  induction e using Sym2.ind with
  | h x y => exact hasK2_of_adj G (by simpa using he)

/-- **Theorem 1 for `t = 3`**: if `d(G) > 1`, then `G` is not a forest, so it contains a cycle,
and so it has a `K_3` minor. -/
theorem theorem_t3 (hd : 1 < density G) : HasKMinor G 3 := by
  classical
  obtain ⟨hV, he⟩ := (le_densOf_iff one_pos).mp hd.le
  have hgt : (Fintype.card V : ℝ) < eC G := by
    unfold density densOf at hd
    rw [if_neg (by omega)] at hd
    have hpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
    rwa [lt_div_iff₀ hpos, one_mul] at hd
  have hnf : ¬ G.IsAcyclic := by
    intro hac
    have := IsAcyclic.eC_lt G hac hV
    have : (eC G : ℝ) < Fintype.card V := by exact_mod_cast this
    linarith
  unfold SimpleGraph.IsAcyclic at hnf
  push Not at hnf
  obtain ⟨v, c, hc⟩ := hnf
  exact hasK3_of_cycle G c hc

end KtMinor45
