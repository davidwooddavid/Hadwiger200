import HadwigerConstant.Knitting.LRYRegions
import HadwigerConstant.Knitting.LRYOwnerWalks

/-!
# Outermost choices for the final Liu--Rolek--Yu exchange

Choose a second-layer vertex if that layer is nonempty. Otherwise choose
a first-layer vertex. Every other vertex of the same region is reached
from a first-layer vertex by an outside walk of length at most one that
avoids the chosen vertex. These are precisely the avoidance facts needed
when the chosen vertex is inserted into a different owner forest.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY.Configuration

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}
variable (C : Configuration G groups)

lemma side_reach_inside (z a : V) (ha : a ∈ C.side z) :
    ∃ b ∈ C.first z, ∃ p : G.Walk b a, p.length ≤ 1 ∧
      ∀ c ∈ p.support, c ∈ C.side z := by
  rcases Finset.mem_union.mp ha with ha | ha
  · refine ⟨a, ha, SimpleGraph.Walk.nil, by simp, ?_⟩
    intro c hc
    exact SimpleGraph.Walk.mem_support_nil_iff.mp hc ▸ Finset.mem_union_left _ ha
  · obtain ⟨_, _, b, hb, hba⟩ := (C.mem_second z a).mp ha
    let p : G.Walk b a := SimpleGraph.Walk.cons hba SimpleGraph.Walk.nil
    refine ⟨b, hb, p, by simp [p], ?_⟩
    intro c hc
    have hca : c = b ∨ c = a := by simpa [p] using hc
    rcases hca with hcb | hca
    · exact hcb ▸ Finset.mem_union_left _ hb
    · exact hca ▸ Finset.mem_union_right _ ha

/-- The exact outermost-vertex avoidance property used in the last exchange. -/
def IsOutermost (z u : V) : Prop :=
  u ∈ C.side z ∧ ∀ a ∈ C.side z, a ≠ u →
    ∃ b ∈ C.first z, ∃ p : G.Walk b a, p.length ≤ 1 ∧
      (∀ c ∈ p.support, c ∈ C.side z) ∧ u ∉ p.support

lemma exists_outermost (z : V) (hfirst : (C.first z).Nonempty) :
    ∃ u, C.IsOutermost z u := by
  by_cases hsecond : (C.second z).Nonempty
  · obtain ⟨u, hu⟩ := hsecond
    have huNot := ((C.mem_second z u).mp hu).1
    refine ⟨u, Finset.mem_union_right _ hu, ?_⟩
    intro a ha hau
    obtain ⟨b, hb, p, hp, hinside⟩ := C.side_reach_inside z a ha
    have hub : u ≠ b := fun h => huNot (h ▸ hb)
    have hnot : u ∉ p.support := by
      intro hum
      have hends : ∀ c ∈ p.support, c = b ∨ c = a := by
        cases p with
        | nil => intro c hc; exact Or.inl (SimpleGraph.Walk.mem_support_nil_iff.mp hc)
        | @cons b c a hbc q =>
          have hq : q.length = 0 := by simp only [SimpleGraph.Walk.length_cons] at hp; omega
          have hqnil := SimpleGraph.Walk.length_eq_zero_iff.mp hq
          have hca : c = a := hqnil.eq
          subst c
          have heq : q = SimpleGraph.Walk.nil := SimpleGraph.Walk.eq_nil_iff_nil.mpr hqnil
          subst q
          intro d hd
          simpa using hd
      rcases hends u hum with hub' | hua
      · exact hub hub'
      · exact hau hua.symm
    exact ⟨b, hb, p, hp, hinside, hnot⟩
  · have he : C.second z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsecond
    obtain ⟨u, hu⟩ := hfirst
    refine ⟨u, Finset.mem_union_left _ hu, ?_⟩
    intro a ha hau
    have haFirst : a ∈ C.first z := by simpa only [side, he, Finset.union_empty] using ha
    refine ⟨a, haFirst, SimpleGraph.Walk.nil, by simp, ?_, ?_⟩
    · intro c hc
      exact SimpleGraph.Walk.mem_support_nil_iff.mp hc ▸ Finset.mem_union_left _ haFirst
    · simpa using hau.symm

/-- Any common neighbour of the selected region vertices in the
distinguished owner would yield a forbidden short owner walk. -/
theorem no_common_distinguished_owner (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    {u v z : V} (hu : u ∈ C.side C.x) (hv : v ∈ C.side C.y)
    (hz : z ∈ C.forest.ownerVertices C.left.owner) (huz : G.Adj u z) : ¬ G.Adj v z := by
  intro hvz
  obtain ⟨a, ha, p, hp, hP⟩ := C.side_reach_inside C.x u hu
  obtain ⟨b, hb, q, hq, hQ⟩ := C.side_reach_inside C.y v hv
  let r : G.Walk C.x C.y := SimpleGraph.Walk.cons ((C.mem_first C.x a).mp ha).1
    (p.append (SimpleGraph.Walk.cons huz (SimpleGraph.Walk.cons hvz.symm
      (q.reverse.append (SimpleGraph.Walk.cons ((C.mem_first C.y b).mp hb).1.symm SimpleGraph.Walk.nil)))))
  apply C.no_short_owner_walk houtside r
  · simp only [r, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil]
    omega
  · intro c hc hcF
    have hs : c = C.x ∨ c ∈ p.support ∨ c = u ∨ c = z ∨ c ∈ q.support ∨ c = b ∨ c = C.y := by
      simpa [r, SimpleGraph.Walk.mem_support_append_iff, or_assoc] using hc
    rcases hs with h | h | h | h | h | h | h
    · exact h ▸ C.left_mem_owner
    · exact (C.side_outside C.x c (hP c h) hcF).elim
    · exact (C.side_outside C.x c (h ▸ hu) hcF).elim
    · exact h ▸ hz
    · exact (C.side_outside C.y c (hQ c h) hcF).elim
    · exact (C.side_outside C.y c (h ▸ Finset.mem_union_left _ hb) hcF).elim
    · exact h ▸ C.right_mem_owner

end HadwigerConstant.Knitting.LRY.Configuration
