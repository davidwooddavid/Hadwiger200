import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Odd walks and two-colour parity in the Reed--Seymour argument

The argument uses actual simple odd cycles. The extraction below shortens an
odd closed walk by splitting off a nonempty closed subwalk. No finiteness or
connectivity hypothesis is needed for the parity facts.
-/

namespace HadwigerConstant.ReedSeymour
open SimpleGraph SimpleGraph.Walk
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Along a sequence of two colours with no equal adjacent colours, the
colour at index `i` is determined by the parity of `i`. -/
theorem two_colour_sequence_parity (f : ℕ → Fin 2) {n : ℕ}
    (h : ∀ i < n, f i ≠ f (i + 1)) :
    (f n).val = ((f 0).val + n) % 2 := by
  have aux : ∀ i ≤ n, (f i).val = ((f 0).val + i) % 2 := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have he := h i (by omega)
      have hv := ih (by omega)
      have hne : (f i).val ≠ (f (i + 1)).val := fun hh => he (Fin.ext hh)
      have ha := (f i).isLt
      have hb := (f (i + 1)).isLt
      omega
  exact aux n le_rfl

/-- An odd closed walk has an adjacent pair receiving equal colours under
any assignment of two colours. This is the adjacent-arms parity step. -/
theorem odd_closed_walk_equal_adjacent {v : V} (c : G.Walk v v)
    (hc : Odd c.length) (f : V → Fin 2) :
    ∃ i < c.length, f (c.getVert i) = f (c.getVert (i + 1)) := by
  by_contra! h
  have he := two_colour_sequence_parity (fun i => f (c.getVert i)) h
  have ho := Nat.odd_iff.mp hc
  simp only [getVert_length, getVert_zero] at he
  have hf := (f v).isLt
  omega

/-- Every odd closed walk contains an odd simple cycle in its graph. -/
theorem odd_closed_walk_has_odd_cycle {v : V} (c : G.Walk v v)
    (hc : Odd c.length) :
    ∃ w, ∃ d : G.Walk w w, d.IsCycle ∧ Odd d.length := by
  classical
  suffices aux : ∀ n, ∀ (v : V) (c : G.Walk v v), c.length = n → Odd n →
      ∃ w, ∃ d : G.Walk w w, d.IsCycle ∧ Odd d.length by
    exact aux c.length v c rfl hc
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v c hlen hodd
    cases c with
    | nil => simp at hlen; subst n; simp at hodd
    | @cons v x _ h p =>
      have htotal : p.length + 1 = n := by simpa using hlen
      by_cases hp : p.IsPath
      · have hn : 3 ≤ (Walk.cons h p).length := by
          have hpos : 0 < n := hodd.pos
          have hne : n ≠ 1 := by
            intro hn
            have hp0 : p.length = 0 := by omega
            have hvx := p.eq_of_length_eq_zero hp0
            exact h.ne hvx.symm
          have ho := Nat.odd_iff.mp hodd
          simp only [length_cons]
          omega
        exact ⟨v, Walk.cons h p,
          (isCycle_iff_isPath_tail_and_le_length).mpr ⟨by simpa using hp, hn⟩,
          hlen ▸ hodd⟩
      · rw [isPath_iff_isSubwalk_imp_nil] at hp
        push Not at hp
        obtain ⟨w, q, hqp, hq⟩ := hp
        obtain ⟨a, b, hpab⟩ := hqp
        have hqpos : 0 < q.length := not_nil_iff_lt_length.mp hq
        have hlength : p.length = a.length + q.length + b.length := by
          rw [hpab, length_append, length_append]
        by_cases hqodd : Odd q.length
        · exact ih q.length (by omega) w q rfl hqodd
        · let d := Walk.cons h (a.append b)
          have hdlen : d.length = a.length + b.length + 1 := by simp [d]
          have hqeven := Nat.not_odd_iff_even.mp hqodd
          have hdodd : Odd d.length := by
            have he := Nat.even_iff.mp hqeven
            have ho := Nat.odd_iff.mp hodd
            exact Nat.odd_iff.mpr (by omega)
          exact ih d.length (by omega) v d rfl hdodd

/-- A graph with no odd simple cycle is two-colourable. The existing mathlib
path-parity colouring theorem converts the closed-walk extraction above into
an actual colouring, without an extra choice of bipartition. -/
theorem colorable_two_of_no_odd_cycle
    (h : ∀ v, ∀ c : G.Walk v v, c.IsCycle → ¬ Odd c.length) : G.Colorable 2 := by
  apply SimpleGraph.two_colorable_iff_forall_loop_even.mpr
  intro v c
  apply Nat.not_odd_iff_even.mp
  intro hc
  obtain ⟨w, d, hd, hodd⟩ := odd_closed_walk_has_odd_cycle c hc
  exact h w d hd hodd

end HadwigerConstant.ReedSeymour
