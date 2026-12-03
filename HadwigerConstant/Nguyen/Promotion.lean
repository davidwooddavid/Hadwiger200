import HadwigerConstant.Nguyen.Templates

/-!
# Good templates by actual forbidden-colour promotion

This implements Nguyen Lemma3.1 at the exact palette threshold3k−1 and
strict2k² cost. The already checked greedy one-vertex extension is used
with the sharper cost-derived number of precolours. The list-extraction
4k threshold is not used.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

namespace Template

/-- A precoloured charge plus any one uncoloured forbidden charge is bounded
by the actual template cost. -/
theorem precoloured_add_forbidden_le_cost (T : Template G C U) (k : ℕ) (v : V)
    (hv : v ∈ U \ T.precoloured) :
    k * T.precoloured.card + (T.forbidden v).card ≤ T.cost k := by
  rw [cost, Extraction.cost_eq k U T.precoloured T.precoloured_subset]
  exact Nat.add_le_add_left (Finset.single_le_sum (f := fun x => (T.forbidden x).card) (fun _ _ => Nat.zero_le _) hv) _

/-- Promote one actual vertex using an actual proper extended precolouring. -/
def promote (T : Template G C U) (v : V) (hvU : v ∈ U) (f : V → ℕ)
    (hf : IsPartialColoring G (fun _ => C) (insert v T.precoloured) f) : Template G C U where
  precoloured := insert v T.precoloured
  precoloured_subset := Finset.insert_subset hvU T.precoloured_subset
  colour := f
  proper := hf
  forbidden := T.forbidden
  forbidden_subset := by
    intro x hx
    obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
    exact T.forbidden_subset x (Finset.mem_sdiff.mpr ⟨hxU,
      fun h => hxA (Finset.mem_insert_of_mem h)⟩)

/-- Promotion of a vertex with k forbidden colours preserves the exact
inextensibility witness, including the actual colour at the promoted vertex. -/
theorem promote_witness (T : Template G C U) (k : ℕ) (hT : T.Witness k)
    (v : V) (hv : v ∈ U \ T.precoloured) (hFk : k ≤ (T.forbidden v).card)
    (f : V → ℕ) (hf : IsPartialColoring G (fun _ => C) (insert v T.precoloured) f)
    (hold : ∀ x ∈ T.precoloured, f x = T.colour x) (hvF : f v ∉ T.forbidden v) :
    (T.promote v (Finset.mem_sdiff.mp hv).1 f hf).Witness k := by
  let T' := T.promote v (Finset.mem_sdiff.mp hv).1 f hf
  have hcost : T'.cost k ≤ T.cost k := by
    have h := Extraction.cost_promote_le k U T.precoloured T.forbidden {v} (by
      intro x hx
      have hxv : x = v := Finset.mem_singleton.mp hx
      simpa only [hxv] using hFk)
    simpa only [cost, T', promote, Finset.union_singleton] using h
  refine ⟨hcost.trans_lt hT.1, ?_, ?_⟩
  · intro x hx
    have hxold : x ∈ U \ T.precoloured := by
      obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxU, fun h => hxA (Finset.mem_insert_of_mem h)⟩
    exact hT.2.1 x hxold
  · rintro ⟨g, hg⟩
    apply hT.2.2
    refine ⟨g, hg.1, ?_, ?_⟩
    · intro x hx
      exact (hg.2.1 x (Finset.mem_insert_of_mem hx)).trans (hold x hx)
    · intro x hx
      by_cases hxv : x = v
      · subst x
        rw [hg.2.1 v (Finset.mem_insert_self _ _)]
        exact hvF
      · exact hg.2.2 x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
          fun h => (Finset.mem_insert.mp h).elim hxv (Finset.mem_sdiff.mp hx).2⟩)

end Template

/-- Nguyen Lemma3.1: every inextensible graph at palette size≥3k−1 has an
actual good witness, obtained by finite greedy promotion. -/
theorem exists_good_template (k : ℕ) (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ C.card)
    (hU : Inextensible G C k U) :
    ∃ T : Template G C U, T.Witness k ∧ T.Good k := by
  have aux : ∀ n : ℕ, ∀ T : Template G C U, T.Witness k →
      U.card - T.precoloured.card = n → ∃ T' : Template G C U, T'.Witness k ∧ T'.Good k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hT hn
      by_cases hgood : T.Good k
      · exact ⟨T, hT, hgood⟩
      · change ¬ ∀ v ∈ U \ T.precoloured, (T.forbidden v).card < k at hgood
        push Not at hgood
        obtain ⟨v, hv, hFge⟩ := hgood
        have hFle := hT.2.1 v hv
        have hFk : (T.forbidden v).card = k := by omega
        have hbudget := (T.precoloured_add_forbidden_le_cost k v hv).trans_lt hT.1
        rw [hFk] at hbudget
        have hpre : T.precoloured.card + 1 < 2 * k := by
          by_contra hn
          have hmul := Nat.mul_le_mul_left k (Nat.le_of_not_gt hn)
          nlinarith
        have hsize : (T.forbidden v).card + T.precoloured.card < C.card := by omega
        obtain ⟨f, hf, hold, hvF⟩ := extend_one T.proper T.forbidden v (Finset.mem_sdiff.mp hv).2 hsize
        let T' := T.promote v (Finset.mem_sdiff.mp hv).1 f hf
        have hT' : T'.Witness k := T.promote_witness k hT v hv hFge f hf hold hvF
        have hcard : T'.precoloured.card = T.precoloured.card + 1 := by
          exact Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2
        have hcardU := Finset.card_le_card T'.precoloured_subset
        exact ih (U.card - T'.precoloured.card) (by omega) T' hT' rfl
  obtain ⟨T, hT⟩ := hU
  exact aux _ T hT rfl

end

end HadwigerConstant.Nguyen
