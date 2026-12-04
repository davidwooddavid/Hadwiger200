import Mathlib.Tactic

/-! # Exact integer thresholds in the KKY degree-linkage proof -/
set_option autoImplicit false
namespace HadwigerConstant.Arithmetic.DegreeLinked

/-- The exact natural-number form of Thomas--Wollan Theorem4.1's
external KKY minimum-degree input. -/
def Condition (n k δ : ℕ) : Prop :=
  3 * k ≤ n ∧ (4 * k ≤ n → n + 2 * k ≤ 2 * δ + 3) ∧
    (n < 4 * k → n + 5 * k ≤ 3 * δ + 5)

lemma pair_bound {n k δ : ℕ} (h : Condition n k δ) : n + 2 * k ≤ 2 * δ + 3 := by
  rcases h with ⟨hn, hlarge, hsmall⟩
  by_cases hnk : 4 * k ≤ n
  · exact hlarge hnk
  · have hs := hsmall (by omega)
    omega

lemma four_degree_strict {n k δ : ℕ} (h : Condition n k δ) :
    2 * n + 4 * k < 4 * δ + 8 := by
  rcases h with ⟨hn, hlarge, hsmall⟩
  by_cases hnk : 4 * k ≤ n
  · have hl := hlarge hnk
    omega
  · have hs := hsmall (by omega)
    omega

/-- Deleting the two ends of an adjacent prescribed pair preserves the
exact thresholds for one fewer pair, including the two range crossings. -/
lemma adjacent_pair_reduction {n k δ n' k' δ' : ℕ}
    (h : Condition n k δ) (hn : n = n' + 2) (hk : k = k' + 1)
    (hdegree : δ ≤ δ' + 2) : Condition n' k' δ' := by
  rcases h with ⟨horder, hlarge, hsmall⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro hnewlarge
    by_cases holdlarge : 4 * k ≤ n
    · have hl := hlarge holdlarge
      omega
    · have hs := hsmall (by omega)
      omega
  · intro hnewsmall
    have hs := hsmall (by omega)
    omega

/-- The k=1 induction base requires only connectedness from this
standard exact threshold. -/
lemma one_pair_order {n δ : ℕ} (h : Condition n 1 δ) : n ≤ 2 * δ + 1 := by
  have hh := pair_bound h
  omega

lemma small_hall_contradiction {n k δ : ℕ}
    (hsmall : n + 5 * k ≤ 3 * δ + 5) (hbad : 3 * δ + 6 ≤ n + 5 * k) : False := by
  omega

end HadwigerConstant.Arithmetic.DegreeLinked
