import HadwigerConstant.Nguyen.RankedPaletteEasy
import HadwigerConstant.Nguyen.RankedBoundsBasic
import HadwigerConstant.Nguyen.RankedBoundsHard
import HadwigerConstant.Nguyen.Weights

/-!
# The complete finite-palette assignment in Nguyen Claim4.11

Every class and every available colour is retained. The proof follows
the source's four branches: no positive-t classes, the low-tau case,
and the easy and hard high-tau cases. The actual decreasing order and
ranked greedy choice are used throughout. The assumptions use only the
correct clamp-compatible inequalities proved for the reduction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped BigOperators Classical
universe u

/-- Full Claim4.11 with its exact finite-palette data and strict global
budget. The conclusion contains actual distinct available colours. -/
theorem exists_ranked_palette_representatives {I : Type u} [Fintype I] [DecidableEq I]
    (k d tau : ℕ) (t x y : I → ℕ) (L : I → Finset ℕ)
    (hk : 1 ≤ k) (htau : 1 ≤ tau) (hkd : k ≤ 16 * d)
    (htaux : ∀ i, tau ≤ x i) (hxk : ∀ i, x i < k)
    (hbudget : (∑ i : I, x i) < k * tau)
    (hmin : ∀ i, (t i + 1) * y i ≤ t i * k + x i)
    (hzero : ∀ i, t i = 0 → y i = x i)
    (hlower : ∀ i, t i * (tau + d + ((∑ j : I, t j) - 1)) ≤ x i)
    (hlist : ∀ i, d + k + tau ≤ (L i).card + y i + 1) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, f i ∈ L i := by
  classical
  let s1 := ∑ i : I, t i
  by_cases hallzero : ∀ i, t i = 0
  · apply representatives_of_rank_estimate k tau d x y L hbudget hlist
    intro a rank hrank hbound
    have hlarge : (t a + 1) * tau ≤ x a := by simpa only [hallzero a, zero_add, one_mul] using htaux a
    have h := basic_rank_bound hk htau hrank (htaux a) (hxk a) (hmin a) hbound hlarge
    exact h.trans_le (by omega)
  have hs1 : 1 ≤ s1 := by
    obtain ⟨a, ha⟩ := not_forall.mp hallzero
    have h1 : 1 ≤ t a := Nat.one_le_iff_ne_zero.mpr ha
    have h2 : t a ≤ ∑ i : I, t i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    exact h1.trans h2
  by_cases hlow : tau ≤ d + (s1 - 1)
  · apply representatives_of_rank_estimate k tau d x y L hbudget hlist
    intro a rank hrank hbound
    have hlarge : (t a + 1) * tau ≤ x a :=
      low_tprime_excess_bound hlow (htaux a)
        (by simpa only [Nat.add_assoc] using hlower a)
    have h := basic_rank_bound hk htau hrank (htaux a) (hxk a) (hmin a) hbound hlarge
    exact h.trans_le (by omega)
  have hhigh : d + s1 ≤ tau := by omega
  by_cases heasy : k * (s1 - 1) ≤ k * d + (s1 - 1) * (tau + d + (s1 - 1))
  · exact easy_ranked_representatives k d tau t x y L hk hkd hs1 hhigh htaux hxk hbudget
      hmin hzero hlower hlist heasy
  · apply representatives_of_rank_estimate k tau d x y L hbudget hlist
    intro a rank hrank hbound
    have hhard : k * d + (s1 - 1) * (tau + d + (s1 - 1)) < k * (s1 - 1) := Nat.lt_of_not_ge heasy
    exact hard_rank_bound hk hkd (show d + (s1 - 1) + 1 ≤ tau by omega)
      hhard hrank (htaux a) (hxk a) (hlower a) (hmin a) hbound

end HadwigerConstant.Nguyen
