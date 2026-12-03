import Mathlib.Logic.Relation

/-! # Sorting a finite sequence of two commuting kinds of steps -/

set_option autoImplicit false
namespace HadwigerConstant.Combinatorics
universe u
variable {α : Type u} {R S : α → α → Prop}

/-- A final S-step can be moved across a finite R-chain by repeatedly
using the actual one-step commutation square. -/
theorem move_step_across_chain
    (hcomm : ∀ {a b c}, R a b → S b c → ∃ d, S a d ∧ R d c)
    {a b c : α} (hR : Relation.ReflTransGen R a b) (hS : S b c) :
    ∃ d, S a d ∧ Relation.ReflTransGen R d c := by
  induction hR generalizing c with
  | refl => exact ⟨c, hS, .refl⟩
  | @tail x y hxy hlast ih =>
    obtain ⟨z, hxz, hzc⟩ := hcomm hlast hS
    obtain ⟨d, had, hdz⟩ := ih hxz
    exact ⟨d, had, .tail hdz hzc⟩

/-- Every finite mixed chain can be reordered into all S-steps followed
by all R-steps, without changing either endpoint. -/
theorem sort_two_relations
    (hcomm : ∀ {a b c}, R a b → S b c → ∃ d, S a d ∧ R d c)
    {a b : α} (h : Relation.ReflTransGen (fun x y => R x y ∨ S x y) a b) :
    ∃ d, Relation.ReflTransGen S a d ∧ Relation.ReflTransGen R d b := by
  induction h with
  | refl => exact ⟨a, .refl, .refl⟩
  | @tail x y hxy hlast ih =>
    obtain ⟨d, had, hdx⟩ := ih
    rcases hlast with hR | hS
    · exact ⟨d, had, .tail hdx hR⟩
    · obtain ⟨e, hde, hey⟩ := move_step_across_chain hcomm hdx hS
      exact ⟨e, .tail had hde, hey⟩

end HadwigerConstant.Combinatorics
