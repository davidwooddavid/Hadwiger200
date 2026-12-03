import HadwigerConstant.ReedSeymour.InducedComponents

/-!
# Walks cannot cross distinct residual components

This is the separation fact used by Reed--Seymour's minimal connected
transversal argument. The proof uses the actual finite partition and
literal walk supports.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

theorem part_closed_of_adj (P : Finpartition S)
    (hAnti : ∀ i j : P.parts, i ≠ j → ∀ x ∈ i.val, ∀ y ∈ j.val, ¬ G.Adj x y)
    (i : P.parts) {x y : V} (hx : x ∈ i.val) (hy : y ∈ S) (hxy : G.Adj x y) :
    y ∈ i.val := by
  obtain ⟨Y, hY, hyY⟩ := P.exists_mem hy
  by_cases he : i.val = Y
  · exact he ▸ hyY
  · exact (hAnti i ⟨Y, hY⟩ (fun h => he (congrArg Subtype.val h)) x hx y hyY hxy).elim

theorem part_walk_closed (P : Finpartition S)
    (hAnti : ∀ i j : P.parts, i ≠ j → ∀ x ∈ i.val, ∀ y ∈ j.val, ¬ G.Adj x y)
    (i : P.parts) {a b : V} (p : G.Walk a b)
    (hp : ∀ x ∈ p.support, x ∈ S) (ha : a ∈ i.val) : b ∈ i.val := by
  induction p with
  | nil => exact ha
  | @cons a c b hac p ih =>
    have hc : c ∈ i.val := part_closed_of_adj P hAnti i ha
      (hp c (List.mem_cons_of_mem _ p.start_mem_support)) hac
    exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hc

end HadwigerConstant.ReedSeymour
