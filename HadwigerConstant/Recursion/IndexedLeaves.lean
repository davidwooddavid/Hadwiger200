import HadwigerConstant.Recursion.BinaryConstruction

/-! # Finite indexing of the seven actual constructed leaf sets -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Arithmetic.Assembly
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V]

lemma index_seven_leaves (L : List (List Bool × Finset V))
    (hWords : L.map Prod.fst = recursiveWords)
    (P : List Bool → Finset V → Prop) (hP : ∀ item ∈ L, P item.1 item.2)
    (hD : L.Pairwise (fun x y => Disjoint x.2 y.2)) :
    ∃ F : Fin 7 → Finset V, (∀ i, P (recursiveWord i) (F i)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) := by
  have hLength : L.length = 7 := by
    have h := congrArg List.length hWords
    simpa only [List.length_map, recursiveWords, List.length_cons, List.length_nil] using h
  let index (i : Fin 7) : Fin L.length := ⟨i.val, by rw [hLength]; exact i.isLt⟩
  let F (i : Fin 7) := (L.get (index i)).2
  have hWord (i : Fin 7) : (L.get (index i)).1 = recursiveWord i := by
    have hGet := congrArg (fun words : List (List Bool) => words[i.val]!) hWords
    have hIndex : i.val < (L.map Prod.fst).length := by rw [List.length_map, hLength]; exact i.isLt
    rw [getElem!_pos (L.map Prod.fst) i.val hIndex, List.getElem_map] at hGet
    simpa only [List.get_eq_getElem, recursiveWord] using hGet
  refine ⟨F, ?_, ?_⟩
  · intro i
    have h := hP (L.get (index i)) (List.get_mem _ _)
    rw [hWord i] at h
    exact h
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_get.mp hD) (index i) (index j) hlt
    · exact ((List.pairwise_iff_get.mp hD) (index j) (index i) hgt).symm

assert_no_sorry index_seven_leaves
#print axioms index_seven_leaves
end HadwigerConstant.Recursion
