import HadwigerConstant.Recursion.Parameters
import HadwigerConstant.Recursion.BinaryConstruction

/-! # Exact word indices for all six splits and twelve recursive children -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical

def internalWord (i : Fin 6) : List Bool :=
  [[],[false],[true],[false,false],[false,true],[true,true]][i.val]!

def childIndex (i : Fin 6) (b : Bool) : Fin 12 :=
  ⟨2*i.val+(if b then 1 else 0), by split_ifs <;> omega⟩

lemma child_word_eq (i : Fin 6) (b : Bool) :
    recursiveNode (childIndex i b) = internalWord i++[b] := by
  fin_cases i <;> cases b <;> rfl

lemma child_parent_eq (i : Fin 6) (b : Bool) :
    (recursiveNode (childIndex i b)).dropLast = internalWord i := by
  fin_cases i <;> cases b <;> rfl

lemma child_last_eq (i : Fin 6) (b : Bool) :
    (recursiveNode (childIndex i b)).getLast! = b := by
  fin_cases i <;> cases b <;> rfl

lemma internal_not_leaf (i : Fin 6) : internalWord i ∉ recursiveWords := by
  fin_cases i <;> norm_num [internalWord, recursiveWords, List.cons_ne_nil]

lemma exists_internal_index {w : List Bool} (hw : w ∈ BinaryShape.seven.internalWords []) :
    ∃ i : Fin 6, internalWord i = w := by
  rw [BinaryShape.seven_internal_words] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with h | h | h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨3, h.symm⟩
  · exact ⟨4, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨5, h.symm⟩

lemma child_connectivity {a : ℕ} (i : Fin 6) (b : Bool) :
    (if recursiveNode (childIndex i b) ∈ recursiveWords then 4*a else a) ≤
      requested (recursiveNode (childIndex i b))*a-(if b then a else 0) := by
  fin_cases i <;> cases b <;>
    norm_num [childIndex, recursiveNode, recursiveNodes, recursiveWords, requested, List.cons_ne_nil] <;> omega

assert_no_sorry child_word_eq
assert_no_sorry child_parent_eq
assert_no_sorry child_last_eq
assert_no_sorry internal_not_leaf
assert_no_sorry exists_internal_index
assert_no_sorry child_connectivity
end HadwigerConstant.Recursion
