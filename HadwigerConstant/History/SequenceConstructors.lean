import HadwigerConstant.History.Result

/-!
# Empty histories and finite prefixes

The staged separation proof applies the history lemma before extracting
the next region. These constructors retain the exact saved systems in
each prefix, so no density or deletion bound is supplied as extra data.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence

noncomputable def empty (S : FootprintState V a) : Sequence G t a 0 where
  state _ := S
  first i := Fin.elim0 i
  mixed i := Fin.elim0 i
  next i := Fin.elim0 i

noncomputable def takeRounds (H : Sequence G t a n) (m : ℕ) (hm : m ≤ n) : Sequence G t a m where
  state i := H.state ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hm)⟩
  first i := H.first ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  mixed i := H.mixed ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  next i := H.next ⟨i.val, lt_of_lt_of_le i.isLt hm⟩

@[simp] theorem empty_state (S : FootprintState V a) (i : Fin 1) :
    (empty (G := G) (t := t) S).state i = S := rfl

@[simp] theorem prefix_start (H : Sequence G t a n) (m : ℕ) (hm : m ≤ n) :
    (H.takeRounds m hm).state 0 = H.state 0 := rfl

@[simp] theorem prefix_final (H : Sequence G t a n) (m : ℕ) (hm : m ≤ n) :
    (H.takeRounds m hm).state (Fin.last m) = H.state ⟨m, by omega⟩ := rfl


noncomputable def prepend {S : FootprintState V a} (B : FirstBatch G t S) (M : MixedBatch B)
    (H : Sequence G t a n) (hStart : H.state 0 = M.nextState) : Sequence G t a (n + 1) where
  state := Fin.cases (motive := fun _ => FootprintState V a) S H.state
  first i := Fin.cases (motive := fun j : Fin (n + 1) =>
    FirstBatch G t (Fin.cases (motive := fun _ => FootprintState V a) S H.state j.castSucc)) B (fun j => H.first j) i
  mixed i := Fin.cases (motive := fun j : Fin (n + 1) => MixedBatch
    (Fin.cases (motive := fun l : Fin (n + 1) => FirstBatch G t (Fin.cases (motive := fun _ => FootprintState V a) S H.state l.castSucc))
      B (fun l => H.first l) j)) M (fun j => H.mixed j) i
  next i := by
    cases i using Fin.cases with
    | zero => exact hStart
    | succ j => exact H.next j

@[simp] theorem prepend_start {S : FootprintState V a} (B : FirstBatch G t S) (M : MixedBatch B)
    (H : Sequence G t a n) (hStart : H.state 0 = M.nextState) :
    (prepend B M H hStart).state 0 = S := rfl

assert_no_sorry empty
assert_no_sorry takeRounds
assert_no_sorry empty_state
assert_no_sorry prefix_start
assert_no_sorry prefix_final
assert_no_sorry prepend
assert_no_sorry prepend_start
#print axioms takeRounds
end Sequence
end HadwigerConstant.History
