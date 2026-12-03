import HadwigerConstant.History.SequenceConstructors

/-! # Appending one actual complete round to a saved history -/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence

noncomputable def dropFirst (H : Sequence G t a (n + 1)) : Sequence G t a n where
  state i := H.state i.succ
  first i := H.first i.succ
  mixed i := H.mixed i.succ
  next i := H.next i.succ

@[simp] theorem prepend_final {S : FootprintState V a} (B : FirstBatch G t S)
    (M : MixedBatch B) (H : Sequence G t a n) (hStart : H.state 0 = M.nextState) :
    (prepend B M H hStart).state (Fin.last (n + 1)) = H.state (Fin.last n) := rfl

noncomputable def appendWithEndpoints : ∀ {n : ℕ} (H : Sequence G t a n)
    (B : FirstBatch G t (H.state (Fin.last n))) (M : MixedBatch B),
    {T : Sequence G t a (n + 1) //
      T.state 0 = H.state 0 ∧ T.state (Fin.last (n + 1)) = M.nextState}
  | 0, H, B, M => ⟨prepend B M (empty M.nextState) rfl, rfl, rfl⟩
  | n + 1, H, B, M => by
      let T := appendWithEndpoints H.dropFirst B M
      have hStart : T.val.state 0 = (H.mixed 0).nextState :=
        T.property.1.trans (H.next 0)
      exact ⟨prepend (H.first 0) (H.mixed 0) T.val hStart,
        rfl, T.property.2⟩

noncomputable def append (H : Sequence G t a n)
    (B : FirstBatch G t (H.state (Fin.last n))) (M : MixedBatch B) : Sequence G t a (n + 1) :=
  (appendWithEndpoints H B M).val

@[simp] theorem append_start (H : Sequence G t a n)
    (B : FirstBatch G t (H.state (Fin.last n))) (M : MixedBatch B) :
    (H.append B M).state 0 = H.state 0 := (appendWithEndpoints H B M).property.1

@[simp] theorem append_final (H : Sequence G t a n)
    (B : FirstBatch G t (H.state (Fin.last n))) (M : MixedBatch B) :
    (H.append B M).state (Fin.last (n + 1)) = M.nextState :=
  (appendWithEndpoints H B M).property.2

assert_no_sorry dropFirst
assert_no_sorry prepend_final
assert_no_sorry appendWithEndpoints
assert_no_sorry append
assert_no_sorry append_start
assert_no_sorry append_final
#print axioms append
end Sequence
end HadwigerConstant.History
