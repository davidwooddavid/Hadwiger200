import HadwigerConstant.Paths.Systems

/-! # Renaming a finite path family without changing its objective -/

set_option autoImplicit false
namespace HadwigerConstant.Paths.PathSystem
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {A B : Set V} {q r : ℕ}

def reindex (Q : PathSystem G A B q) (e : Fin r ≃ Fin q) : PathSystem G A B r where
  path i := Q.path (e i)
  start_mem i := Q.start_mem (e i)
  finish_mem i := Q.finish_mem (e i)
  disjoint := fun _ _ h => Q.disjoint (fun heq => h (e.injective heq))

@[simp] theorem reindex_length (Q : PathSystem G A B q) (e : Fin r ≃ Fin q) :
    (Q.reindex e).length = Q.length := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

@[simp] theorem reindex_vertices (Q : PathSystem G A B q) (e : Fin r ≃ Fin q) :
    (Q.reindex e).vertices = Q.vertices := by
  ext v
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, by simpa only [reindex, Equiv.apply_symm_apply] using hi⟩

theorem IsMinimum.reindex (Q : PathSystem G A B q) (hQ : Q.IsMinimum) (e : Fin r ≃ Fin q) :
    (Q.reindex e).IsMinimum := by
  intro P
  rw [reindex_length]
  have h := hQ (P.reindex e.symm)
  simpa only [reindex_length] using h

def restrictFinish (Q : PathSystem G A B q) (T : Set V)
    (hT : ∀ i, (Q.path i).finish ∈ T) : PathSystem G A T q where
  path := Q.path
  start_mem := Q.start_mem
  finish_mem := hT
  disjoint := Q.disjoint

theorem IsMinimum.restrictFinish (Q : PathSystem G A B q) (hQ : Q.IsMinimum)
    (T : Set V) (hT : ∀ i, (Q.path i).finish ∈ T) (hTB : T ⊆ B) :
    (Q.restrictFinish T hT).IsMinimum := by
  intro P
  let P' : PathSystem G A B q :=
    { path := P.path, start_mem := P.start_mem,
      finish_mem := fun i => hTB (P.finish_mem i), disjoint := P.disjoint }
  exact hQ P'

assert_no_sorry reindex
assert_no_sorry reindex_length
assert_no_sorry reindex_vertices
assert_no_sorry IsMinimum.reindex
assert_no_sorry restrictFinish
assert_no_sorry IsMinimum.restrictFinish
#print axioms IsMinimum.reindex
end HadwigerConstant.Paths.PathSystem
