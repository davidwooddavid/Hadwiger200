import HadwigerConstant.Paths.Systems

/-! Exact endpoint coverage and finite endpoint counts for saved systems. -/

set_option autoImplicit false
namespace HadwigerConstant.History
open Paths
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

theorem system_start_injective {A B : Set V} {q : ℕ} (Q : PathSystem G A B q) :
    Function.Injective (fun i => (Q.path i).start) := by
  intro i j heq
  by_contra hij
  apply Set.disjoint_left.mp (Q.disjoint hij) (Q.path i).start_mem
  change (Q.path i).start = (Q.path j).start at heq
  rw [heq]
  exact (Q.path j).start_mem

theorem system_finish_injective {A B : Set V} {q : ℕ} (Q : PathSystem G A B q) :
    Function.Injective (fun i => (Q.path i).finish) := by
  intro i j heq
  by_contra hij
  apply Set.disjoint_left.mp (Q.disjoint hij) (Q.path i).finish_mem
  change (Q.path i).finish = (Q.path j).finish at heq
  rw [heq]
  exact (Q.path j).finish_mem

theorem system_covers_starts {W : Finset V} {B : Set V}
    (Q : PathSystem G (W : Set V) B W.card) : (W : Set V) ⊆ Q.vertices := by
  let f : Fin W.card → W := fun i => ⟨(Q.path i).start, Q.start_mem i⟩
  have hinj : Function.Injective f := fun i j he => system_start_injective Q (congrArg Subtype.val he)
  have hsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩ |>.2
  intro w hw
  obtain ⟨i, hi⟩ := hsurj ⟨w, hw⟩
  refine ⟨i, ?_⟩
  have he : (Q.path i).start = w := congrArg Subtype.val hi
  exact he ▸ (Q.path i).start_mem

theorem system_covers_finishes {A : Set V} {T : Finset V}
    (Q : PathSystem G A (T : Set V) T.card) : (T : Set V) ⊆ Q.vertices := by
  let f : Fin T.card → T := fun i => ⟨(Q.path i).finish, Q.finish_mem i⟩
  have hinj : Function.Injective f := fun i j he => system_finish_injective Q (congrArg Subtype.val he)
  have hsurj := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩ |>.2
  intro w hw
  obtain ⟨i, hi⟩ := hsurj ⟨w, hw⟩
  refine ⟨i, ?_⟩
  have he : (Q.path i).finish = w := congrArg Subtype.val hi
  exact he ▸ (Q.path i).finish_mem

noncomputable def systemEnds {A B : Set V} {q : ℕ} (Q : PathSystem G A B q) : Finset V :=
  Finset.univ.image (fun i => (Q.path i).start) ∪ Finset.univ.image (fun i => (Q.path i).finish)

theorem systemEnds_card {A B : Set V} {q : ℕ} (Q : PathSystem G A B q) :
    (systemEnds Q).card ≤ 2 * q := by
  have h := Finset.card_union_le (Finset.univ.image (fun i => (Q.path i).start))
    (Finset.univ.image (fun i => (Q.path i).finish))
  have hstart := Finset.card_image_le (s := Finset.univ) (f := fun i => (Q.path i).start)
  have hfinish := Finset.card_image_le (s := Finset.univ) (f := fun i => (Q.path i).finish)
  simp only [Finset.card_univ, Fintype.card_fin] at hstart hfinish
  change (systemEnds Q).card ≤ _ at h
  omega

theorem system_covers_starts_of_card {W : Finset V} {B : Set V} {q : ℕ}
    (Q : PathSystem G (W : Set V) B q) (hq : q = W.card) : (W : Set V) ⊆ Q.vertices := by
  cases hq
  exact system_covers_starts Q

theorem system_covers_finishes_of_card {A : Set V} {T : Finset V} {q : ℕ}
    (Q : PathSystem G A (T : Set V) q) (hq : q = T.card) : (T : Set V) ⊆ Q.vertices := by
  cases hq
  exact system_covers_finishes Q

assert_no_sorry system_start_injective
assert_no_sorry system_finish_injective
assert_no_sorry system_covers_starts
assert_no_sorry system_covers_finishes
assert_no_sorry systemEnds_card
assert_no_sorry system_covers_starts_of_card
assert_no_sorry system_covers_finishes_of_card
#print axioms system_covers_starts
end HadwigerConstant.History
