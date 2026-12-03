import HadwigerConstant.History.Incidence

/-!
# The actual exceptional vertices of a snapshot

Only paths contained entirely in the current snapshot are contracted.
The two path families are treated separately and may intersect each
other. Their exceptional sets are then united, exactly as in9.1.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion
open scoped Classical
universe u
variable {V : Type u} {I : Type} [Fintype V] [DecidableEq V] [Fintype I]
  (G : SimpleGraph V)

noncomputable def containedPaths (P : I → GraphPath G) (snapshot : Finset V) : Finset I :=
  Finset.univ.filter (fun i => (P i).vertices ⊆ (snapshot : Set V))

noncomputable def touchingContained (P : I → GraphPath G) (snapshot : Finset V) (v : V) : Finset I :=
  (containedPaths G P snapshot).filter (fun i => ∃ w ∈ (P i).vertices, G.Adj v w)

noncomputable def exceptional (P : I → GraphPath G) (snapshot : Finset V) (t : ℕ) (η : ℝ) : Finset V :=
  (Finset.univ \ snapshot).filter (fun v => (1 + η) * (t : ℝ) ≤ ((touchingContained G P snapshot v).card : ℝ))

omit [DecidableEq V] in
theorem touchingContained_card (P : I → GraphPath G) (snapshot : Finset V) (v : V) :
    (BlockContraction.touching G (fun i : containedPaths G P snapshot => (P i.val).vertices) v).card =
      (touchingContained G P snapshot v).card := by
  classical
  have himage : (BlockContraction.touching G
      (fun i : containedPaths G P snapshot => (P i.val).vertices) v).image Subtype.val =
      touchingContained G P snapshot v := by
    ext i
    simp only [BlockContraction.touching, touchingContained, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.property, hj⟩
    · rintro ⟨hi, hw⟩
      exact ⟨⟨i, hi⟩, hw, rfl⟩
  rw [← himage, Finset.card_image_of_injective _ Subtype.val_injective]

theorem exceptional_card_bound (hNP : NorinPostleStatement.{u})
    (P : I → GraphPath G) (hP : Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices))
    (snapshot : Finset V) (t : ℕ) (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t)
    (η : ℝ) (hη : 0 < η) :
    ((exceptional G P snapshot t η).card : ℝ) ≤ incidenceCoefficient t η * Fintype.card I := by
  classical
  have hbound := BlockContraction.outside_many_paths_bound G hNP
    (fun i : containedPaths G P snapshot => P i.val)
    (fun i j hij => hP (fun he => hij (Subtype.ext he))) t ht hno η hη
    (exceptional G P snapshot t η)
    (fun v hv i hvi =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2
        ((Finset.mem_filter.mp i.property).2 hvi))
    (fun v hv => by rw [touchingContained_card]; exact (Finset.mem_filter.mp hv).2)
  have hcard : Fintype.card (containedPaths G P snapshot) ≤ Fintype.card I := by
    simpa only [Fintype.card_coe] using Finset.card_le_univ (containedPaths G P snapshot)
  have hf : 0 ≤ incidenceCoefficient t η := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    unfold incidenceCoefficient
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg ht1)) (sq_nonneg _))
      (div_nonneg (by norm_num) hη.le)
  exact hbound.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hf)

theorem two_family_exceptional_bound {J : Type} [Fintype J]
    (hNP : NorinPostleStatement.{u}) (P : I → GraphPath G) (Q : J → GraphPath G)
    (hP : Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices))
    (hQ : Pairwise (fun i j => Disjoint (Q i).vertices (Q j).vertices))
    (snapshot : Finset V) (t : ℕ) (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t) (η : ℝ) (hη : 0 < η) :
    (((exceptional G P snapshot t η ∪ exceptional G Q snapshot t η).card : ℕ) : ℝ) ≤
      incidenceCoefficient t η * ((Fintype.card I + Fintype.card J : ℕ) : ℝ) := by
  have hPbound := exceptional_card_bound G hNP P hP snapshot t ht hno η hη
  have hQbound := exceptional_card_bound G hNP Q hQ snapshot t ht hno η hη
  have hcard : (((exceptional G P snapshot t η ∪ exceptional G Q snapshot t η).card : ℕ) : ℝ) ≤
      ((exceptional G P snapshot t η).card : ℝ) + (exceptional G Q snapshot t η).card := by
    exact_mod_cast Finset.card_union_le (exceptional G P snapshot t η) (exceptional G Q snapshot t η)
  push_cast
  nlinarith

assert_no_sorry touchingContained_card
assert_no_sorry exceptional_card_bound
assert_no_sorry two_family_exceptional_bound
#print axioms two_family_exceptional_bound
end HadwigerConstant.History
