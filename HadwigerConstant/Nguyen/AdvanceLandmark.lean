import HadwigerConstant.Nguyen.ReductionState

/-!
# The literal swap-and-paint step between two landmarks

The construction colours every current block part except one, then swaps
that omitted part into the new carry position. The state records actual
vertex colours, so both properness and the count of used colours are
preserved through the induction.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ}
  {F : V → Finset ℕ} {P B : Finset V} {base : V → ℕ} {k : ℕ}

/-- One actual inductive step in Nguyen Claim4.7. -/
theorem advance_landmark_colouring
    (Q : CriticalFitSequence P (fun v => (F v).card) k) (hk : 1 ≤ k)
    (hP : G.IsIndepSet (P : Set V)) (hBP : Disjoint B P)
    (hfree : k ≤ (C \ B.image base).card)
    (r t : Fin Q.landmarkCount) (hrt : t.val = r.val + 1)
    (state : LandmarkColouring G C F P B base Q r) :
    Nonempty (LandmarkColouring G C F P B base Q t) := by
  let a := Q.landmark r
  let b := Q.landmark t
  let D := prefixVertices Q.part state.perm a.val
  let A := B ∪ D
  have hrt' : r < t := by change r.val < t.val; omega
  have hab : a ≤ b := (Q.landmark_strictMono hrt').le
  obtain ⟨j, haj, hjb, f, hsafe, hcount⟩ := choose_landmark_block_colours F Q hk
    (C \ B.image base) hfree state.perm r t hrt state.tail_fixed
  let S := (Finset.Icc a b).erase j
  let R := fun i => Q.part (state.perm i)
  let N := S.biUnion R
  have hR : Pairwise fun i l => Disjoint (R i) (R l) :=
    permuted_parts_disjoint Q.part Q.disjoint state.perm
  have hN : N ⊆ P := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact Q.subset (state.perm i) hxi
  have hDN : Disjoint D N := by
    apply biUnion_parts_disjoint R hR
    apply Finset.disjoint_left.mpr
    intro i hi hiS
    have hia := (Finset.mem_filter.mp hi).2
    have hai := (Finset.mem_Icc.mp (Finset.mem_erase.mp hiS).2).1
    change a.val ≤ i.val at hai
    omega
  have hBN : Disjoint B N := hBP.mono_right hN
  have hAN : Disjoint A N := Finset.disjoint_union_left.mpr ⟨hBN, hDN⟩
  have hsub : ∀ i ∈ S, R i ⊆ P := fun i _ => Q.subset (state.perm i)
  have hA : A ⊆ B ∪ P := Finset.union_subset_union_right (Q.prefixVertices_subset state.perm a.val)
  have hbaseImage : B.image state.colour = B.image base :=
    Finset.image_congr (fun x hx => state.base_fixed x hx)
  have hfree' : ∀ i ∈ S, f i ∈ C \ B.image state.colour := by
    intro i hi
    rw [hbaseImage]
    exact (hsafe i (Finset.mem_erase.mp hi).2).1
  have hforbidden : ∀ i ∈ S, ∀ x ∈ R i, f i ∉ F x := by
    intro i hi
    exact (hsafe i (Finset.mem_erase.mp hi).2).2
  obtain ⟨hproper, hold, hnewForbidden, hnewCount⟩ := paint_independent_piece G C A B P S R f
    state.colour F hR hsub hP hA hAN state.proper hfree' hforbidden
  let g := paintParts S R f state.colour
  let p := swapPositions state.perm j b
  have hprefix : prefixVertices Q.part p b.val = D ∪ N :=
    prefixVertices_swap Q.part state.perm a j b haj hjb
  have htail : ∀ i, b.val < i.val → p i = i := by
    intro i hi
    have hib : i ≠ b := by intro h; subst i; omega
    have hij : i ≠ j := by
      intro h
      subst i
      change j.val ≤ b.val at hjb
      omega
    change state.perm (Equiv.swap j b i) = i
    rw [Equiv.swap_apply_of_ne_of_ne hij hib]
    exact state.tail_fixed i (lt_of_le_of_lt (show a.val ≤ b.val from hab) hi)
  have hDimage : D.image g = D.image state.colour :=
    Finset.image_congr (fun x hx => hold x (Finset.mem_union_right B hx))
  have hq : Q.landmarkQ r ≤ Q.landmarkQ t := (Q.landmarkQ_strictMono hk hrt').le
  refine ⟨{
    perm := p
    tail_fixed := htail
    colour := g
    proper := ?_
    base_fixed := ?_
    forbidden := ?_
    free := ?_
    colour_bound := ?_ }⟩
  · rw [hprefix, ← Finset.union_assoc]
    exact hproper
  · intro x hx
    exact (hold x (Finset.mem_union_left D hx)).trans (state.base_fixed x hx)
  · intro x hx
    rw [hprefix] at hx
    rcases Finset.mem_union.mp hx with hxD | hxN
    · change paintParts S R f state.colour x ∉ F x
      rw [hold x (Finset.mem_union_right B hxD)]
      exact state.forbidden x hxD
    · exact hnewForbidden x hxN
  · intro x hx
    rw [hprefix] at hx
    rcases Finset.mem_union.mp hx with hxD | hxN
    · change paintParts S R f state.colour x ∉ B.image base
      rw [hold x (Finset.mem_union_right B hxD)]
      exact state.free x hxD
    · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hxN
      change paintParts S R f state.colour x ∉ B.image base
      rw [paintParts_on_part S R f state.colour hR i hi x hxi]
      exact (Finset.mem_sdiff.mp (hsafe i (Finset.mem_erase.mp hi).2).1).2
  · rw [hprefix, Finset.image_union]
    rw [hDimage]
    have hcard := Finset.card_union_le (D.image g) (N.image g)
    rw [hDimage] at hcard
    have h_old := state.colour_bound
    change (D.image state.colour).card ≤ Q.landmarkQ r at h_old
    change (N.image g).card ≤ (S.image f).card at hnewCount
    change (S.image f).card ≤ Q.landmarkQ t - Q.landmarkQ r at hcount
    omega

end

end HadwigerConstant.Nguyen
