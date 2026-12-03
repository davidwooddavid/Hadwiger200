import HadwigerConstant.Graph.Woven

/-!
# Shrinking the root and linkage budgets of wovenness

Lemma8.6 pads the smaller root set away from every prescribed pair end,
applies the original woven property and discards the added branches.
The actual extra roots and the exact intersection condition are retained.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Paper8.6. The proof also permits a'=0, which is not needed in the paper. -/
theorem Woven.mono {a a' b b' : ℕ} (hG : Woven G a b) (haa : a' ≤ a) (hbb : b' ≤ b)
    (horder : a + 2 * b ≤ Fintype.card V) : Woven G a' b' := by
  intro R' hR' p hp ends hends
  let E := pairEnds ends
  let O := (R' ∪ E)ᶜ
  have hE : E.card ≤ 2 * p := pairEnds_card_le ends
  have hO : a - a' ≤ O.card := by
    have hu := Finset.card_union_le R' E
    have hc := Finset.card_compl (R' ∪ E)
    have hpb := hp.trans hbb
    change a - a' ≤ (R' ∪ E)ᶜ.card
    omega
  obtain ⟨T, hTO, hTcard⟩ := Finset.exists_subset_card_eq hO
  have hTR : Disjoint R' T := by
    apply Finset.disjoint_left.mpr
    intro v hvR hvT
    exact Finset.mem_compl.mp (hTO hvT) (Finset.mem_union_left _ hvR)
  let R := R' ∪ T
  have hRcard : R.card = a := by
    rw [Finset.card_union_of_disjoint hTR, hR', hTcard]
    omega
  have hsub : R' ⊆ R := Finset.subset_union_left
  have hRE : ∀ v ∈ R, v ∈ E → v ∈ R' := by
    intro v hv hvE
    rcases Finset.mem_union.mp hv with hvR | hvT
    · exact hvR
    · exact (Finset.mem_compl.mp (hTO hvT) (Finset.mem_union_right _ hvE)).elim
  obtain ⟨W⟩ := hG R hRcard p (hp.trans hbb) ends hends
  let e : R' ↪ R :=
    { toFun := fun r => ⟨r.val, hsub r.property⟩
      inj' := by
        intro r s h
        have hv : r.val = s.val := congrArg (fun x : R => x.val) h
        exact Subtype.ext hv }
  refine ⟨{
    model := W.model.reindex_complete e
    rooted := fun r => W.rooted (e r)
    linkage := W.linkage
    intersection := ?_ }⟩
  intro i v hv hmodel
  obtain ⟨r, hr⟩ := hmodel
  have h := W.intersection i v hv ⟨e r, hr⟩
  refine ⟨hRE v h.1 ?_, h.2⟩
  rcases h.2 with hvL | hvR
  · exact hvL.symm ▸ left_mem_pairEnds ends i
  · exact hvR.symm ▸ right_mem_pairEnds ends i

end HadwigerConstant.Graph
