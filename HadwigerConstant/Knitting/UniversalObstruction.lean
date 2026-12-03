import HadwigerConstant.Knitting.UniversalTransport
import HadwigerConstant.Knitting.EdgeMonotonicity
import HadwigerConstant.Knitting.InducedRestriction
import HadwigerConstant.Paths.SeparatorReachability

/-!
# A universal piece yields a rigid separation or a full transport

This is the consequence of the no-rigid-separation claim in Section4.
A failed full transport into a universal piece has a smaller minimum cut.
Its tight path tails realise every admissible partition beyond the
reachable side, making that actual rooted separation rigid.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths Paths.Menger
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Rigidity records goodness of the actual induced far side. Root
containment and the separator-order bound are stated separately. -/
def Rigid (T : Separation G) (a s : ℕ) : Prop :=
  Good (G.induce (T.right : Set V))
    (T.separator.subtype (fun v => v ∈ (T.right : Set V))) a s

/-- Reindexing all starts in a path system preserves the precise union
containing every transported branch. Only the K endpoint is used in K. -/
theorem goodWithin_of_full_system_to_universal_piece (K : Set V) {m a s : ℕ}
    (hK : Universal (G.induce K) m a s) (S : Finset V) (hS : S.card ≤ m)
    (Q : PathSystem G (S : Set V) (K.toFinset : Set V) S.card)
    (hstrict : ∀ i v, v ∈ (Q.path i).vertices → v ∈ K → v = (Q.path i).finish) :
    GoodWithin G (K ∪ Q.vertices) S a s := by
  let e := startEquiv Q
  let path (x : S) := Q.path (e.symm x)
  have hstart (x : S) : (path x).start = x.val := by
    calc
      (path x).start = (e (e.symm x)).val := (startEquiv_apply Q _).symm
      _ = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have hfinish (x : S) : (path x).finish ∈ K := by simpa using Q.finish_mem (e.symm x)
  have hstr (x : S) (v : V) (hv : v ∈ (path x).vertices) (hvK : v ∈ K) :
      v = (path x).finish := hstrict (e.symm x) v hv hvK
  have hd : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices := by
    intro x y hxy
    exact Q.disjoint (fun h => hxy (e.symm.injective h))
  apply (goodWithin_of_paths_to_universal_piece hK hS path hstart hfinish hstr hd).mono_allowed
  rintro v (hv | ⟨x, hx⟩)
  · exact Or.inl hv
  · exact Or.inr ⟨e.symm x, hx⟩

/-- The exact unnumbered obstruction used in Section4. If a universal
induced piece cannot realise S by transport, a smaller rooted rigid
separation exists. Its far side and all its branches are constructed. -/
theorem rigid_separation_of_universal_piece (K : Set V) {m a s : ℕ} (hs : 1 ≤ s)
    (hK : Universal (G.induce K) m a s) (S : Finset V) (hS : S.card ≤ m)
    (hbad : ¬ Good G S a s) :
    ∃ T : Separation G, T.Nontrivial ∧ S ⊆ T.left ∧ T.order < S.card ∧ Rigid T a s := by
  let B : Finset V := K.toFinset
  obtain ⟨Z, hZ⟩ := exists_minimum_separator (G := G) (A := (S : Set V)) (B := (B : Set V))
  have hsmall : Z.card < S.card := by
    by_contra hlarge
    have hbound : S.card ≤ Z.card := Nat.le_of_not_gt hlarge
    have hnone : NoSmallSeparator G (S : Set V) (B : Set V) S.card := by
      intro Y hY
      apply (survives_iff_not_separates Y).mpr
      intro hsep
      exact not_lt_of_ge (hbound.trans (hZ.2 Y hsep)) hY
    obtain ⟨Q, hQ⟩ := Extraction.vertex_menger hnone
    apply hbad
    exact (goodWithin_of_full_system_to_universal_piece K hK S hS Q
      (fun i v hv hvK => (hQ i).2.2.2 v hv (by simpa [B] using hvK))).good
  let U := reachableSide G (S : Set V) Z
  let T := reachableSeparation (G := G) (A := (S : Set V)) Z
  have hBcard : S.card ≤ B.card := by simpa [B] using hS.trans hK.1
  have hAexists : ∃ v ∈ (S : Set V), v ∉ Z := by
    obtain ⟨v, hv, hvZ⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    exact ⟨v, hv, hvZ⟩
  have hBexists : ∃ v ∈ (B : Set V), v ∉ Z := by
    obtain ⟨v, hv, hvZ⟩ := Finset.exists_mem_notMem_of_card_lt_card (hsmall.trans_le hBcard)
    exact ⟨v, hv, hvZ⟩
  have hnontrivial : T.Nontrivial := reachableSeparation_nontrivial hZ.1 hAexists hBexists
  have hrooted : S ⊆ T.left := reachableSeparation_rooted Z Set.Subset.rfl
  have hseparator : T.separator = Z := reachableSeparation_separator Z
  have horder : T.order < S.card := by rw [Separation.order, hseparator]; exact hsmall
  obtain ⟨Q, hQB, hQavoid⟩ := hZ.has_tails_avoiding_reachable_side
  have hgood : GoodWithin G (K ∪ Q.vertices) Z a s :=
    goodWithin_of_full_system_to_universal_piece K hK Z (hsmall.le.trans hS) Q
      (fun i v hv hvK => hQB i v hv (by simpa [B] using hvK))
  have hKL : K ⊆ Uᶜ := by
    intro v hv
    exact not_mem_reachableSide_of_end hZ.1 (by simpa [B] using hv)
  have hgoodfar : GoodWithin G Uᶜ Z a s := hgood.mono_allowed
    (Set.union_subset hKL hQavoid)
  have hright : (T.right : Set V) = Uᶜ := by
    ext v
    simp only [T, reachableSeparation, Finset.mem_coe, Finset.mem_compl, Set.mem_toFinset,
      Set.mem_compl_iff, U]
  have hrigid : Rigid T a s := by
    have hgoodT : GoodWithin G (T.right : Set V) Z a s := hgoodfar.mono_allowed
      (fun _ h => by simpa only [hright] using h)
    unfold Rigid
    rw [hseparator]
    exact good_induced_of_goodWithin hs hgoodT
  exact ⟨T, hnontrivial, hrooted, horder, hrigid⟩

/-- Absence of the paper's small rigid separations rules out every
universal induced subgraph of a bad rooted pair. -/
theorem no_universal_piece_of_no_rigid_separation {m a s : ℕ} (hs : 1 ≤ s)
    (S : Finset V) (hS : S.card ≤ m) (hbad : ¬ Good G S a s)
    (hnone : ∀ T : Separation G, T.Nontrivial → S ⊆ T.left → T.order ≤ S.card → ¬ Rigid T a s)
    (K : Set V) : ¬ Universal (G.induce K) m a s := by
  intro hK
  obtain ⟨T, hT, hrooted, horder, hrigid⟩ := rigid_separation_of_universal_piece K hs hK S hS hbad
  exact hnone T hT hrooted horder.le hrigid

/-- The same obstruction excludes arbitrary universal subgraphs, since
adding the missing edges on their vertex sets preserves every realisation. -/
theorem no_universal_subgraph_of_no_rigid_separation {m a s : ℕ} (hs : 1 ≤ s)
    (S : Finset V) (hS : S.card ≤ m) (hbad : ¬ Good G S a s)
    (hnone : ∀ T : Separation G, T.Nontrivial → S ⊆ T.left → T.order ≤ S.card → ¬ Rigid T a s)
    (H : G.Subgraph) : ¬ Universal H.coe m a s := by
  intro hH
  have hle : H.coe ≤ G.induce H.verts := fun _ _ h => H.adj_sub h
  exact no_universal_piece_of_no_rigid_separation hs S hS hbad hnone H.verts
    (hH.mono_edges hle)

end HadwigerConstant.Knitting
