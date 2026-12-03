import HadwigerConstant.Separation.WovenRound
import HadwigerConstant.Graph.ConnectedUnions

/-!
# Extending the actual branch sets during one round

The old branches and adjacencies are retained. The two mixed paths and
the district linkage connect each old tip to its new tip. The district
clique adds exactly the adjacencies among this round's selected labels.
All connectedness, disjointness and support conditions are proved below.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HadwigerConstant.Separation
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ} {F J : Finset V}
variable {tips : Fin a → V} {H : SimpleGraph (Fin a)}

noncomputable def cliqueOn (I : Finset (Fin a)) : SimpleGraph (Fin a) where
  Adj i j := i ≠ j ∧ i ∈ I ∧ j ∈ I
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] in
private theorem connected_union (A B : Set V) (hA : (G.induce A).Connected)
    (hB : (G.induce B).Connected) (hMeet : (A ∩ B).Nonempty) :
    (G.induce (A ∪ B)).Connected :=
  SimpleGraph.induce_union_connected hA.preconnected hB.preconnected hMeet

omit [Fintype V] in
/-- This is the branch formula in the joint proof of9.1 and9.2. The
clique and linkage are obtained from wovenness inside the actual J. -/
theorem extend_model (P : RoundPathData G F J tips) (M : MinorModel G H)
    (hMF : ∀ i, M.branch i ⊆ (F : Set V)) (hRoot : M.RootedAt tips)
    (hJF : Disjoint J F) (I : Finset (Fin a))
    (hW : Woven (G.induce (J : Set V)) I.card a) :
    ∃ N : MinorModel G (H ⊔ cliqueOn I),
      (∀ i, M.branch i ⊆ N.branch i) ∧
      N.RootedAt (fun i => (P.path (i, true)).start) ∧
      ∀ i, N.branch i ⊆ (F : Set V) ∪ (J : Set V) ∪ {v | ∃ x, v ∈ (P.path x).vertices} := by
  obtain ⟨Y, Q, hYroot, hYJ, hQJ, hQY⟩ := P.woven_pieces I hW
  have hEnd (i : Fin a) (b : Bool) : (P.path (i, b)).finish ∈ (Q.path i).vertices := by
    cases b with
    | false => rw [← Q.start_eq i]; exact (Q.path i).start_mem
    | true => rw [← Q.finish_eq i]; exact (Q.path i).finish_mem
  have hPQ (i j : Fin a) (b : Bool) (v : V)
      (hvP : v ∈ (P.path (i, b)).vertices) (hvQ : v ∈ (Q.path j).vertices) : i = j := by
    have he := P.finish_only (i, b) v hvP (hQJ j hvQ)
    by_contra hne
    have hvQi : v ∈ (Q.path i).vertices := by rw [he]; exact hEnd i b
    exact Set.disjoint_left.mp (Q.disjoint hne) hvQi hvQ
  have hPY (i : Fin a) (b : Bool) (j : I) (v : V)
      (hvP : v ∈ (P.path (i, b)).vertices) (hvY : v ∈ Y.branch j) : i = j.val := by
    have he := P.finish_only (i, b) v hvP (hYJ j hvY)
    have hvQi : v ∈ (Q.path i).vertices := by rw [he]; exact hEnd i b
    exact (hQY i j v hvQi hvY).1
  have hBP (i j : Fin a) (b : Bool) (v : V)
      (hvB : v ∈ M.branch i) (hvP : v ∈ (P.path (j, b)).vertices) : i = j := by
    obtain ⟨_, he⟩ := P.old_contact j b v hvP (hMF i hvB)
    by_contra hne
    have hvBj : v ∈ M.branch j := by rw [he]; exact hRoot j
    exact Set.disjoint_left.mp (M.disjoint hne) hvB hvBj
  have hBQ (i j : Fin a) (v : V) (hvB : v ∈ M.branch i) (hvQ : v ∈ (Q.path j).vertices) : False :=
    Finset.disjoint_left.mp hJF (hQJ j hvQ) (hMF i hvB)
  have hBY (i : Fin a) (j : I) (v : V) (hvB : v ∈ M.branch i) (hvY : v ∈ Y.branch j) : False :=
    Finset.disjoint_left.mp hJF (hYJ j hvY) (hMF i hvB)
  let branch (i : Fin a) : Set V := M.branch i ∪ (P.path (i, false)).vertices ∪
    (Q.path i).vertices ∪ (P.path (i, true)).vertices ∪
    {v | ∃ hi : i ∈ I, v ∈ Y.branch ⟨i, hi⟩}
  have hRetain (i : Fin a) : M.branch i ⊆ branch i := fun _ hv => Or.inl (Or.inl (Or.inl (Or.inl hv)))
  have hPath (i : Fin a) (b : Bool) : (P.path (i, b)).vertices ⊆ branch i := by
    intro v hv
    cases b with
    | false => exact Or.inl (Or.inl (Or.inl (Or.inr hv)))
    | true => exact Or.inl (Or.inr hv)
  have hLink (i : Fin a) : (Q.path i).vertices ⊆ branch i := fun _ hv => Or.inl (Or.inl (Or.inr hv))
  have hClique (i : I) : Y.branch i ⊆ branch i.val := fun _ hv => Or.inr ⟨i.property, hv⟩
  have hConn (i : Fin a) : (G.induce (branch i)).Connected := by
    have hc₁ := connected_union (M.branch i) (P.path (i, false)).vertices (M.connected i)
      (P.path (i, false)).connected_vertices ⟨tips i, hRoot i, by rw [← P.start_old i]; exact (P.path (i, false)).start_mem⟩
    have hc₂ := connected_union _ (Q.path i).vertices hc₁ (Q.path i).connected_vertices
      ⟨(P.path (i, false)).finish, Or.inr (P.path (i, false)).finish_mem, hEnd i false⟩
    have hc₃ := connected_union _ (P.path (i, true)).vertices hc₂
      (P.path (i, true)).connected_vertices
      ⟨(P.path (i, true)).finish, Or.inr (hEnd i true), (P.path (i, true)).finish_mem⟩
    by_cases hi : i ∈ I
    · have hLast : {v | ∃ h : i ∈ I, v ∈ Y.branch ⟨i, h⟩} = Y.branch ⟨i, hi⟩ := by
        ext v
        constructor
        · rintro ⟨h, hv⟩; exact hv
        · intro hv; exact ⟨hi, hv⟩
      change (G.induce (_ ∪ {v | ∃ h : i ∈ I, v ∈ Y.branch ⟨i, h⟩})).Connected
      rw [hLast]
      exact connected_union _ _ hc₃ (Y.connected ⟨i, hi⟩)
        ⟨(P.path (i, false)).finish, Or.inl (Or.inr (hEnd i false)), hYroot ⟨i, hi⟩⟩
    · have hLast : {v | ∃ h : i ∈ I, v ∈ Y.branch ⟨i, h⟩} = ∅ := by ext v; simp [hi]
      change (G.induce (_ ∪ {v | ∃ h : i ∈ I, v ∈ Y.branch ⟨i, h⟩})).Connected
      rw [hLast, Set.union_empty]
      exact hc₃
  have hDisjoint : Pairwise fun i j => Disjoint (branch i) (branch j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    rcases hvi with (((hvBi | hvP₀i) | hvQi) | hvP₁i) | ⟨hi, hvYi⟩
    all_goals rcases hvj with (((hvBj | hvP₀j) | hvQj) | hvP₁j) | ⟨hj, hvYj⟩
    · exact Set.disjoint_left.mp (M.disjoint hij) hvBi hvBj
    · exact hij (hBP i j false v hvBi hvP₀j)
    · exact hBQ i j v hvBi hvQj
    · exact hij (hBP i j true v hvBi hvP₁j)
    · exact hBY i ⟨j, hj⟩ v hvBi hvYj
    · exact hij (hBP j i false v hvBj hvP₀i).symm
    · exact Set.disjoint_left.mp (P.disjoint (fun h => hij (congrArg Prod.fst h))) hvP₀i hvP₀j
    · exact hij (hPQ i j false v hvP₀i hvQj)
    · exact Set.disjoint_left.mp (P.disjoint (fun h => hij (congrArg Prod.fst h))) hvP₀i hvP₁j
    · exact hij (hPY i false ⟨j, hj⟩ v hvP₀i hvYj)
    · exact hBQ j i v hvBj hvQi
    · exact hij (hPQ j i false v hvP₀j hvQi).symm
    · exact Set.disjoint_left.mp (Q.disjoint hij) hvQi hvQj
    · exact hij (hPQ j i true v hvP₁j hvQi).symm
    · exact hij (hQY i ⟨j, hj⟩ v hvQi hvYj).1
    · exact hij (hBP j i true v hvBj hvP₁i).symm
    · exact Set.disjoint_left.mp (P.disjoint (fun h => hij (congrArg Prod.fst h))) hvP₁i hvP₀j
    · exact hij (hPQ i j true v hvP₁i hvQj)
    · exact Set.disjoint_left.mp (P.disjoint (fun h => hij (congrArg Prod.fst h))) hvP₁i hvP₁j
    · exact hij (hPY i true ⟨j, hj⟩ v hvP₁i hvYj)
    · exact hBY j ⟨i, hi⟩ v hvBj hvYi
    · exact hij (hPY j false ⟨i, hi⟩ v hvP₀j hvYi).symm
    · exact hij (hQY j ⟨i, hi⟩ v hvQj hvYi).1.symm
    · exact hij (hPY j true ⟨i, hi⟩ v hvP₁j hvYi).symm
    · exact Set.disjoint_left.mp (Y.disjoint (fun h => hij (congrArg Subtype.val h))) hvYi hvYj
  let N : MinorModel G (H ⊔ cliqueOn I) :=
    { branch := branch
      connected := hConn
      disjoint := hDisjoint
      adjacent := by
        intro i j hadj
        rcases hadj with hOld | ⟨hne, hi, hj⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent i j hOld
          exact ⟨x, hRetain i hx, y, hRetain j hy, hxy⟩
        · obtain ⟨x, hx, y, hy, hxy⟩ := Y.adjacent ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hne)
          exact ⟨x, hClique ⟨i, hi⟩ hx, y, hClique ⟨j, hj⟩ hy, hxy⟩ }
  refine ⟨N, hRetain, (fun i => hPath i true (P.path (i, true)).start_mem), ?_⟩
  intro i v hv
  rcases hv with (((hvB | hvP₀) | hvQ) | hvP₁) | ⟨hi, hvY⟩
  · exact Or.inl (Or.inl (hMF i hvB))
  · exact Or.inr ⟨(i, false), hvP₀⟩
  · exact Or.inl (Or.inr (hQJ i hvQ))
  · exact Or.inr ⟨(i, true), hvP₁⟩
  · exact Or.inl (Or.inr (hYJ ⟨i, hi⟩ hvY))

assert_no_sorry cliqueOn
assert_no_sorry extend_model
#print axioms extend_model
end HadwigerConstant.Separation
