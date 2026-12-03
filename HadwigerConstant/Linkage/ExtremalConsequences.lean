import HadwigerConstant.Linkage.ExtremalOwners
import HadwigerConstant.Linkage.RestrictedMinimum
import HadwigerConstant.Linkage.TreacherousEnds

/-! # The two extremal owners, their protected region, and TW Claim4.19 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial.ExtremalOwners
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L0 : Partial G ends bound} {i : Fin k}

noncomputable def protectedSet (E : ExtremalOwners L0 i) : Finset V := {E.firstVertex, E.secondVertex}
noncomputable def region (E : ExtremalOwners L0 i) : Finset V := E.second.restrictedClosure i E.protectedSet

lemma vertices_ne (E : ExtremalOwners L0 i) : E.secondVertex ≠ E.firstVertex := by
  simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp E.secondSide).2

lemma second_related (E : ExtremalOwners L0 i) : Related i L0 E.second :=
  E.firstRelated.trans E.secondRelated.forget

lemma first_optimal (E : ExtremalOwners L0 i) (hL : L0.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) : E.first.IsOptimal i :=
  E.firstRelated.optimal hL hbound hinj horder hdegree

lemma second_optimal (E : ExtremalOwners L0 i) (hL : L0.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) : E.second.IsOptimal i :=
  E.second_related.optimal hL hbound hinj horder hdegree

lemma first_small (E : ExtremalOwners L0 i)
    (hsmall : (L0.side i false).card ≤ (L0.side i true).card) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    (E.first.side i false).card ≤ (E.first.side i true).card := by
  rw [E.firstRelated.side_cards hbound hinj horder hdegree false,
    E.firstRelated.side_cards hbound hinj horder hdegree true]
  exact hsmall

lemma second_small (E : ExtremalOwners L0 i)
    (hsmall : (L0.side i false).card ≤ (L0.side i true).card) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    (E.second.side i false).card ≤ (E.second.side i true).card := by
  rw [E.second_related.side_cards hbound hinj horder hdegree false,
    E.second_related.side_cards hbound hinj horder hdegree true]
  exact hsmall

lemma protected_in_T (E : ExtremalOwners L0 i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    E.protectedSet ⊆ E.second.side i true := by
  have hv1 : E.firstVertex ∈ E.second.side i true :=
    E.secondRelated.preserve_protected_side (by simpa only [Finset.singleton_subset_iff] using E.firstSide)
      hbound hinj horder hdegree (Finset.mem_singleton_self _)
  intro v hv
  simp only [protectedSet, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact hv1
  · exact (Finset.mem_sdiff.mp E.secondSide).1

lemma first_to_protected {K : Partial G ends bound} (E : ExtremalOwners L0 i)
    (hK : ModuloRelated i E.protectedSet E.second K) : ModuloRelated i {E.firstVertex} E.first K :=
  E.secondRelated.trans (hK.mono (by simp [protectedSet]))

lemma first_disjoint_region (E : ExtremalOwners L0 i) (hL : L0.IsOptimal i)
    (hsmall : (L0.side i false).card ≤ (L0.side i true).card) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    Disjoint (E.first.treacherousNeighbors i E.firstVertex) E.region := by
  apply Finset.disjoint_left.mpr
  intro u hu huR
  have htr1 := mem_treacherousNeighbors.mp hu
  have htr2 := E.secondRelated.treacherous (E.first_optimal hL hbound hinj horder hdegree)
    (E.first_small hsmall hbound hinj horder hdegree) hbound hinj horder hdegree htr1
  exact htr2.not_in_restricted_closure (E.second_optimal hL hbound hinj horder hdegree)
    (E.second_small hsmall hbound hinj horder hdegree) hbound hinj horder hdegree
    (by simp [protectedSet]) huR

lemma second_disjoint_region (E : ExtremalOwners L0 i) (hL : L0.IsOptimal i)
    (hsmall : (L0.side i false).card ≤ (L0.side i true).card) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    Disjoint (E.second.treacherousNeighbors i E.secondVertex) E.region := by
  apply Finset.disjoint_left.mpr
  intro u hu huR
  exact (mem_treacherousNeighbors.mp hu).not_in_restricted_closure
    (E.second_optimal hL hbound hinj horder hdegree)
    (E.second_small hsmall hbound hinj horder hdegree) hbound hinj horder hdegree
    (by simp [protectedSet]) huR

/-- The first inequality xi_1≥xi_2 in source Claim4.19. -/
lemma first_xi_ge_second (E : ExtremalOwners L0 i) (hL : L0.IsOptimal i)
    (hsmall : (L0.side i false).card ≤ (L0.side i true).card) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    (E.second.treacherousNeighbors i E.secondVertex \ E.region).card ≤
      (E.first.treacherousNeighbors i E.firstVertex \ E.region).card := by
  rw [Finset.sdiff_eq_self_iff_disjoint.mpr (E.first_disjoint_region hL hsmall hbound hinj horder hdegree),
    Finset.sdiff_eq_self_iff_disjoint.mpr (E.second_disjoint_region hL hsmall hbound hinj horder hdegree)]
  exact E.firstMax E.second E.secondVertex E.second_related (Finset.mem_sdiff.mp E.secondSide).1

/-- The second inequality xi_2≥xi_3 in source Claim4.19, for every actual
third vertex and linkage eligible for the minimum-degree choice. -/
lemma second_xi_ge_third {K : Partial G ends bound} {v : V} (E : ExtremalOwners L0 i)
    (hL : L0.IsOptimal i) (hsmall : (L0.side i false).card ≤ (L0.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (hK : ModuloRelated i E.protectedSet E.second K) (hv : v ∈ K.side i true \ E.protectedSet) :
    (K.treacherousNeighbors i v \ E.region).card ≤
      (E.second.treacherousNeighbors i E.secondVertex \ E.region).card := by
  rw [Finset.sdiff_eq_self_iff_disjoint.mpr (E.second_disjoint_region hL hsmall hbound hinj horder hdegree)]
  apply (Finset.card_le_card Finset.sdiff_subset).trans
  apply E.secondMax K v (E.first_to_protected hK)
  obtain ⟨hvT, hvA⟩ := Finset.mem_sdiff.mp hv
  exact Finset.mem_sdiff.mpr ⟨hvT, fun h => hvA (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial.ExtremalOwners
