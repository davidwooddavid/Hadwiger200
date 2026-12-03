import HadwigerConstant.Linkage.RestrictedOrder

/-! # The two actual extremal owner choices in Thomas--Wollan -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- An actual maximum exists even though partial linkages are represented
by recorded paths, since their treacherous-neighbour counts are bounded. -/
lemma exists_max_treacherous (i : Fin k) (P : Partial G ends bound → V → Prop)
    (hex : ∃ L v, P L v) :
    ∃ L v, P L v ∧ ∀ K w, P K w → (K.treacherousNeighbors i w).card ≤ (L.treacherousNeighbors i v).card := by
  let Q : ℕ → Prop := fun n => ∃ L v, P L v ∧ (L.treacherousNeighbors i v).card = n
  obtain ⟨L0, v0, h0⟩ := hex
  have hbound (K : Partial G ends bound) (w : V) : (K.treacherousNeighbors i w).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hQ : Q (Nat.findGreatest Q (Fintype.card V)) :=
    Nat.findGreatest_spec (hbound L0 v0) ⟨L0, v0, h0, rfl⟩
  obtain ⟨L, v, hP, heq⟩ := hQ
  refine ⟨L, v, hP, ?_⟩
  intro K w hKw
  by_contra h
  have hlt : Nat.findGreatest Q (Fintype.card V) < (K.treacherousNeighbors i w).card := by omega
  exact Nat.findGreatest_is_greatest hlt (hbound K w) ⟨K, w, hKw, rfl⟩

/-- The exact two nested choices preceding source Claim4.13. -/
structure ExtremalOwners (L0 : Partial G ends bound) (i : Fin k) where
  first : Partial G ends bound
  second : Partial G ends bound
  firstVertex : V
  secondVertex : V
  firstRelated : Related i L0 first
  firstSide : firstVertex ∈ first.side i true
  firstMax : ∀ K w, Related i L0 K → w ∈ K.side i true →
    (K.treacherousNeighbors i w).card ≤ (first.treacherousNeighbors i firstVertex).card
  secondRelated : ModuloRelated i {firstVertex} first second
  secondSide : secondVertex ∈ second.side i true \ {firstVertex}
  secondMax : ∀ K w, ModuloRelated i {firstVertex} first K → w ∈ K.side i true \ {firstVertex} →
    (K.treacherousNeighbors i w).card ≤ (second.treacherousNeighbors i secondVertex).card

theorem exists_extremal_owners (hL : L.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    Nonempty (ExtremalOwners L i) := by
  have hex1 : ∃ K v, Related i L K ∧ v ∈ K.side i true := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hL.side_positive true)
    exact ⟨L, v, Related.refl, hv⟩
  obtain ⟨L1, v1, hP1, hmax1⟩ := exists_max_treacherous i
    (fun K v => Related i L K ∧ v ∈ K.side i true) hex1
  have hL1 : L1.IsOptimal i := hP1.1.optimal hL hbound hinj horder hdegree
  have hT : 2 * k + 3 ≤ (L1.side i true).card :=
    hL1.minimum.side_card_lower hbound hinj horder hdegree i hL1.unresolved true
      (Finset.card_pos.mp (hL1.side_positive true))
  have hcard : ({v1} : Finset V).card < (L1.side i true).card := by simp only [Finset.card_singleton]; omega
  obtain ⟨v2, hv2, hv2Not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hex2 : ∃ K v, ModuloRelated i {v1} L1 K ∧ v ∈ K.side i true \ {v1} :=
    ⟨L1, v2, Relation.ReflTransGen.refl, Finset.mem_sdiff.mpr ⟨hv2, hv2Not⟩⟩
  obtain ⟨L2, v2, hP2, hmax2⟩ := exists_max_treacherous i
    (fun K v => ModuloRelated i {v1} L1 K ∧ v ∈ K.side i true \ {v1}) hex2
  refine ⟨⟨L1, L2, v1, v2, hP1.1, hP1.2, ?_, hP2.1, hP2.2, ?_⟩⟩
  · intro K w hLK hw
    exact hmax1 K w ⟨hLK, hw⟩
  · intro K w hLK hw
    exact hmax2 K w ⟨hLK, hw⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
