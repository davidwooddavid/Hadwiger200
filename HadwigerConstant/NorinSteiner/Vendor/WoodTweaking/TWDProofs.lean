import HadwigerConstant.NorinSteiner.Vendor.WoodTweaking.TWDDefs
import Mathlib.Tactic

/-!
# Proofs of the two remaining steps `NoRigidHolds` and `ExtremalHolds`

Generic copies (massed constant `r : ℕ` in place of `8 * k`) of Norin–Steiner's
proofs in `HadwigerLean/Graph/Linkedness/{MinimalCounterexample,RigidNoRigid,
Core,CoreTightDichotomy}.lean`.  Declarations carry the suffix `R`.
-/

namespace HadwigerConstant
namespace TWD

open HadwigerLean HadwigerLean.Linkedness

universe u

/-! ## Step N: no rigid separation (TW Claims 2.1–2.2, NS D.1) -/

section NoRigid

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- N1: generic copy of NS `rootedLinked_induced_shore_of_smaller_order`. -/
theorem rootedLinked_induced_shore_of_smaller_orderR
    (G : SimpleGraph V) (r k : ℕ) (S : VertexSeparation G)
    (horder : Nat.card S.right < Fintype.card V)
    (hsep : Nat.card S.separator ≤ 2 * k)
    (hm : MassedPair (G.induce S.right)
      {u : S.right | (u : V) ∈ S.left} (r : ℝ))
    (hsmall : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) (Y : Finset W),
      Fintype.card W < Fintype.card V →
      Y.card ≤ 2 * k →
      MassedPair H (Y : Set W) (r : ℝ) →
      RootedLinked H Y) :
    RootedLinked (G.induce S.right) (separationBoundaryFinset S) := by
  classical
  apply hsmall (G.induce S.right) (separationBoundaryFinset S)
  · simpa only [Nat.card_eq_fintype_card] using horder
  · rw [separationBoundaryFinset_card_eq]
    exact hsep
  · simpa [separationBoundaryFinset] using hm

/-- N2: generic copy of NS `rootedLinked_of_lower_rigid_of_smaller_order`. -/
theorem rootedLinked_of_lower_rigid_of_smaller_orderR
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r k : ℕ) (hXupper : X.card ≤ 2 * k)
    (hm : MassedPair G (X : Set V) (r : ℝ))
    (hsmall : ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) (Y : Finset W),
      Fintype.card W < Fintype.card V →
      Y.card ≤ 2 * k →
      MassedPair H (Y : Set W) (r : ℝ) →
      RootedLinked H Y)
    (hex : ∃ S : VertexSeparation G,
      (X : Set V) ⊆ S.left ∧ S.strictRight.Nonempty ∧
      Nat.card S.separator < X.card ∧
      RootedLinked (G.induce S.right) (separationBoundaryFinset S)) :
    RootedLinked G X := by
  classical
  apply rootedLinked_of_lower_rigid_and_smaller_massed
    G X (r : ℝ) hm ?_ ?_ ?_ hex
  · intro S _ hnear hmS
    exact hsmall (torsoGraph G S) (torsoRootFinset S X)
      (by simpa only [Nat.card_eq_fintype_card] using hnear)
      ((torsoRootFinset_card_le S X).trans hXupper) hmS
  · intro S _ hnear T horder hsep hmT
    have hrootcard := torsoRootFinset_card_le S X
    have hsmallNear : ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (H : SimpleGraph W) (Y : Finset W),
        Fintype.card W < Fintype.card S.left →
        Y.card ≤ 2 * k →
        MassedPair H (Y : Set W) (r : ℝ) →
        RootedLinked H Y := by
      intro W _ _ H Y hW hY hmY
      have hn : Fintype.card S.left < Fintype.card V := by
        simpa only [Nat.card_eq_fintype_card] using hnear
      exact hsmall H Y (lt_trans hW hn) hY hmY
    exact rootedLinked_induced_shore_of_smaller_orderR
      (torsoGraph G S) r k T horder (by omega) hmT hsmallNear
  · intro S _ T hBoundary hfar hT
    exact rootedLinked_glueTorsoFar S T hBoundary hfar hT

/-- N3 (core): generic copy of NS `noRigid_of_smaller_order_and_glue`, with the
fan glue instantiated (as in NS `noRigid_of_smaller_order`). -/
theorem noRigid_of_smaller_orderR
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r k : ℕ)
    (hXupper : X.card ≤ 2 * k)
    (hm : MassedPair G (X : Set V) (r : ℝ))
    (hbad : ¬ RootedLinked G X)
    (hsmall : SmallerOrderMassedLinkedR.{u} r k V) :
    NoRigidSeparation G (X : Set V) := by
  classical
  intro S hroot hfar hsep hlinkedS
  have hXcard : Nat.card (X : Set V) = X.card := by simp
  by_cases hlt : Nat.card S.separator < X.card
  · exact hbad (rootedLinked_of_lower_rigid_of_smaller_orderR
      G X r k hXupper hm hsmall ⟨S, hroot, hfar, hlt, hlinkedS⟩)
  have hSorder : S.separatorFinset.card = X.card := by
    have hSC : S.separatorFinset.card = Nat.card S.separator := by
      simp [VertexSeparation.separatorFinset]
    rw [hSC]
    omega
  letI : Fintype S.left := Fintype.ofFinite S.left
  obtain ⟨n, P, L, _, hstarts, hfinish⟩ |
      ⟨n, T, C, F, hTcard, hnlt, hrootT, hBoundary, hCstart, hCfinish,
        hFright, hFfirst⟩ :=
    rigid_full_fan_or_saturated_cut G S X hroot hSorder
  · exact hbad (rootedLinked_of_rigid_full_near_fan
      G S X hroot P L hstarts hfinish hlinkedS)
  · let Q := S.glueLeft T hBoundary
    have hrootQ : (X : Set V) ⊆ Q.left := by
      intro x hx
      change ∃ hxS : x ∈ S.left, (⟨x, hxS⟩ : S.left) ∈ T.left
      exact ⟨hroot hx, hrootT ((mem_torsoRootFinset S X _).mpr hx)⟩
    have hfarQ : Q.strictRight.Nonempty := by
      obtain ⟨x, hx⟩ := hfar
      exact ⟨x, S.strictRight_glueLeft T hBoundary hx⟩
    have hsepQ : Nat.card Q.separator < X.card := by
      have hQC : Nat.card Q.separator = Q.separatorFinset.card := by
        simp [VertexSeparation.separatorFinset]
      rw [hQC, S.glueLeft_separatorFinset_card T hBoundary, hTcard]
      exact hnlt
    have hlinkedQ : RootedLinked (G.induce Q.right)
        (separationBoundaryFinset Q) :=
      rootedLinked_glueLeft_of_saturated_fan
        S T hBoundary C F hCstart hCfinish hFright hFfirst hlinkedS
    exact hbad (rootedLinked_of_lower_rigid_of_smaller_orderR
      G X r k hXupper hm hsmall ⟨Q, hrootQ, hfarQ, hsepQ, hlinkedQ⟩)

end NoRigid

/-- **Step N**: the no-rigid step holds for every massed constant. -/
theorem noRigidHolds : NoRigidHolds.{u} := by
  intro r k W _ _ H Y hY hmY hbad hsmall
  classical
  exact noRigid_of_smaller_orderR H Y r k hY hmY hbad hsmall

/-! ## Step E: the extremal argument (TW Claims 2.3–2.4, end of Thm 1.4, Thm 1.1) -/

section Extremal

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- E1: generic copy of NS `root_outdegree_ge_six_k`: every root has at least
`r + 1 - 2k ≥ 2` neighbours outside the roots. -/
theorem root_outdegree_ge_twoR (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r k : ℕ) (hrk : 2 * k < r)
    (hX : X.card ≤ 2 * k)
    (hm : MassedPair G (X : Set V) (r : ℝ))
    (hcommon : ∀ x v : V, x ∈ X → v ∉ X → G.Adj x v →
      r - 1 ≤ (G.neighborFinset x ∩ G.neighborFinset v).card)
    (x : V) (hx : x ∈ X) :
    2 ≤ (G.neighborFinset x \ X).card := by
  obtain ⟨v, hv, hadj⟩ := root_has_outside_neighbor G X _ hm x hx
  have hbase := root_outdegree_of_common_neighbors G X x v r
    (by omega) hx hv hadj (hcommon x v hx hv hadj)
  omega

/-- E2: generic copy of NS `exists_small_dense_core_of_tight`. -/
theorem exists_small_dense_core_of_tightR
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (r k : ℕ)
    (hrk : 2 * k < r) (hXlower : 2 ≤ X.card) (hXupper : X.card ≤ 2 * k)
    (hm : MassedPair G (X : Set V) (r : ℝ))
    (htight : edgeIncidenceSetCount G (X : Set V)ᶜ = r * (Xᶜ).card + 1)
    (hneighbor : ∀ v ∉ X, ∃ u, G.Adj v u)
    (hcommon : ∀ u v, (u ∉ X ∨ v ∉ X) → G.Adj u v →
      r - 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    ∃ v ∈ Xᶜ,
      let S : Set V := {w | w = v ∨ G.Adj v w}
      Fintype.card S ≤ 2 * r ∧
        ∀ u : S, r ≤ (G.induce S).degree u := by
  have hroot : ∀ x ∈ X, 2 ≤ (G.neighborFinset x \ X).card := by
    intro x hx
    exact root_outdegree_ge_twoR G X r k hrk hXupper hm
      (fun a b ha hb hab => hcommon a b (Or.inr hb) hab) x hx
  obtain ⟨v, hv, hvlow⟩ :=
    exists_outside_degree_lt_twice_of_tight G X r hXlower htight hroot
  have hvnot : v ∉ X := Finset.mem_compl.mp hv
  have hvhigh : r ≤ G.degree v :=
    outside_degree_ge_of_common_neighbors G X r (by omega) hneighbor
      (fun a b ha hab => hcommon a b (Or.inl ha) hab) v hvnot
  exact ⟨v, hv, closedNeighborhood_small_dense_core G v r hvhigh hvlow
      (fun u hadj => hcommon v u (Or.inl hvnot) hadj)⟩

/-- E2': generic copy of NS `exists_small_dense_core_of_tight_right`. -/
theorem exists_small_dense_core_of_tight_rightR
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (r k : ℕ)
    (hrk : 2 * k < r) (hXlower : 2 ≤ X.card) (hXupper : X.card ≤ 2 * k)
    (hm : MassedPair G (X : Set V) (r : ℝ))
    (htight : edgeIncidenceSetCount G (X : Set V)ᶜ = r * (Xᶜ).card + 1)
    (hneighbor : ∀ v ∉ X, ∃ u, G.Adj v u)
    (hcommon : ∀ u v, v ∉ X → G.Adj u v →
      r - 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    ∃ v ∈ Xᶜ,
      let S : Set V := {w | w = v ∨ G.Adj v w}
      Fintype.card S ≤ 2 * r ∧
        ∀ u : S, r ≤ (G.induce S).degree u := by
  apply exists_small_dense_core_of_tightR G X r k hrk hXlower hXupper hm
    htight hneighbor
  intro u v hout hadj
  rcases hout with hu | hv
  · have h := hcommon v u hu hadj.symm
    simpa only [Finset.inter_comm] using h
  · exact hcommon u v hv hadj

/-- E3: generic copy of NS `rootedLinked_or_rigid_of_edge_tight`, using the core
step (`exists_ambient_rooted_core`) in place of NS's Theorem 1.5 core. -/
theorem rootedLinked_or_rigid_of_edge_tightR
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r k : ℕ) (hk : 0 < k) (hrk : 2 * k < r)
    (hcore : CoreStep.{u} r k)
    (hXlower : 2 ≤ X.card) (hXupper : X.card ≤ 2 * k)
    (hm : MassedPair G (X : Set V) (r : ℝ))
    (htight : edgeIncidenceSetCount G (X : Set V)ᶜ = r * (Xᶜ).card + 1)
    (hneighbor : ∀ v ∉ X, ∃ u, G.Adj v u)
    (hcommon : ∀ u v, v ∉ X → G.Adj u v →
      r - 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card) :
    RootedLinked G X ∨
      ∃ S : VertexSeparation G,
        (X : Set V) ⊆ S.left ∧ S.strictRight.Nonempty ∧
        S.separatorFinset.card < X.card ∧
        RootedLinked (G.induce S.right) (separationBoundaryFinset S) := by
  classical
  obtain ⟨v, hv, horder, hdegree⟩ :=
    exists_small_dense_core_of_tight_rightR G X r k hrk hXlower hXupper
      hm htight hneighbor hcommon
  let S : Finset V := Finset.univ.filter (fun w => w = v ∨ G.Adj v w)
  have hSset : (S : Set V) = {w | w = v ∨ G.Adj v w} := by
    ext w
    simp [S]
  have hSnon : S.Nonempty := by
    refine ⟨v, ?_⟩
    simp [S]
  have hScard : S.card ≤ 2 * r := by
    simpa [S] using horder
  have hSdegree : ∀ u : (S : Set V),
      r ≤ (G.induce (S : Set V)).degree u := by
    let e : G.induce (S : Set V) ≃g G.induce {w | w = v ∨ G.Adj v w} := {
      toEquiv := Equiv.setCongr hSset
      map_rel_iff' := by
        intro x y
        rfl
    }
    intro u
    rw [degree_eq_of_iso e u]
    exact hdegree (e u)
  obtain ⟨J, hJnon, hJsub, hJlo, hJrooted⟩ :=
    exists_ambient_rooted_core hk hcore G S hSnon hScard hSdegree
  let e : X ≃ Fin X.card := Fintype.equivFinOfCardEq (by simp)
  let root : Fin X.card → V := fun i => (e.symm i).1
  have hroot : Function.Injective root := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  have hrootImage : Finset.univ.image root = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      rw [← hi]
      exact (e.symm i).property
    · intro hx
      apply Finset.mem_image.mpr
      refine ⟨e ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      simp [root]
  have hJge : X.card ≤ J.card := by omega
  obtain hlinked | ⟨Q, hQroot, hQfar, hQsmall, hQlinked⟩ :=
    rootedLinked_or_rigid_shore_of_rooted_core G root hroot J hJge
      hXupper hJrooted
  · exact Or.inl (hrootImage ▸ hlinked)
  · right
    refine ⟨Q, ?_, hQfar, ?_, hQlinked⟩
    · intro x hx
      have hxR : x ∈ Finset.univ.image root := hrootImage.symm ▸ hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
      exact hQroot i
    · exact hQsmall

/-- E4: generic copy of NS `rootedLinked_of_massed_extremal`. -/
theorem rootedLinked_of_massed_extremalR
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (r k : ℕ) (hk : 0 < k) (hrk : 2 * k < r)
    (hcore : CoreStep.{u} r k)
    (hXupper : X.card ≤ 2 * k)
    (hm : MassedPair G (X : Set V) (r : ℝ))
    (hmissing : ∀ x ∈ X, (X.erase x \ G.neighborFinset x).card ≤ 1)
    (hno : NoRigidSeparation G (X : Set V))
    (hsmall : SmallerOrderMassedLinkedR.{u} r k V)
    (hsame : ∀ H : SimpleGraph V,
      edgeIncidenceSetCount H (X : Set V)ᶜ <
        edgeIncidenceSetCount G (X : Set V)ᶜ →
      MassedPair H (X : Set V) (r : ℝ) →
      RootedLinked H X) :
    RootedLinked G X := by
  classical
  by_contra hbad
  have hXlower : 2 ≤ X.card := root_card_ge_two_of_not_rootedLinked G X hbad
  have houtside : ∃ v : V, v ∉ X := by
    by_contra h
    push Not at h
    have hXu : X = Finset.univ := Finset.eq_univ_of_forall h
    have hg := hm.global
    simp [hXu, edgeIncidenceSetCount, edgeIncidenceSet] at hg
  have hneighbor : ∀ v ∉ X, ∃ u, G.Adj v u := by
    apply outside_has_neighbor_of_linked_vertex_deletions G X
      (r : ℝ) (by positivity) hm hbad
    intro z hz hmZ
    let S : Set V := {v : V | v ≠ z}
    let Y : Finset S := Finset.univ.filter (fun u => (u : V) ∈ X)
    have hYsub : Y.image Subtype.val ⊆ X := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      simpa [Y] using hu
    have hYcard : Y.card ≤ X.card := by
      rw [← Finset.card_image_of_injective Y Subtype.val_injective]
      exact Finset.card_le_card hYsub
    exact hsmall (G.induce S) Y
      (by change Fintype.card {v : V // v ≠ z} < Fintype.card V
          exact vertexDeletion_order_lt z)
      (hYcard.trans hXupper) (by simpa [S, Y] using hmZ)
  have hcommon : ∀ u v, v ∉ X → G.Adj u v →
      r - 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by
    intro a b hb hab
    have hquot : Fintype.card (EdgeContractionVertex a b) <
        Fintype.card V := edgeContraction_order_lt_linkedness G hab
    have hsmallQ : ∀ {W : Type u} [Fintype W] [DecidableEq W]
        (H : SimpleGraph W) (Y : Finset W),
        Fintype.card W < Fintype.card (EdgeContractionVertex a b) →
        Y.card ≤ 2 * k →
        MassedPair H (Y : Set W) (r : ℝ) →
        RootedLinked H Y := by
      intro W _ _ H Y hW hY hmY
      exact hsmall H Y (lt_trans hW hquot) hY hmY
    apply common_neighbors_ge_of_noRigid_minimality hab X hb r
      hm hbad hmissing hno
    · intro S horder hsep hmS
      have hYcard : Nat.card
          (partitionIndex (edgeContractionPartition G hab) '' (X : Set V)) ≤
          X.card := by
        simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using
          Set.ncard_image_le (Set.toFinite (X : Set V))
      exact rootedLinked_induced_shore_of_smaller_orderR
        (edgeContraction G hab) r k S horder (by omega) hmS hsmallQ
    · intro T horder hsep hmT
      exact rootedLinked_induced_shore_of_smaller_orderR
        G r k T horder (by omega) hmT hsmall
    · intro hmH
      let f := partitionIndex (edgeContractionPartition G hab)
      have hYcard : (X.image f).card ≤ 2 * k := by
        exact (Finset.card_image_le).trans hXupper
      have hYset : ((X.image f : Finset (EdgeContractionVertex a b)) :
          Set (EdgeContractionVertex a b)) = f '' (X : Set V) := by
        ext y
        simp [f]
      exact hsmall (edgeContraction G hab) (X.image f) hquot hYcard
        (by simpa [f, hYset] using hmH)
  obtain ⟨v, hv⟩ := houtside
  obtain ⟨w, hvw⟩ := hneighbor v hv
  have hcommonVW : X.card ≤
      (G.neighborFinset w ∩ G.neighborFinset v).card := by
    have hc := hcommon w v hv hvw.symm
    omega
  have htight' := massed_global_edge_tight_of_minimal_bad
    G X r hm hbad w v hvw.symm (Or.inr hv) hcommonVW (by
      intro hmDeleted
      apply hsame (G.deleteEdges {s(w, v)})
      · have hc := edgeIncidenceSetCount_delete_edge_add_one
          G X w v hvw.symm (Or.inr hv)
        omega
      · exact hmDeleted)
  have htight : edgeIncidenceSetCount G (X : Set V)ᶜ =
      r * (Xᶜ).card + 1 := by
    have hcompCard : ((X : Set V)ᶜ).ncard = (Xᶜ).card := by
      change Nat.card {v : V // v ∉ (X : Set V)} = (Xᶜ).card
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_of_finset' (p := {v : V | v ∉ (X : Set V)}) (Xᶜ)
      intro v
      simp
    rwa [hcompCard] at htight'
  obtain hlinked | ⟨S, hroot, hfar, hsep, hfarLinked⟩ :=
    rootedLinked_or_rigid_of_edge_tightR G X r k hk hrk hcore hXlower hXupper
      hm htight hneighbor hcommon
  · exact hbad hlinked
  · have hsep' : Nat.card S.separator ≤ Nat.card (X : Set V) := by
      have hc : Nat.card S.separator = S.separatorFinset.card := by
        simp [VertexSeparation.separatorFinset]
      simpa only [hc, Nat.card_coe_set_eq, Set.ncard_coe_finset] using
        (Nat.le_of_lt hsep)
    exact hno S hroot hfar hsep' hfarLinked

end Extremal

/-- **Step E**: the extremal step holds whenever `2k < r` and the core step is
available at degree `r`. -/
theorem extremalHolds : ExtremalHolds.{u} := by
  intro r k hk hrk hcore V _ _ G _ X hX hm hmissing hno hsmall hsame
  exact rootedLinked_of_massed_extremalR G X r k hk hrk hcore hX hm hmissing
    hno hsmall hsame

end TWD
end HadwigerConstant
