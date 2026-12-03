import HadwigerConstant.Graph.MinorDegrees
import HadwigerConstant.Graph.ConnectedUnions

/-!
# Actual original and contracted vertices in the weighted extraction process

A current vertex is either an unchanged original vertex or a connected
block of original vertices that has already been contracted. All blocks
are disjoint from each other and from the surviving original set. The
current graph records exactly the original edges between these branches.
Deleting an original or contracting a nonempty original block strictly
decreases the number of original vertices, including singleton blocks.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

structure State (G : SimpleGraph V) where
  originals : Finset V
  blocks : Finset (Finset V)
  connected : ∀ A ∈ blocks, (G.induce (A : Set V)).Connected
  disjoint : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B
  avoids : ∀ A ∈ blocks, Disjoint A originals

namespace State
variable (S : State G)

abbrev Vertex := S.blocks ⊕ S.originals

noncomputable def branch (x : S.Vertex) : Finset V := match x with
  | Sum.inl A => A.val
  | Sum.inr v => {v.val}

omit [Fintype V] in
lemma branch_disjoint : Pairwise fun x y : S.Vertex => Disjoint (S.branch x) (S.branch y) := by
  intro x y hxy
  cases x with
  | inl A =>
    cases y with
    | inl B => exact S.disjoint A.val A.property B.val B.property (fun h => hxy (congrArg Sum.inl (Subtype.ext h)))
    | inr v =>
      apply Finset.disjoint_left.mpr
      intro a ha hv
      have hav := Finset.mem_singleton.mp hv
      exact Finset.disjoint_left.mp (S.avoids A.val A.property) ha (hav ▸ v.property)
  | inr v =>
    cases y with
    | inl A =>
      apply Finset.disjoint_left.mpr
      intro a hv ha
      have hav := Finset.mem_singleton.mp hv
      exact Finset.disjoint_left.mp (S.avoids A.val A.property) ha (hav ▸ v.property)
    | inr w =>
      apply Finset.disjoint_left.mpr
      intro a hv hw
      apply hxy
      congr 1
      apply Subtype.ext
      exact (Finset.mem_singleton.mp hv).symm.trans (Finset.mem_singleton.mp hw)

noncomputable def graph : SimpleGraph S.Vertex where
  Adj x y := x ≠ y ∧ ∃ v ∈ S.branch x, ∃ w ∈ S.branch y, G.Adj v w
  symm := ⟨by
    rintro x y ⟨hne, v, hv, w, hw, hvw⟩
    exact ⟨hne.symm, w, hw, v, hv, hvw.symm⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

noncomputable def model : MinorModel G S.graph where
  branch x := (S.branch x : Set V)
  connected x := by
    cases x with
    | inl A => exact S.connected A.val A.property
    | inr v =>
      have heq : (S.branch (Sum.inr v) : Set V) = {v.val} := by ext x; simp [branch]
      rw [heq]
      exact (singletonCliqueModel G v.val).connected 0
  disjoint := by
    intro x y hxy
    exact Set.disjoint_left.mpr (fun _ hx hy => Finset.disjoint_left.mp (S.branch_disjoint hxy) hx hy)
  adjacent x y hxy := hxy.2

omit [Fintype V] in
lemma original_adj (v w : S.originals) : S.graph.Adj (Sum.inr v) (Sum.inr w) ↔ G.Adj v.val w.val := by
  constructor
  · rintro ⟨_, a, ha, b, hb, hab⟩
    have hav := Finset.mem_singleton.mp ha
    have hbw := Finset.mem_singleton.mp hb
    simpa only [hav, hbw] using hab
  · intro hvw
    refine ⟨?_, v.val, Finset.mem_singleton_self _, w.val, Finset.mem_singleton_self _, hvw⟩
    intro h
    have hval : v.val = w.val := congrArg Subtype.val (Sum.inr.inj h)
    exact hvw.ne hval

lemma original_degree_le (v : S.originals) : S.graph.degree (Sum.inr v) ≤ G.degree v.val := by
  apply S.model.degree_le_of_singleton_branch
  ext x
  simp [model, branch]

omit [Fintype V] in
lemma noCliqueMinor {t : ℕ} (hno : ¬ HasCliqueMinor G t) : ¬ HasCliqueMinor S.graph t :=
  fun h => hno (S.model.hasCliqueMinor h)

noncomputable def initial (G : SimpleGraph V) : State G where
  originals := Finset.univ
  blocks := ∅
  connected := by intro A h; exact (Finset.notMem_empty _ h).elim
  disjoint := by intro A h; exact (Finset.notMem_empty _ h).elim
  avoids := by intro A h; exact (Finset.notMem_empty _ h).elim

noncomputable def deleteOriginal (v : S.originals) : State G where
  originals := S.originals.erase v.val
  blocks := S.blocks
  connected := S.connected
  disjoint := S.disjoint
  avoids := fun A hA => (S.avoids A hA).mono (Finset.Subset.refl _) (Finset.erase_subset _ _)

omit [Fintype V] in
lemma deleteOriginal_measure (v : S.originals) : (S.deleteOriginal v).originals.card < S.originals.card := by
  have h := Finset.card_erase_add_one v.property
  change (S.originals.erase v.val).card < S.originals.card
  omega

omit [Fintype V] in
lemma new_block_not_mem (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals) : A ∉ S.blocks := by
  intro hmem
  obtain ⟨v, hv⟩ := hA
  exact Finset.disjoint_left.mp (S.avoids A hmem) hv (hAO hv)

noncomputable def contractOriginals (A : Finset V) (hAO : A ⊆ S.originals)
    (hAconn : (G.induce (A : Set V)).Connected) : State G where
  originals := S.originals \ A
  blocks := insert A S.blocks
  connected := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hAconn
    · exact S.connected B hB
  disjoint := by
    intro B hB C hC hne
    rcases Finset.mem_insert.mp hB with hBA | hB
    · subst B
      rcases Finset.mem_insert.mp hC with hCA | hC
      · exact (hne hCA.symm).elim
      · exact (S.avoids C hC).symm.mono hAO (Finset.Subset.refl _)
    · rcases Finset.mem_insert.mp hC with hCA | hC
      · subst C
        exact (S.avoids B hB).mono (Finset.Subset.refl _) hAO
      · exact S.disjoint B hB C hC hne
  avoids := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact Finset.sdiff_disjoint.symm
    · exact (S.avoids B hB).mono (Finset.Subset.refl _) Finset.sdiff_subset

omit [Fintype V] in
lemma contractOriginals_measure (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals)
    (hAconn : (G.induce (A : Set V)).Connected) :
    (S.contractOriginals A hAO hAconn).originals.card < S.originals.card := by
  have h := Finset.card_sdiff_add_card_eq_card hAO
  have hp := Finset.card_pos.mpr hA
  change (S.originals \ A).card < S.originals.card
  omega

omit [Fintype V] in
lemma contractOriginals_blocks (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals)
    (hAconn : (G.induce (A : Set V)).Connected) :
    (S.contractOriginals A hAO hAconn).blocks.card = S.blocks.card + 1 := by
  exact Finset.card_insert_of_notMem (S.new_block_not_mem A hA hAO)

end State
end HadwigerConstant.Districts.Weighted
