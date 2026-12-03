import HadwigerConstant.Paths.Systems
import HadwigerConstant.Knitting.Definitions

/-!
# Linkedness and prescribed pairs

These definitions and elementary transport lemmas implement the
linkedness input of Lemma `root:junctionstars` (10.4). A linkage has
prescribed pairs of distinct ends and pairwise vertex-disjoint paths.
The standard exact-`j` linkedness convention is used.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u v w
variable {V : Type u} {G : SimpleGraph V}

/-- The prescribed-pair linkage used in Lemma `root:junctionstars`.
The pair ends are indexed by `false` and `true`. -/
structure Linkage {I : Type v} (G : SimpleGraph V) (ends : I → Bool → V) where
  path : I → Paths.GraphPath G
  start_eq : ∀ i, (path i).start = ends i false
  finish_eq : ∀ i, (path i).finish = ends i true
  disjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices

namespace Linkage

/-- Discarding padding paths is the restriction used in the proof of
Lemma `root:junctionstars`. -/
def reindex {I : Type v} {J : Type w} {ends : I → Bool → V}
    (Q : Linkage G ends) (f : J ↪ I) : Linkage G (fun j => ends (f j)) where
  path j := Q.path (f j)
  start_eq j := Q.start_eq (f j)
  finish_eq j := Q.finish_eq (f j)
  disjoint := fun _ _ h => Q.disjoint (fun heq => h (f.injective heq))

/-- Each prescribed pair is realised by its linkage path, which is the
connected-set input used when joining the stars in Lemma10.4. -/
def toTerminalRealisation [DecidableEq V] {I : Type v} {ends : I → Bool → V}
    (Q : Linkage G ends) : Knitting.TerminalRealisation G (fun i => {ends i false, ends i true}) where
  model :=
    { branch i := (Q.path i).vertices
      connected i := (Q.path i).connected_vertices
      disjoint := Q.disjoint
      adjacent := by intro i j h; exact h.elim }
  contains := by
    intro i x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [← Q.start_eq]
      exact (Q.path i).start_mem
    · rw [← Q.finish_eq]
      exact (Q.path i).finish_mem

end Linkage

/-- Standard `j`-linkedness in Lemma `root:junctionstars`: every choice
of `j` pairs with `2j` distinct ends has a vertex-disjoint linkage. -/
def Linked [Fintype V] (G : SimpleGraph V) (j : ℕ) : Prop :=
  2 * j ≤ Fintype.card V ∧
    ∀ ends : Fin j → Bool → V, Function.Injective (Function.uncurry ends) →
      Nonempty (Linkage G ends)

/-- Reindex exact-`j` linkedness by any finite pair index type of
cardinality `j`, as used for the padded pair family in Lemma10.4. -/
theorem Linked.linkage_of_card_eq [Fintype V] {j : ℕ} (h : Linked G j)
    {I : Type v} [Fintype I] (hcard : Fintype.card I = j)
    (ends : I → Bool → V) (hinj : Function.Injective (Function.uncurry ends)) :
    Nonempty (Linkage G ends) := by
  classical
  let e : I ≃ Fin j := Fintype.equivOfCardEq (by simpa using hcard)
  let newEnds : Fin j → Bool → V := fun i => ends (e.symm i)
  have hnew : Function.Injective (Function.uncurry newEnds) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ heq
    have heq' : ends (e.symm a) b = ends (e.symm c) d := heq
    have h' := @hinj (e.symm a, b) (e.symm c, d) heq'
    exact Prod.ext (e.symm.injective (congrArg (fun z : I × Bool => z.1) h'))
      (congrArg (fun z : I × Bool => z.2) h')
  obtain ⟨Q⟩ := h.2 newEnds hnew
  exact ⟨
    { path i := Q.path (e i)
      start_eq i := by simpa [newEnds] using Q.start_eq (e i)
      finish_eq i := by simpa [newEnds] using Q.finish_eq (e i)
      disjoint := fun _ _ hne => Q.disjoint (fun heq => hne (e.injective heq)) }⟩

/-- The minimum-degree hypothesis of Lemma10.4 supplies enough vertices
for padding. Using mathlib's actual minimum degree prevents a vacuous
degree assumption on the null graph. -/
theorem card_gt_twice_of_minDegree [Fintype V] [DecidableRel G.Adj]
    (j : ℕ) (hj : 1 ≤ j) (hdegree : 2 * j ≤ G.minDegree) : 2 * j < Fintype.card V := by
  have hn : Nonempty V := by
    cases isEmpty_or_nonempty V with
    | inl h =>
        have hzero : G.minDegree = 0 := G.minDegree_of_subsingleton
        omega
    | inr h => exact h
  letI := hn
  exact hdegree.trans_lt G.minDegree_lt_card

/-- Pad a smaller family of pairs with arbitrary pairs of distinct
unused vertices, apply exact-`j` linkedness, and discard the padding
paths. This is precisely the padding step in Lemma `root:junctionstars`. -/
theorem Linked.linkage_of_card_le [Fintype V] [DecidableEq V] {j : ℕ} (h : Linked G j)
    {I : Type v} [Fintype I] (hcard : Fintype.card I ≤ j)
    (ends : I → Bool → V) (hinj : Function.Injective (Function.uncurry ends)) :
    Nonempty (Linkage G ends) := by
  classical
  let old : Finset V := Finset.univ.image (Function.uncurry ends)
  have hold : old.card = 2 * Fintype.card I := by
    rw [Finset.card_image_of_injective _ hinj]
    simp [Nat.mul_comm]
  let extra := j - Fintype.card I
  have hspace : Fintype.card (Fin extra × Bool) ≤ (Finset.univ \ old).card := by
    have hsize := Finset.card_le_card_sdiff_add_card (s := Finset.univ) (t := old)
    have horder := h.1
    rw [Finset.card_univ, hold] at hsize
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    dsimp [extra]
    omega
  obtain ⟨pad⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_coe] using hspace :
      Fintype.card (Fin extra × Bool) ≤ Fintype.card ↥(Finset.univ \ old))
  let padded : (I ⊕ Fin extra) → Bool → V := fun i b =>
    Sum.elim (fun a => ends a b) (fun a => (pad (a, b)).val) i
  have hnew : Function.Injective (Function.uncurry padded) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ heq
    cases a with
    | inl a =>
        cases c with
        | inl c =>
            have heq' : ends a b = ends c d := heq
            have hp := @hinj (a, b) (c, d) heq'
            exact congrArg (fun z : I × Bool => ((Sum.inl z.1 : I ⊕ Fin extra), z.2)) hp
        | inr c =>
            have hnot := (Finset.mem_sdiff.mp (pad (c, d)).property).2
            have hmem : ends a b ∈ old :=
              Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
            have heq' : ends a b = (pad (c, d)).val := heq
            exact (hnot (heq' ▸ hmem)).elim
    | inr a =>
        cases c with
        | inl c =>
            have hnot := (Finset.mem_sdiff.mp (pad (a, b)).property).2
            have hmem : ends c d ∈ old :=
              Finset.mem_image.mpr ⟨(c, d), Finset.mem_univ _, rfl⟩
            have heq' : (pad (a, b)).val = ends c d := heq
            exact (hnot (heq'.symm ▸ hmem)).elim
        | inr c =>
            have heq' : pad (a, b) = pad (c, d) := Subtype.ext heq
            have hp := pad.injective heq'
            exact congrArg (fun z : Fin extra × Bool => ((Sum.inr z.1 : I ⊕ Fin extra), z.2)) hp
  have htotal : Fintype.card (I ⊕ Fin extra) = j := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    dsimp [extra]
    omega
  obtain ⟨Q⟩ := h.linkage_of_card_eq htotal padded hnew
  exact ⟨Q.reindex ⟨Sum.inl, Sum.inl_injective⟩⟩

/-- Lower linkedness follows by the same explicit padding of pairs,
with the graph-order requirement preserved. -/
theorem Linked.mono [Fintype V] [DecidableEq V] {j k : ℕ} (h : Linked G j) (hkj : k ≤ j) :
    Linked G k := by
  refine ⟨(Nat.mul_le_mul_left 2 hkj).trans h.1, ?_⟩
  intro ends hinj
  exact h.linkage_of_card_le (by simpa using hkj) ends hinj

end HadwigerConstant.Graph
