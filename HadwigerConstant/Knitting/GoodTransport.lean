import HadwigerConstant.Knitting.Families
import HadwigerConstant.Knitting.PathTransport

/-!
# Goodness transported into a universal piece

This is the partition/admissibility part of Section4's transport observation.
The destination groups have exactly the same sizes as the original groups.
The connected-set construction is supplied by `transport_realisation`.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

/-- View one partition part as a finite set of the terminal subtype. -/
def partitionRoots (P : Finpartition S) (p : P.parts) : Finset S :=
  p.val.subtype (fun x => x ∈ S)

@[simp] lemma mem_partitionRoots (P : Finpartition S) (p : P.parts) (x : S) :
    x ∈ partitionRoots P p ↔ x.val ∈ p.val := by simp [partitionRoots]

lemma image_partitionRoots (P : Finpartition S) (p : P.parts) :
    (partitionRoots P p).image Subtype.val = p.val := by
  ext x
  simp only [Finset.mem_image, mem_partitionRoots]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    exact ⟨⟨x, P.subset p.property hx⟩, hx, rfl⟩

@[simp] lemma card_partitionRoots (P : Finpartition S) (p : P.parts) :
    (partitionRoots P p).card = p.val.card := by
  rw [← image_partitionRoots P p, Finset.card_image_of_injective _ Subtype.val_injective]

lemma partitionRoots_nonempty (P : Finpartition S) (p : P.parts) :
    (partitionRoots P p).Nonempty := by
  apply Finset.card_pos.mp
  rw [card_partitionRoots]
  exact Finset.card_pos.mpr (P.nonempty_of_mem_parts p.property)

lemma partitionRoots_disjoint (P : Finpartition S) :
    Pairwise fun p q => Disjoint (partitionRoots P p) (partitionRoots P q) := by
  intro p q hpq
  apply Finset.disjoint_left.mpr
  intro x hx hy
  apply Finset.disjoint_left.mp (P.disjoint p.property q.property (fun h => hpq (Subtype.ext h)))
    ((mem_partitionRoots P p x).mp hx) ((mem_partitionRoots P q x).mp hy)

lemma sum_partitionRoots_card (P : Finpartition S) :
    (∑ p : P.parts, (partitionRoots P p).card) = S.card := by
  simp_rw [card_partitionRoots]
  simpa only [Finset.sum_coe_sort] using P.sum_card_parts

lemma partitionRoots_admissible (P : Finpartition S) {a s : ℕ} (hP : Admissible P a s) :
    AdmissibleFamily (partitionRoots P) a s := by
  constructor
  · intro p
    rw [card_partitionRoots]
    exact hP.1 p.val p.property
  · simp_rw [card_partitionRoots]
    rw [Finset.univ_eq_attach]
    rw [Finset.filter_attach (fun p : Finset V => 2 ≤ p.card) P.parts]
    simpa using hP.2

/-- Universality of the destination piece and a full terminal-to-piece path system
suffice for goodness of the original terminal set. -/
theorem goodWithin_of_paths_to_universal_piece [Fintype V] {K : Set V} {m a s : ℕ}
    (hK : Universal (G.induce K) m a s) (hS : S.card ≤ m)
    (path : S → GraphPath G) (hstart : ∀ x, (path x).start = x.val)
    (hfinish : ∀ x, (path x).finish ∈ K)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices) :
    GoodWithin G (K ∪ {v | ∃ x : S, v ∈ (path x).vertices}) S a s := by
  intro P hP
  let ends := transportedGroups (partitionRoots P) path hfinish
  have hcard (p : P.parts) : (ends p).card = (partitionRoots P p).card :=
    transportedGroups_card (partitionRoots P) path hfinish hdisjoint p
  have hnonempty (p : P.parts) : (ends p).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Finset.card_pos.mpr (partitionRoots_nonempty P p)
  have hends_disjoint : Pairwise fun p q => Disjoint (ends p) (ends q) := by
    intro p q hpq
    apply Finset.disjoint_left.mpr
    intro z hzp hzq
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hzp
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hzq
    have hxy : x = y := by
      by_contra hne
      have heq : (path x).finish = (path y).finish :=
        congrArg Subtype.val (hxeq.trans hyeq.symm)
      apply Set.disjoint_left.mp (hdisjoint hne) (path x).finish_mem
      rw [heq]
      exact (path y).finish_mem
    subst y
    exact Finset.disjoint_left.mp (partitionRoots_disjoint P hpq) hx hy
  have hadmissible : AdmissibleFamily ends a s := by
    have h := partitionRoots_admissible P hP
    simpa only [AdmissibleFamily, hcard] using h
  have hcount : (∑ p : P.parts, (ends p).card) ≤ m := by
    simp_rw [hcard]
    rw [sum_partitionRoots_card]
    exact hS
  obtain ⟨R⟩ := hK.realises_family ends hnonempty hends_disjoint hadmissible hcount
  have h := transport_realisation_contained (partitionRoots P) path hstart hfinish hstrict hdisjoint R
  simpa only [image_partitionRoots] using h

/-- Forgetting containment gives the goodness transport used earlier. -/
theorem good_of_paths_to_universal_piece [Fintype V] {K : Set V} {m a s : ℕ}
    (hK : Universal (G.induce K) m a s) (hS : S.card ≤ m)
    (path : S → GraphPath G) (hstart : ∀ x, (path x).start = x.val)
    (hfinish : ∀ x, (path x).finish ∈ K)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices) :
    Good G S a s :=
  (goodWithin_of_paths_to_universal_piece hK hS path hstart hfinish hstrict hdisjoint).good

end HadwigerConstant.Knitting
