import HadwigerConstant.Knitting.GoodTransport
import HadwigerConstant.Knitting.InducedRestriction

/-!
# Goodness transported within a specified far side

The equal-order rigid-separation case in Section4 transports a partition
of a smaller cut Z into the old separator X, adds unused X vertices as
singletons, and keeps every resulting branch beyond the reachable side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {S X : Finset V}

/-- The contained version of partition transport into a good side.
Only the endpoints need to lie in X. Goodness fills unused X terminals
with singleton parts, exactly as in the rigid-separation proof. -/
theorem goodWithin_of_paths_to_good_piece {K L : Set V} {a s : ℕ} (hs : 1 ≤ s)
    (hK : GoodWithin G K X a s)
    (path : S → GraphPath G) (hstart : ∀ x, (path x).start = x.val)
    (hfinish : ∀ x, (path x).finish ∈ K) (hfinishX : ∀ x, (path x).finish ∈ X)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices)
    (hKL : K ⊆ L) (hpaths : ∀ x, (path x).vertices ⊆ L) :
    GoodWithin G L S a s := by
  intro P hP
  let ends := transportedGroups (partitionRoots P) path hfinish
  have hcard (p : P.parts) : (ends p).card = (partitionRoots P p).card :=
    transportedGroups_card (partitionRoots P) path hfinish hdisjoint p
  have hne (p : P.parts) : (ends p).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Finset.card_pos.mpr (partitionRoots_nonempty P p)
  have hd : Pairwise fun p q => Disjoint (ends p) (ends q) := by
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
  have ha : AdmissibleFamily ends a s := by
    have h := partitionRoots_admissible P hP
    simpa only [AdmissibleFamily, hcard] using h
  have hsub (p : P.parts) : ends p ⊆ X.subtype (fun v => v ∈ K) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_subtype.mpr (hfinishX x)
  obtain ⟨D⟩ := (good_induced_of_goodWithin hs hK).within_univ.realises_family
    hs ends hne hd hsub ha
  obtain ⟨R⟩ := transport_realisation_contained (partitionRoots P) path hstart hfinish
    hstrict hdisjoint D.toTerminalRealisation
  have hwithin : ∀ p : P.parts, R.model.branch p ⊆ L := by
    intro p v hv
    rcases R.within p hv with hv | ⟨x, hx⟩
    · exact hKL hv
    · exact hpaths x hx
  have hresult : Nonempty (ContainedRealisation G L
      (fun p : P.parts => (partitionRoots P p).image Subtype.val)) :=
    ⟨{ toTerminalRealisation := R.toTerminalRealisation, within := hwithin }⟩
  simpa only [image_partitionRoots] using hresult

end HadwigerConstant.Knitting
