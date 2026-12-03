import HadwigerConstant.Knitting.PathTransport

/-!
# Path transport with the attachment paths' original indices

Lemma10.5 indexes paths by the original terminals and the new clique
roots. This adapter applies the proved terminal-path transport after
reindexing by the paths' distinct actual starts. It preserves the full
support and the destination branch containment.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths
open scoped Classical
universe u v w
variable {V : Type u} [DecidableEq V] {I : Type v} {X : Type w} [Fintype X]
variable {G : SimpleGraph V} {K : Set V}

/-- The same transport construction on any finite path-index type. -/
theorem transport_indexed_realisation_contained (groups : I → Finset X)
    (path : X → GraphPath G) (hfinish : ∀ x, (path x).finish ∈ K)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices)
    (R : TerminalRealisation (G.induce K)
      (fun i => (groups i).image (fun x => (⟨(path x).finish, hfinish x⟩ : K)))) :
    Nonempty (ContainedRealisation G (K ∪ {v | ∃ x : X, v ∈ (path x).vertices})
      (fun i => (groups i).image (fun x => (path x).start))) := by
  let S : Finset V := Finset.univ.image (fun x => (path x).start)
  let f : X → S := fun x => ⟨(path x).start, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    by_contra hne
    have heq : (path x).start = (path y).start := congrArg Subtype.val h
    exact Set.disjoint_left.mp (hdisjoint hne) (path x).start_mem (heq.symm ▸ (path y).start_mem)
  have hs : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, rfl⟩
  let e : X ≃ S := Equiv.ofBijective f ⟨hi, hs⟩
  let p (x : S) := path (e.symm x)
  let gs (i : I) := (groups i).image e
  have hstart (x : S) : (p x).start = x.val := by
    have h := congrArg Subtype.val (e.apply_symm_apply x)
    exact h
  have hend (x : S) : (p x).finish ∈ K := hfinish _
  have hR : TerminalRealisation (G.induce K) (transportedGroups gs p hend) := by
    have heq : transportedGroups gs p hend =
        (fun i => (groups i).image (fun x => (⟨(path x).finish, hfinish x⟩ : K))) := by
      funext i
      simp only [transportedGroups, gs, Finset.image_image]
      apply Finset.image_congr
      intro x hx
      simp only [p, Function.comp_apply, Equiv.symm_apply_apply]
    exact heq.symm ▸ R
  have hpdisjoint : Pairwise fun x y : S => Disjoint (p x).vertices (p y).vertices := by
    intro x y hxy
    exact hdisjoint (fun h => hxy (e.symm.injective h))
  obtain ⟨Q⟩ := transport_realisation_contained gs p hstart hend
    (fun x v hv hvK => hstrict (e.symm x) v hv hvK) hpdisjoint hR
  have hsource : (fun i => (gs i).image Subtype.val) =
      (fun i => (groups i).image (fun x => (path x).start)) := by
    funext i
    simp only [gs, Finset.image_image]
    rfl
  have hallowed : K ∪ {v | ∃ x : S, v ∈ (p x).vertices} ⊆
      K ∪ {v | ∃ x : X, v ∈ (path x).vertices} := by
    rintro v (hv | ⟨x, hx⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨e.symm x, hx⟩
  let Q' : ContainedRealisation G (K ∪ {v | ∃ x : X, v ∈ (path x).vertices})
      (fun i => (gs i).image Subtype.val) :=
    { toTerminalRealisation := Q.toTerminalRealisation
      within := fun i => (Q.within i).trans hallowed }
  exact hsource ▸ ⟨Q'⟩

end HadwigerConstant.Knitting
