import HadwigerConstant.Paths.RelativeCuts
import HadwigerConstant.Paths.DirectedPathExtraction

/-!
# Fixed-source mixed path extraction

The directed assignment produced by the relative cut proof is reindexed
only at its artificial sources. Extraction retains each actual initial
source image. Omitted incoming C arcs and outgoing T arcs then give the
endpoint restrictions of paper `path:relative-augmentation`.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation

open MinCost Menger
open scoped Classical

universe u v
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

section Reindex
variable {I : Type v} [Fintype I] {R : V → V → Prop} {starts : I → Set V} {T : Finset V}

noncomputable def reindexMap (f : Assignment (RelativeAssignment.Allowed R starts T)) :
    (V ⊕ Fin (Fintype.card I)) → (V ⊕ ↥T) :=
  f.map ∘ (Equiv.sumCongr (Equiv.refl V) (Fintype.equivFin I).symm)

omit [Fintype V] in
@[simp] theorem reindex_original (f : Assignment (RelativeAssignment.Allowed R starts T)) (v : V) :
    reindexMap f (.inl v) = f.map (.inl v) := rfl

omit [Fintype V] in
@[simp] theorem reindex_source (f : Assignment (RelativeAssignment.Allowed R starts T)) (i : I) :
    reindexMap f (.inr ((Fintype.equivFin I) i)) = f.map (.inr i) := by simp [reindexMap]

noncomputable def reindexedAssignment (f : Assignment (RelativeAssignment.Allowed R starts T))
    (A : Finset V) (hR : ∀ v w, R v w → G.Adj v w) (hstarts : ∀ i, starts i ⊆ (A : Set V)) :
    Assignment (Hall.Allowed G A T (Fintype.card I)) where
  map := reindexMap f
  injective := f.injective.comp (Equiv.sumCongr (Equiv.refl V) (Fintype.equivFin I).symm).injective
  admissible := by
    intro x
    cases x with
    | inl v =>
        change Hall.Allowed G A T (Fintype.card I) (.inl v) (f.map (.inl v))
        have h := f.admissible (.inl v)
        cases he : f.map (.inl v) with
        | inl w =>
            rw [he] at h
            exact h.imp id (hR v w)
        | inr b => simpa [he, Hall.Allowed, RelativeAssignment.Allowed] using h
    | inr i =>
        change Hall.Allowed G A T (Fintype.card I) (.inr i)
          (f.map (.inr ((Fintype.equivFin I).symm i)))
        have h := f.admissible (.inr ((Fintype.equivFin I).symm i))
        cases he : f.map (.inr ((Fintype.equivFin I).symm i)) with
        | inl w =>
            rw [he] at h
            exact hstarts _ h
        | inr b => simp [he, RelativeAssignment.Allowed] at h

end Reindex

/-- A mixed system indexed by all compulsory Z starts and exactly a additional C starts. -/
structure MixedSystem (G : SimpleGraph V) (Z C T : Finset V) (a : ℕ) where
  path : (Z ⊕ Fin a) → GraphPath G
  start_Z : ∀ z : Z, (path (.inl z)).start = z.val
  start_C : ∀ i : Fin a, (path (.inr i)).start ∈ C
  finish_T : ∀ i, (path i).finish ∈ T
  disjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices
  Z_only_start : ∀ i v, v ∈ (path i).vertices → v ∈ Z → v = (path i).start
  C_only_start : ∀ i v, v ∈ (path i).vertices → v ∈ C → v = (path i).start
  T_only_finish : ∀ i v, v ∈ (path i).vertices → v ∈ T → v = (path i).finish

variable {Z C T : Finset V} {a : ℕ}

/-- Extract the fixed/free starts and retain the exact assignment support for weighted use. -/
theorem mixed_system_of_assignment_traced
    (f : Assignment (RelativeAssignment.Allowed (transition G C T) (sourceStarts Z C a) T)) :
    ∃ P : MixedSystem G Z C T a,
      ∀ i v, v ∈ (P.path i).vertices → f.map (.inl v) ≠ .inl v := by
  let I := Z ⊕ Fin a
  let e := Fintype.equivFin I
  have hstarts : ∀ i : I, sourceStarts Z C a i ⊆ ((Z ∪ C : Finset V) : Set V) := by
    intro i v hv
    cases i with
    | inl z =>
        have heq : v = z.val := by simpa [sourceStarts] using hv
        subst v
        exact Finset.mem_union_left C z.property
    | inr k => exact Finset.mem_union_right Z hv
  let g := reindexedAssignment f (Z ∪ C) (fun _ _ h => h.1) hstarts
  have hfirst : ∀ i : I, ∃ v, v ∈ sourceStarts Z C a i ∧ f.map (.inr i) = .inl v := by
    intro i
    have h := f.admissible (.inr i)
    cases he : f.map (.inr i) with
    | inl v => exact ⟨v, by simpa [he, RelativeAssignment.Allowed] using h, rfl⟩
    | inr b => simp [he, RelativeAssignment.Allowed] at h
  choose start hstart_mem hstart_map using hfirst
  have hgstart (i : I) : g.map (.inr (e i)) = .inl (start i) := by
    change reindexMap f (.inr (e i)) = .inl (start i)
    rw [reindex_source]
    exact hstart_map i
  choose path hpath_start hfinish hchain horbit using
    fun i : I => DirectedExtraction.exists_path_from_source g.injective g.admissible (e i) (hgstart i)
  have hdisjoint : Pairwise fun i j : I => Disjoint (path i).vertices (path j).vertices := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    have heq := Menger.Extraction.sources_eq_of_reachable g.injective (horbit i v hvi) (horbit j v hvj)
    exact hij (e.injective heq)
  have hstartZ (z : Z) : (path (.inl z)).start = z.val := by
    rw [hpath_start]
    simpa [sourceStarts] using hstart_mem (.inl z)
  refine ⟨⟨path, hstartZ, ?_, hfinish, hdisjoint, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [hpath_start]
    exact hstart_mem (.inr i)
  · intro i v hvi hvZ
    let z : Z := ⟨v, hvZ⟩
    have hvz : v ∈ (path (.inl z)).vertices := by
      change z.val ∈ (path (.inl z)).vertices
      rw [← hstartZ z]
      exact (path (.inl z)).start_mem
    by_cases hi : i = .inl z
    · subst i
      exact (hstartZ z).symm
    · exact (Set.disjoint_left.mp (hdisjoint hi) hvi hvz).elim
  · intro i v hvi hvC
    by_contra hne
    obtain ⟨w, _, hstep⟩ := DirectedExtraction.predecessor_of_not_start (path i) (hchain i) hvi hne
    have hfstep : f.map (.inl w) = .inl v := hstep
    have h := f.admissible (.inl w)
    rw [hfstep] at h
    rcases h with heq | htrans
    · subst w
      exact MinCost.reachable_not_self g.injective (horbit i v hvi) hstep
    · exact htrans.2.2 hvC
  · intro i v hvi hvT
    by_contra hne
    obtain ⟨w, _, hstep⟩ := DirectedExtraction.successor_of_not_finish (path i) (hchain i) hvi hne
    have hfstep : f.map (.inl v) = .inl w := hstep
    have h := f.admissible (.inl v)
    rw [hfstep] at h
    rcases h with heq | htrans
    · subst w
      exact MinCost.reachable_not_self g.injective (horbit i v hvi) hstep
    · exact htrans.2.1 hvT
  · intro i v hv
    exact MinCost.reachable_not_self g.injective (horbit i v hv)

/-- Extract all fixed and free starts while retaining the directed endpoint restrictions. -/
theorem mixed_system_of_assignment
    (f : Assignment (RelativeAssignment.Allowed (transition G C T) (sourceStarts Z C a) T)) :
    Nonempty (MixedSystem G Z C T a) := by
  obtain ⟨P, _⟩ := mixed_system_of_assignment_traced f
  exact ⟨P⟩

/-- Paper `path:relative-augmentation` with its saved linkage indexed by Z. -/
theorem relative_augmentation_saved (Q : SavedSystem G Z C T) (H : Set V)
    (hconn : Graph.VertexConnected (G.induce H) (Z.card + a))
    (hmass : a ≤ (C.filter fun c => c ∈ H).card)
    (hT : ∀ t ∈ T, t ∈ H) (hTcard : Z.card + a ≤ T.card) :
    Nonempty (MixedSystem G Z C T a) := by
  obtain ⟨f⟩ := relative_assignment_exists Q H a hconn hmass hT hTcard
  exact mixed_system_of_assignment f

/-- The paper's z disjoint saved paths use all z prescribed starts, so indexing by Z loses no data. -/
noncomputable def SavedSystem.ofPathSystem (Q : PathSystem G (Z : Set V) (T : Set V) Z.card)
    (havoid : ∀ v ∈ Q.vertices, v ∉ C) : SavedSystem G Z C T := by
  let start : Fin Z.card → Z := fun i => ⟨(Q.path i).start, Q.start_mem i⟩
  have hinj : Function.Injective start := by
    intro i j hij
    exact Menger.starts_injective Q (congrArg Subtype.val hij)
  let e : Z ≃ Fin Z.card := Fintype.equivOfCardEq (by simp)
  have hsurj : Function.Surjective start := by
    have hself := Finite.surjective_of_injective (hinj.comp e.injective)
    intro z
    obtain ⟨w, hw⟩ := hself z
    exact ⟨e w, hw⟩
  choose index hindex using hsurj
  have hindex_inj : Function.Injective index := by
    intro z w hzw
    have h := congrArg start hzw
    rwa [hindex z, hindex w] at h
  refine ⟨fun z => Q.path (index z), ?_, fun z => Q.finish_mem (index z), ?_, ?_⟩
  · intro z
    exact congrArg Subtype.val (hindex z)
  · intro z w hzw
    exact Q.disjoint (fun h => hzw (hindex_inj h))
  · intro z v hv
    exact havoid v ⟨index z, hv⟩

/-- Adding graph edges preserves the paper's vertex-connectivity predicate. -/
theorem vertexConnected_mono_edges {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {k : ℕ}
    (h : Graph.VertexConnected G₁ k) : Graph.VertexConnected G₂ k := by
  refine ⟨h.1, ?_⟩
  intro D hD
  have hc := h.2 D hD
  refine { nonempty := hc.nonempty, preconnected := ?_ }
  intro x y
  let f : (G₁.induce {v | v ∉ D}) →g (G₂.induce {v | v ∉ D}) :=
    { toFun := id, map_rel' := fun h => hG h }
  exact (hc.preconnected x y).map f

/-- Paper `path:relative-augmentation` (Lemma 6.5), allowing the saved paths to leave H. -/
theorem relative_augmentation (Q : PathSystem G (Z : Set V) (T : Set V) Z.card)
    (havoid : ∀ v ∈ Q.vertices, v ∉ C) (H : G.Subgraph)
    (hconn : Graph.VertexConnected H.coe (Z.card + a))
    (hmass : a ≤ (C.filter fun c => c ∈ H.verts).card)
    (hZT : ∀ v ∈ Z ∪ T, v ∈ H.verts) (hTcard : Z.card + a ≤ T.card) :
    Nonempty (MixedSystem G Z C T a) := by
  have hle : H.coe ≤ G.induce H.verts := fun _ _ h => H.adj_sub h
  exact relative_augmentation_saved (SavedSystem.ofPathSystem Q havoid) H.verts
    (vertexConnected_mono_edges hle hconn) hmass
    (fun t ht => hZT t (Finset.mem_union_right Z ht)) hTcard

omit [Fintype V] in
/-- The indexing has exactly the number of paths asserted in the paper. -/
theorem mixed_source_count : Fintype.card (Z ⊕ Fin a) = Z.card + a := by simp

omit [Fintype V] in
/-- Every interior is outside all three endpoint sets, as in the lemma's conclusion. -/
theorem MixedSystem.internal_avoids (P : MixedSystem G Z C T a) (i : Z ⊕ Fin a) {v : V}
    (hv : v ∈ (P.path i).vertices) (hstart : v ≠ (P.path i).start) (hfinish : v ≠ (P.path i).finish) :
    v ∉ Z ∪ C ∪ T := by
  intro h
  rcases Finset.mem_union.mp h with h | hT
  · rcases Finset.mem_union.mp h with hZ | hC
    · exact hstart (P.Z_only_start i v hv hZ)
    · exact hstart (P.C_only_start i v hv hC)
  · exact hfinish (P.T_only_finish i v hv hT)

assert_no_sorry mixed_system_of_assignment
assert_no_sorry relative_augmentation_saved
#print axioms relative_augmentation_saved
assert_no_sorry relative_augmentation
#print axioms relative_augmentation

end HadwigerConstant.Paths.RelativeAugmentation
