import HadwigerConstant.Paths.RelativeAssignment
import HadwigerConstant.Paths.Systems
import HadwigerConstant.Graph.VertexConnectivity

/-!
# Vertex-cut estimates for relative augmentation

The saved Z--T paths may leave the highly connected host. This file
keeps their counting argument in the whole graph, separately from the
connectivity argument that is confined to the host.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation

open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V} {Z C T : Finset V}

/-- A saved linkage indexed by its prescribed starts, with no vertex in C. -/
structure SavedSystem (G : SimpleGraph V) (Z C T : Finset V) where
  path : Z → GraphPath G
  start_eq : ∀ z, (path z).start = z.val
  finish_mem : ∀ z, (path z).finish ∈ T
  disjoint : Pairwise fun z w => Disjoint (path z).vertices (path w).vertices
  avoids : ∀ z v, v ∈ (path z).vertices → v ∉ C

/-- Directed cut closure along a saved path, using its exclusion of C. -/
theorem walk_stays_in {X D : Finset V}
    (hclosed : ∀ x ∈ X, x ∉ D → ∀ y, G.Adj x y → y ∉ C → y ∉ D → y ∈ X)
    {a b : V} (p : G.Walk a b) (ha : a ∈ X)
    (havoidD : ∀ x ∈ p.support, x ∉ D) (havoidC : ∀ x ∈ p.support, x ∉ C) : b ∈ X := by
  induction p with
  | nil => exact ha
  | @cons a w b haw p ih =>
      apply ih
      · exact hclosed a ha (havoidD a (by simp)) w haw
          (havoidC w (by simp)) (havoidD w (by simp))
      · intro x hx
        exact havoidD x (by simp [hx])
      · intro x hx
        exact havoidC x (by simp [hx])

/-- Each selected saved path pays a cut vertex outside C, even outside the host. -/
theorem saved_path_hits_cut (Q : SavedSystem G Z C T) {X D : Finset V} (z : Z)
    (hstart : z.val ∉ D → z.val ∈ X)
    (hclosed : ∀ x ∈ X, x ∉ D → ∀ y, G.Adj x y → y ∉ C → y ∉ D → y ∈ X)
    (htarget : ∀ t ∈ T, t ∈ X → t ∈ D) :
    ∃ v ∈ (Q.path z).vertices, v ∈ D \ C := by
  by_contra hhit
  push Not at hhit
  have havoidD : ∀ v ∈ (Q.path z).vertices, v ∉ D := by
    intro v hv hvD
    exact hhit v hv (Finset.mem_sdiff.mpr ⟨hvD, Q.avoids z v hv⟩)
  have hstartX : (Q.path z).start ∈ X := by
    rw [Q.start_eq z]
    apply hstart
    rw [← Q.start_eq z]
    exact havoidD _ (Q.path z).start_mem
  have hfinishX := walk_stays_in hclosed (Q.path z).walk hstartX havoidD (Q.avoids z)
  exact havoidD _ (Q.path z).finish_mem (htarget _ (Q.finish_mem z) hfinishX)

/-- Vertex-disjointness makes the cut payments of selected saved starts distinct. -/
theorem selected_saved_cut_bound (Q : SavedSystem G Z C T) (X D : Finset V) (J : Finset Z)
    (hstart : ∀ z ∈ J, z.val ∉ D → z.val ∈ X)
    (hclosed : ∀ x ∈ X, x ∉ D → ∀ y, G.Adj x y → y ∉ C → y ∉ D → y ∈ X)
    (htarget : ∀ t ∈ T, t ∈ X → t ∈ D) : J.card ≤ (D \ C).card := by
  choose hit hpath hcut using fun z : J =>
    saved_path_hits_cut Q z.val (hstart z.val z.property) hclosed htarget
  let f : J → ↥(D \ C) := fun z => ⟨hit z, hcut z⟩
  have hf : Function.Injective f := by
    intro z w hzw
    by_contra hne
    have hzw' : z.val ≠ w.val := fun h => hne (Subtype.ext h)
    have heq : hit z = hit w := congrArg Subtype.val hzw
    exact Set.disjoint_left.mp (Q.disjoint hzw') (hpath z) (heq.symm ▸ hpath w)
  simpa using Fintype.card_le_of_injective f hf

section Host
variable [Fintype V]

/-- A cut smaller than the host connectivity cannot trap a surviving host vertex away from T. -/
theorem host_cut_contradiction (H : Set V) (k : ℕ)
    (hconn : Graph.VertexConnected (G.induce H) k)
    (X D : Finset V) (hD : D.card < k) (hT : ∀ t ∈ T, t ∈ H) (hTcard : k ≤ T.card)
    {c : V} (hcH : c ∈ H) (hcD : c ∉ D) (hcX : c ∈ X)
    (hclosed : ∀ x ∈ X, x ∉ D → ∀ y, G.Adj x y → y ∉ D → y ∈ X)
    (htarget : ∀ t ∈ T, t ∈ X → t ∈ D) : False := by
  have hnot : ¬ T ⊆ D := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    omega
  obtain ⟨t, ht, htD⟩ := Finset.not_subset.mp hnot
  let DH : Finset H := Finset.univ.filter fun v => v.val ∈ D
  have hmap : DH.image Subtype.val ⊆ D := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hw).2
  have hcard : DH.card ≤ D.card := by
    rw [← Finset.card_image_of_injective DH Subtype.val_injective]
    exact Finset.card_le_card hmap
  have hsmall : DH.card < k := lt_of_le_of_lt hcard hD
  have hcDH : (⟨c, hcH⟩ : H) ∉ DH := by simpa [DH] using hcD
  have htDH : (⟨t, hT t ht⟩ : H) ∉ DH := by simpa [DH] using htD
  obtain ⟨p⟩ := (hconn.2 DH hsmall).preconnected ⟨⟨c, hcH⟩, hcDH⟩ ⟨⟨t, hT t ht⟩, htDH⟩
  let emb : ((G.induce H).induce {v : H | v ∉ DH}) →g G :=
    { toFun := fun v => v.val.val, map_rel' := fun h => h }
  have havoid : ∀ v ∈ (p.map emb).support, v ∉ D := by
    intro v hv
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    change w.val.val ∉ D
    simpa [DH] using w.property
  have htX : t ∈ X := walk_stays_in (C := ∅)
    (fun x hx hxD y hxy _ hyD => hclosed x hx hxD y hxy hyD)
    (p.map emb) hcX havoid (by intro v _; simp)
  exact htD (htarget t ht htX)

/-- The extra-C-source case in the paper's relative source--sink cut argument. -/
theorem host_and_saved_cut_bound (Q : SavedSystem G Z C T) (H : Set V) (a : ℕ)
    (hconn : Graph.VertexConnected (G.induce H) (Z.card + a))
    (hmass : a ≤ (C.filter fun c => c ∈ H).card)
    (hT : ∀ t ∈ T, t ∈ H) (hTcard : Z.card + a ≤ T.card)
    (X D : Finset V) (J : Finset Z)
    (hstartZ : ∀ z ∈ J, z.val ∉ D → z.val ∈ X)
    (hstartC : ∀ c ∈ C, c ∉ D → c ∈ X)
    (hclosed : ∀ x ∈ X, x ∉ D → ∀ y, G.Adj x y → y ∉ C → y ∉ D → y ∈ X)
    (htarget : ∀ t ∈ T, t ∈ X → t ∈ D) : J.card + a ≤ D.card := by
  have hsaved := selected_saved_cut_bound Q X D J hstartZ hclosed htarget
  by_contra hsmall
  have hJ : J.card ≤ Z.card := by simpa using Finset.card_le_univ J
  have hD : D.card < Z.card + a := by omega
  by_cases hCH : (C.filter fun c => c ∈ H) ⊆ D
  · have hsub : (C.filter fun c => c ∈ H) ⊆ D ∩ C := by
      intro c hc
      exact Finset.mem_inter.mpr ⟨hCH hc, (Finset.mem_filter.mp hc).1⟩
    have hmassD := hmass.trans (Finset.card_le_card hsub)
    have hpart := Finset.card_sdiff_add_card_inter D C
    omega
  · obtain ⟨c, hc, hcD⟩ := Finset.not_subset.mp hCH
    obtain ⟨hcC, hcH⟩ := Finset.mem_filter.mp hc
    have hcX := hstartC c hcC hcD
    apply host_cut_contradiction H (Z.card + a) hconn X D hD hT hTcard hcH hcD hcX
    · intro x hx hxD y hxy hyD
      by_cases hyC : y ∈ C
      · exact hstartC y hyC hyD
      · exact hclosed x hx hxD y hxy hyC hyD
    · exact htarget

/-- The source sets encode one compulsory path from every saved start. -/
def sourceStarts (Z C : Finset V) (a : ℕ) : (Z ⊕ Fin a) → Set V
  | .inl z => {z.val}
  | .inr _ => C

/-- These directed restrictions enforce the endpoint conditions of the mixed system. -/
def transition (G : SimpleGraph V) (C T : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ x ∉ T ∧ y ∉ C

/-- The paper's connectivity and saved-path hypotheses produce a genuine constrained assignment. -/
theorem relative_assignment_exists (Q : SavedSystem G Z C T) (H : Set V) (a : ℕ)
    (hconn : Graph.VertexConnected (G.induce H) (Z.card + a))
    (hmass : a ≤ (C.filter fun c => c ∈ H).card)
    (hT : ∀ t ∈ T, t ∈ H) (hTcard : Z.card + a ≤ T.card) :
    Nonempty (MinCost.Assignment
      (RelativeAssignment.Allowed (transition G C T) (sourceStarts Z C a) T)) := by
  apply RelativeAssignment.exists_assignment_of_cut_bound
  intro X D J hsource htrans htarget
  have hstartZ : ∀ z ∈ J.toLeft, z.val ∉ D → z.val ∈ X := by
    intro z hz hzD
    exact hsource (.inl z) (Finset.mem_toLeft.mp hz) z.val (by simp [sourceStarts]) hzD
  have hclosed : ∀ x ∈ X, x ∉ D → ∀ y, G.Adj x y → y ∉ C → y ∉ D → y ∈ X := by
    intro x hx hxD y hxy hyC hyD
    have hxT : x ∉ T := fun hxT => hxD (htarget x hxT hx)
    exact htrans x hx y ⟨hxy, hxT, hyC⟩ hyD
  have hsum := J.card_toLeft_add_card_toRight
  by_cases hC : J.toRight.Nonempty
  · obtain ⟨i, hi⟩ := hC
    have hstartC : ∀ c ∈ C, c ∉ D → c ∈ X := by
      intro c hc hcD
      exact hsource (.inr i) (Finset.mem_toRight.mp hi) c hc hcD
    have hbound := host_and_saved_cut_bound Q H a hconn hmass hT hTcard
      X D J.toLeft hstartZ hstartC hclosed htarget
    have hCcard : J.toRight.card ≤ a := by simpa using Finset.card_le_univ J.toRight
    omega
  · have hbound := selected_saved_cut_bound Q X D J.toLeft hstartZ hclosed htarget
    have hDcard : (D \ C).card ≤ D.card := Finset.card_le_card Finset.sdiff_subset
    have hempty : J.toRight = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
    simp only [hempty, Finset.card_empty] at hsum
    omega

end Host

assert_no_sorry selected_saved_cut_bound
#print axioms selected_saved_cut_bound
assert_no_sorry host_and_saved_cut_bound
#print axioms host_and_saved_cut_bound
assert_no_sorry relative_assignment_exists
#print axioms relative_assignment_exists

end HadwigerConstant.Paths.RelativeAugmentation
