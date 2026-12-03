import HadwigerConstant.Paths.MinimumSeparator
import HadwigerConstant.Paths.ConnectedPacking
import HadwigerConstant.Paths.WeightedShortcut
import HadwigerConstant.Graph.Separation

/-!
# The reachable-side separation and its final path segments

Section4 obtains a rigid separation from a minimum A--B separator Z.
Its near side consists of Z and the vertices reachable from A outside Z.
The tight path tails from Z to B avoid that reachable side entirely.
-/

set_option autoImplicit false
namespace HadwigerConstant.Paths.Menger

open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {A B : Set V}

/-- The vertices reachable from an A vertex after deleting Z. -/
def reachableSide (G : SimpleGraph V) (A : Set V) (Z : Finset V) : Set V :=
  {v | ∃ hv : v ∉ Z, ∃ x : {w | w ∉ Z}, x.val ∈ A ∧
    (G.induce {w | w ∉ Z}).Reachable x ⟨v, hv⟩}

lemma reachableSide_not_mem {Z : Finset V} {v : V} (h : v ∈ reachableSide G A Z) : v ∉ Z := h.choose

lemma mem_reachableSide_of_start {Z : Finset V} {v : V} (hA : v ∈ A) (hZ : v ∉ Z) :
    v ∈ reachableSide G A Z := ⟨hZ, ⟨v, hZ⟩, hA, SimpleGraph.Reachable.refl _⟩

lemma reachableSide_step {Z : Finset V} {v w : V}
    (hv : v ∈ reachableSide G A Z) (hw : w ∉ Z) (hvw : G.Adj v w) :
    w ∈ reachableSide G A Z := by
  obtain ⟨hvZ, x, hxA, hxv⟩ := hv
  exact ⟨hw, x, hxA, hxv.trans (SimpleGraph.Adj.reachable (G := G.induce {v | v ∉ Z}) hvw)⟩

lemma reachableSide_walk {Z : Finset V} {v w : V} (p : G.Walk v w)
    (hv : v ∈ reachableSide G A Z) (havoid : ∀ x ∈ p.support, x ∉ Z) :
    w ∈ reachableSide G A Z := by
  induction p with
  | nil => exact hv
  | cons h p ih =>
      apply ih
      · exact reachableSide_step hv (havoid _ (by simp)) h
      · intro x hx
        exact havoid x (by simp [hx])

/-- No end vertex is reachable from A after deleting an A--B separator. -/
lemma not_mem_reachableSide_of_end {Z : Finset V} (hZ : Separates G A B Z)
    {v : V} (hvB : v ∈ B) : v ∉ reachableSide G A Z := by
  rintro ⟨hvZ, x, hxA, hxv⟩
  have hsurv := survives_of_reachable_delete Z hxA hvB x.property hvZ hxv
  exact (survives_iff_not_separates Z).mp hsurv hZ

variable [Fintype V] [DecidableEq V]

/-- The actual rooted separation from the reachable side. -/
noncomputable def reachableSeparation (Z : Finset V) : Graph.Separation G where
  left := (reachableSide G A Z).toFinset ∪ Z
  right := (reachableSide G A Z).toFinsetᶜ
  cover := by ext v; simp; tauto
  no_cross := by
    intro x hx hxr y hy hyl hxy
    have hxU : x ∈ reachableSide G A Z := by
      exact Set.mem_toFinset.mp (not_not.mp (fun h => hxr (Finset.mem_compl.mpr h)))
    have hyZ : y ∉ Z := fun h => hyl (Finset.mem_union_right _ h)
    have hyU := reachableSide_step hxU hyZ hxy
    exact (Finset.mem_compl.mp hy) (Set.mem_toFinset.mpr hyU)

lemma reachableSeparation_separator (Z : Finset V) :
    (reachableSeparation (G := G) (A := A) Z).separator = Z := by
  ext v
  simp only [Graph.Separation.separator, reachableSeparation, Finset.mem_inter,
    Finset.mem_union, Finset.mem_compl, Set.mem_toFinset]
  have hd : v ∈ reachableSide G A Z → v ∉ Z := reachableSide_not_mem
  tauto

lemma reachableSeparation_rooted (Z : Finset V) {roots : Finset V}
    (hroots : (roots : Set V) ⊆ A) : roots ⊆ (reachableSeparation (G := G) (A := A) Z).left := by
  intro v hv
  by_cases hvZ : v ∈ Z
  · exact Finset.mem_union_right _ hvZ
  · exact Finset.mem_union_left _ (Set.mem_toFinset.mpr (mem_reachableSide_of_start (hroots hv) hvZ))

/-- Nonempty surviving starts and ends witness the two strict sides. -/
lemma reachableSeparation_nontrivial {Z : Finset V} (hZ : Separates G A B Z)
    (hA : ∃ v ∈ A, v ∉ Z) (hB : ∃ v ∈ B, v ∉ Z) :
    (reachableSeparation (G := G) (A := A) Z).Nontrivial := by
  obtain ⟨x, hxA, hxZ⟩ := hA
  obtain ⟨y, hyB, hyZ⟩ := hB
  have hxU := mem_reachableSide_of_start (G := G) hxA hxZ
  have hyU := not_mem_reachableSide_of_end hZ hyB
  constructor
  · exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Set.mem_toFinset.mpr hxU),
      fun h => (Finset.mem_compl.mp h) (Set.mem_toFinset.mpr hxU)⟩⟩
  · exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr (by simpa using hyU), by
      simpa only [reachableSeparation, Finset.mem_union, Set.mem_toFinset] using
        not_or.mpr ⟨hyU, hyZ⟩⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- Truncating a simple path at a later vertex removes its original start. -/
lemma start_not_mem_dropUntil (p : GraphPath G) (v : V) (hv : v ∈ p.vertices) (hne : v ≠ p.start) :
    p.start ∉ (p.dropUntil v hv).vertices := by
  let d := p.walk.support.idxOf v
  have hd : d ≤ p.length := by
    have h : d < p.length + 1 := by
      simpa only [d, GraphPath.length, SimpleGraph.Walk.length_support] using
        (List.idxOf_lt_length_iff.mpr hv)
    exact Nat.le_of_lt_succ h
  have hget : p.walk.getVert d = v := p.walk.getVert_support_idxOf hv
  have hpos : 0 < d := by
    by_contra hn
    have heq : d = 0 := by omega
    rw [heq, p.walk.getVert_zero] at hget
    exact hne hget.symm
  change p.start ∉ (p.walk.dropUntil v hv).support
  rw [SimpleGraph.Walk.dropUntil_eq_drop, SimpleGraph.Walk.support_copy]
  simpa only [SimpleGraph.Walk.getVert_zero] using p.getVert_not_mem_drop (b := 0) hpos hd

omit [DecidableEq V] in
/-- The final segments of a tight packing stay beyond the reachable side,
including their initial Z vertices. This is the key path claim in Section4. -/
theorem IsMinimumSeparator.has_tails_avoiding_reachable_side {Z : Finset V}
    (hZ : IsMinimumSeparator G A B Z) :
    ∃ Q : PathSystem G (Z : Set V) B Z.card,
      (∀ i v, v ∈ (Q.path i).vertices → v ∈ B → v = (Q.path i).finish) ∧
      Q.vertices ⊆ (reachableSide G A Z)ᶜ := by
  obtain ⟨Q, hQZ, hQB⟩ := hZ.has_tails
  refine ⟨Q, hQB, ?_⟩
  rintro v ⟨i, hvi⟩ hvU
  let p := Q.path i
  have hne : v ≠ p.start := by
    intro heq
    exact reachableSide_not_mem hvU (heq ▸ Q.start_mem i)
  have havoid : ∀ w ∈ (p.walk.dropUntil v hvi).support, w ∉ Z := by
    intro w hw hwZ
    have hwold : w ∈ p.vertices := p.walk.support_dropUntil_subset_support hvi hw
    have heq := hQZ i w hwold hwZ
    subst w
    exact start_not_mem_dropUntil p v hvi hne hw
  have hfinishU := reachableSide_walk (p.walk.dropUntil v hvi) hvU havoid
  exact not_mem_reachableSide_of_end hZ.1 (Q.finish_mem i) hfinishU

end HadwigerConstant.Paths.Menger
