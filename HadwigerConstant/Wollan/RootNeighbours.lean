import HadwigerConstant.Wollan.CommonNeighbours

/-!
# Every root has two nonroot neighbours

Wollan's averaging proof first uses second mass to force a nonroot
neighbour. The second neighbour follows from the full contraction-loss
identity, which also accounts for edges that become root-root edges.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem root_has_nonroot_neighbour {X : Finset V} {mass : ℝ} (h : Massed G X mass)
    {x : V} (hx : x ∈ X) : ∃ y, y ∉ X ∧ G.Adj x y := by
  by_contra! hn
  let T : Separation G :=
    { left := X
      right := Finset.univ.erase x
      cover := by ext v; by_cases hv : v = x <;> simp [hv, hx]
      no_cross := by
        intro a ha haR b _ hb hab
        have hax : a = x := by
          by_contra hne
          exact haR (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        exact hn b hb (hax ▸ hab) }
  have hfar : T.right \ T.left = Xᶜ := by
    ext v
    simp only [T, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl]
    constructor
    · exact And.right
    · intro hv
      exact ⟨fun he => hv (he ▸ hx), hv⟩
  have hnontrivial : T.Nontrivial := by
    constructor
    · exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, by simp [T]⟩⟩
    · rw [hfar]
      exact h.nonroots_nonempty G
  have hsep : T.separator = X.erase x := by
    ext v
    simp [T, Separation.separator, and_comm]
  have horder : T.order < X.card := by
    rw [Separation.order, hsep, Finset.card_erase_of_mem hx]
    have hp : 0 < X.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have hbound := h.2 T hnontrivial (Finset.Subset.refl _) horder
  rw [hfar] at hbound
  exact not_lt_of_ge hbound h.1

theorem loss_le_roots_of_only_nonroot_neighbour (X : Finset V) {u v : V}
    (hu : u ∈ X) (hv : v ∉ X)
    (hOnly : ∀ w, G.Adj u w → w ∉ X → w = v) :
    1 + (commonNeighbours G u v).card + contractionRootCorrection G X u v ≤ X.card := by
  let C := commonNeighbours G u v
  let N := newContractionNeighbours G u v ∩ X
  have hC : C ⊆ X := by
    intro w hw
    by_contra hwX
    obtain ⟨huw, hvw⟩ := (mem_commonNeighbours G u v w).mp hw
    exact hvw.ne (hOnly w huw hwX).symm
  have huC : u ∉ C := by
    intro h
    exact G.loopless.irrefl u ((mem_commonNeighbours G u v u).mp h).1
  have hCN : Disjoint ({u} ∪ C) N := by
    apply Finset.disjoint_left.mpr
    intro w hw hN
    obtain ⟨hnew, _⟩ := Finset.mem_inter.mp hN
    obtain ⟨hwu, _, hnot⟩ := (mem_newContractionNeighbours G u v w).mp hnew
    rcases Finset.mem_union.mp hw with hw | hw
    · exact hwu (Finset.mem_singleton.mp hw)
    · exact hnot ((mem_commonNeighbours G u v w).mp hw).1
  have hSub : ({u} ∪ C) ∪ N ⊆ X :=
    Finset.union_subset (Finset.union_subset (Finset.singleton_subset_iff.mpr hu) hC)
      Finset.inter_subset_right
  have hc := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hCN,
    Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr huC), Finset.card_singleton] at hc
  simpa only [contractionRootCorrection, if_pos hu] using hc

variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem root_nonroot_neighbours_two (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (hsize : (C.roots.card : ℝ) ≤ mass) (x : C.Vertex) (hx : x ∈ C.roots) :
    2 ≤ (C.graph.neighborFinset x \ C.roots).card := by
  obtain ⟨v, hv, hxv⟩ := root_has_nonroot_neighbour h.1.2.1 hx
  by_contra hn
  have hcard : (C.graph.neighborFinset x \ C.roots).card ≤ 1 := by omega
  have hvMem : v ∈ C.graph.neighborFinset x \ C.roots :=
    Finset.mem_sdiff.mpr ⟨(C.graph.mem_neighborFinset x v).mpr hxv, hv⟩
  have hOnly : ∀ w, C.graph.Adj x w → w ∉ C.roots → w = v := by
    intro w hxw hw
    exact Finset.card_le_one.mp hcard w
      (Finset.mem_sdiff.mpr ⟨(C.graph.mem_neighborFinset x w).mpr hxw, hw⟩) v hvMem
  have hloss := minimal_contraction_loss C h hxv hv
  have hbound := loss_le_roots_of_only_nonroot_neighbour C.roots hx hv hOnly
  have hreal : ((1 + (commonNeighbours C.graph x v).card +
      contractionRootCorrection C.graph C.roots x v : ℕ) : ℝ) ≤ C.roots.card := by exact_mod_cast hbound
  linarith

end HadwigerConstant.Wollan
