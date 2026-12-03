import HadwigerConstant.CriticalConnectivity.CutColouring
import HadwigerConstant.Knitting.UniversalObstruction

/-! # Minimum cut order and transport inside each actual shore -/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph Knitting
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Minimum is by cardinality among all nontrivial vertex separations. -/
def IsMinimumCut (S : Separation G) : Prop :=
  S.Nontrivial ∧ ∀ T : Separation G, T.Nontrivial → S.order ≤ T.order

/-- An actual failed connectivity bound supplies an actual least cut. -/
theorem exists_minimum_cut {k : ℕ} (horder : k < Fintype.card V)
    (hnot : ¬ VertexConnected G k) :
    ∃ S : Separation G, IsMinimumCut S ∧ S.order < k := by
  obtain ⟨T, hT, hTk⟩ := exists_separation_of_not_vertexConnected k horder hnot
  let P (n : ℕ) : Prop := ∃ S : Separation G, S.Nontrivial ∧ S.order = n
  have hex : ∃ n, P n := ⟨T.order, T, hT, rfl⟩
  obtain ⟨S, hS, hSeq⟩ := Nat.find_spec hex
  refine ⟨S, ⟨hS, ?_⟩, ?_⟩
  · intro U hU
    have hh := Nat.find_min' hex (show P U.order from ⟨U, hU, rfl⟩)
    omega
  · have hh := Nat.find_min' hex (show P T.order from ⟨T, hT, rfl⟩)
    omega

noncomputable def shoreRoots (S : Separation G) : Finset (S.right : Set V) :=
  Finset.univ.filter (fun x => x.val ∈ S.separator)

lemma shoreRoots_image (S : Separation G) : (shoreRoots S).image Subtype.val = S.separator := by
  ext x
  constructor
  · rintro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    have hxr : x ∈ S.right := (Finset.mem_inter.mp hx).2
    exact Finset.mem_image.mpr ⟨⟨x, hxr⟩, by simp [shoreRoots, hx], rfl⟩

lemma shoreRoots_card (S : Separation G) : (shoreRoots S).card = S.order := by
  rw [← Finset.card_image_of_injective (shoreRoots S) Subtype.val_injective, shoreRoots_image]
  rfl

/-- Menger transport into a universal piece cannot fail inside one shore
of a least cut. A failed packing would lift to a strictly smaller cut. -/
theorem IsMinimumCut.shore_good {S : Separation G} (hS : IsMinimumCut S) (hpos : 1 ≤ S.order)
    (K : Set (S.right : Set V))
    (hK : Universal ((G.induce (S.right : Set V)).induce K) S.order S.order S.order) :
    Good (G.induce (S.right : Set V)) (shoreRoots S) S.order S.order := by
  by_contra hbad
  obtain ⟨T, hT, hroot, hsmall, _hRigid⟩ := rigid_separation_of_universal_piece
    K hpos hK (shoreRoots S) (by rw [shoreRoots_card]) hbad
  have hboundary : S.separator ⊆ T.left.image Subtype.val := by
    rw [← shoreRoots_image S]
    exact Finset.image_subset_image hroot
  have hglobal := hS.2 (S.liftRight T hboundary) (S.liftRight_nontrivial T hboundary hT)
  rw [S.liftRight_order T hboundary] at hglobal
  rw [shoreRoots_card] at hsmall
  omega

end HadwigerConstant.CriticalConnectivity
