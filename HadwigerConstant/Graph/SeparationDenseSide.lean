import HadwigerConstant.Districts.InducedCounts
import HadwigerConstant.Graph.VertexDeletionBounds

/-!
# The non-root side of a small neighbourhood separation

The second case of Lemma8.8 takes the strict left side and removes its
roots. A non-root vertex on the opposite side bounds the left order.
Every vertex on the chosen side then has fewer than k non-neighbours,
and that deficit persists on every subset of the side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem Separation.far_card_add_separator (T : Separation G) :
    (T.right \ T.left).card + T.order = T.right.card := by
  simpa only [Separation.order, Separation.separator, Finset.inter_comm] using
    Finset.card_sdiff_add_card_inter T.right T.left

theorem Separation.far_card_add_opposite (T : Separation G) :
    (T.left \ T.right).card + T.right.card = Fintype.card V := by
  have heq : (T.left \ T.right) ∪ T.right = Finset.univ := by
    rw [Finset.sdiff_union_self_eq_union, T.cover]
  have hd : Disjoint (T.left \ T.right) T.right := Finset.sdiff_disjoint
  have hc := congrArg Finset.card heq
  simpa only [Finset.card_union_of_disjoint hd, Finset.card_univ] using hc

/-- A strict shore cannot consist entirely of roots when the minimum
degree exceeds the largest possible root-only shore order minus one. -/
theorem Separation.nonroot_far_right (T : Separation G) (hT : T.Nontrivial)
    (X : Finset V) (k : ℕ) (hsep : T.order ≤ k)
    (hdegree : ∀ x, X.card + k ≤ G.degree x) :
    ((T.right \ T.left) \ X).Nonempty := by
  by_contra hn
  have hsub : T.right \ T.left ⊆ X := by
    intro x hx
    by_contra hxX
    exact hn ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxX⟩⟩
  have hcard := Finset.card_le_card hsub
  have hsplit := T.far_card_add_separator
  obtain ⟨x, hx⟩ := hT.2
  have hd := Districts.Mader.separation_degree_lt_right T hx
  have hmin := hdegree x
  omega

/-- The actual side selected in Case2, including its order lower bound
and the non-neighbour deficit on every later induced subset. -/
theorem Separation.dense_nonroot_left (T : Separation G) (hT : T.Nontrivial)
    (X : Finset V) (q k : ℕ)
    (horder : Fintype.card V ≤ 2 * q + 2) (hsep : T.order ≤ k)
    (hminimum : ∀ x, X.card + k ≤ G.degree x)
    (hnonroot : ∀ x ∉ X, q + 1 ≤ G.degree x) :
    let A := T.left \ T.right
    let J := A \ X
    J.Nonempty ∧ q + 2 ≤ J.card + k + X.card ∧
      (∀ K ⊆ J, ∀ x ∈ K, (K \ G.neighborFinset x).card + 1 ≤ k) := by
  let A := T.left \ T.right
  let J := A \ X
  have hleft := T.flip.nonroot_far_right (show T.flip.Nontrivial from ⟨hT.2, hT.1⟩)
    X k (by simpa using hsep) hminimum
  have hright := T.nonroot_far_right hT X k hsep hminimum
  obtain ⟨w, hw⟩ := hright
  have hwside := (Finset.mem_sdiff.mp hw).1
  have hwX := (Finset.mem_sdiff.mp hw).2
  have hdw := hnonroot w hwX
  have hrightCard : q + 2 ≤ T.right.card := by
    have hd := Districts.Mader.separation_degree_lt_right T hwside
    omega
  have hAcard : A.card ≤ q := by
    have hc := T.far_card_add_opposite
    dsimp [A]
    omega
  have hJnonempty : J.Nonempty := hleft
  have hJlower : q + 2 ≤ J.card + k + X.card := by
    obtain ⟨x, hx⟩ := hJnonempty
    have hxA := (Finset.mem_sdiff.mp hx).1
    have hxX := (Finset.mem_sdiff.mp hx).2
    have hdx := hnonroot x hxX
    have hdleft := Districts.Mader.separation_degree_lt_right T.flip hxA
    have hsplit : A.card + T.order = T.left.card := by
      simpa only [A, Separation.flip, Separation.order, Separation.separator,
        Finset.inter_comm] using T.flip.far_card_add_separator
    have hremove := Finset.card_sdiff_add_card_inter A X
    have hinter := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := X))
    change G.degree x < T.left.card at hdleft
    change q + 2 ≤ (A \ X).card + k + X.card
    omega
  refine ⟨hJnonempty, hJlower, ?_⟩
  intro K hK x hxK
  have hxJ := hK hxK
  have hxA := (Finset.mem_sdiff.mp hxJ).1
  have hxX := (Finset.mem_sdiff.mp hxJ).2
  have hdx := hnonroot x hxX
  have houtside : G.neighborFinset x \ A ⊆ T.separator := by
    intro y hy
    obtain ⟨hyN, hyA⟩ := Finset.mem_sdiff.mp hy
    have hxy := (G.mem_neighborFinset x y).mp hyN
    have hyl : y ∈ T.left := T.flip.neighbour_mem_right G hxA hxy
    have hyr : y ∈ T.right := by
      by_contra hyr
      exact hyA (Finset.mem_sdiff.mpr ⟨hyl, hyr⟩)
    exact Finset.mem_inter.mpr ⟨hyl, hyr⟩
  have houtsideCard := Finset.card_le_card houtside
  have hNsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset x) A
  have hAsplit := Finset.card_sdiff_add_card_inter A (G.neighborFinset x)
  rw [G.card_neighborFinset_eq_degree] at hNsplit
  have hdeficit : (A \ G.neighborFinset x).card + 1 ≤ k := by
    change (G.neighborFinset x \ A).card ≤ T.order at houtsideCard
    rw [Finset.inter_comm A (G.neighborFinset x)] at hAsplit
    omega
  have hsub : K \ G.neighborFinset x ⊆ A \ G.neighborFinset x := by
    intro y hy
    obtain ⟨hyK, hyN⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hK hyK)).1, hyN⟩
  have hc := Finset.card_le_card hsub
  omega

end HadwigerConstant.Graph
