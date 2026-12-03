import HadwigerConstant.Graph.CliqueMatchingSplit
import HadwigerConstant.Graph.DisjointUnionLabelling
import HadwigerConstant.Graph.MassedFromDensity
import HadwigerConstant.Graph.RootedTargets

/-!
# Massed rooted targets imply wovenness

This is the complete proof of Lemma8.7. It replaces roots that are pair
ends, proves both mass conditions, constructs the exact clique/matching
root injection, extracts disjoint prescribed paths from the rooted model,
and restores the original roots with the required intersection condition.
The lemma's universal massed-target hypothesis remains an explicit
hypothesis, exactly as in its mathematical statement.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u

set_option maxHeartbeats 800000 in
/-- Paper Lemma8.7, including coincident ends and roots that are pair ends. -/
theorem woven_of_massed_target {s ell : ℕ} (hs : 1 ≤ s) (mass : ℝ)
    (hmass : ((s + 2 * ell : ℕ) : ℝ) ≤ mass)
    (hF : MassedRootedTargetStatement.{u} (cliqueMatchingTarget s ell) (s + 2 * ell) mass)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hedges : mass * (Fintype.card V : ℝ) ≤ (edgeCount G : ℝ))
    (hG : VertexConnected G (2 * s + 2 * ell)) : Woven G s ell := by
  classical
  intro R hR p hp ends hd
  letI : Fintype R := inferInstance
  let Z := pairEnds ends
  obtain ⟨D⟩ := exists_root_replacement R Z hR ((pairEnds_card_le ends).trans (by omega)) hG
  let f : R ↪ V := ⟨D.root, D.injective⟩
  let A : Finset V := Finset.univ.image f
  let X : Finset V := A ∪ Z
  have hrootcard : A.card = s := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ f.injective]
    simpa using hR
  have hXcard : X.card ≤ s + 2 * ell := by
    have h1 : X.card ≤ A.card + Z.card := Finset.card_union_le A Z
    have h2 : Z.card ≤ 2 * p := pairEnds_card_le ends
    omega
  have hXnonempty : X.Nonempty := by
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
    exact ⟨D.root ⟨r, hr⟩, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩)⟩
  have hXmass : (X.card : ℝ) ≤ mass :=
    (by exact_mod_cast hXcard : (X.card : ℝ) ≤ (s + 2 * ell : ℕ)).trans hmass
  have hXsize : X.card ≤ 2 * s + 2 * ell := by omega
  have hpair : Massed G X mass := massed_of_edge_count hG X hXnonempty hXsize mass hXmass hedges
  let rootLabel : R ≃ Fin s := Fintype.equivOfCardEq (by simp [hR])
  obtain ⟨E⟩ := exists_pair_end_embedding ends hd hp
  obtain ⟨pi, hpiRoot, hpiEnd⟩ := exists_disjoint_union_labelling f Z
    D.avoids_ends rootLabel.toEmbedding E.map
  obtain ⟨M, hM⟩ := hF V G X hXcard hpair pi
  let c : R ↪ X :=
    { toFun r := ⟨D.root r, Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)⟩
      inj' := fun _ _ heq => D.injective (congrArg (fun x : X => x.val) heq) }
  let ep (i : Fin p) (b : Bool) : X :=
    ⟨ends i b, Finset.mem_union_right _ (by cases b; exact left_mem_pairEnds ends i; exact right_mem_pairEnds ends i)⟩
  have hcpi (r : R) : pi (c r) = Sum.inl (rootLabel r) := by
    exact (congrArg pi (show c r = ⟨f r, _⟩ from Subtype.ext rfl)).trans (hpiRoot r)
  have hc (r t : R) (hrt : r ≠ t) : (cliqueMatchingTarget s ell).comap pi |>.Adj (c r) (c t) := by
    change (cliqueMatchingTarget s ell).Adj (pi (c r)) (pi (c t))
    rw [hcpi, hcpi]
    exact fun heq => hrt (rootLabel.injective heq)
  have hepi (i : Fin p) (b : Bool) : pi (ep i b) =
      Sum.inr (E.map ⟨ends i b, by cases b; exact left_mem_pairEnds ends i; exact right_mem_pairEnds ends i⟩) := by
    let z : Z := ⟨ends i b, by cases b; exact left_mem_pairEnds ends i; exact right_mem_pairEnds ends i⟩
    exact (congrArg pi (show ep i b = ⟨z.val, _⟩ from Subtype.ext rfl)).trans (hpiEnd z)
  have hepair (i : Fin p) (hi : ep i false ≠ ep i true) :
      ((cliqueMatchingTarget s ell).comap pi).Adj (ep i false) (ep i true) := by
    have hi' : ends i false ≠ ends i true := fun heq => hi (Subtype.ext heq)
    change (cliqueMatchingTarget s ell).Adj (pi (ep i false)) (pi (ep i true))
    rw [hepi, hepi]
    exact ⟨(E.index i false).trans (E.index i true).symm,
      by
        intro heq
        have hfalse : false = true := (E.left i).symm.trans (heq.trans (E.right i hi'))
        cases hfalse⟩
  have hseparate (i j : Fin p) (hij : i ≠ j) (b d : Bool) : ep i b ≠ ep j d := by
    intro heq
    have hv : ends i b = ends j d := congrArg (fun x : X => x.val) heq
    have hi : ends i b ∈ ({ends i false, ends i true} : Finset V) := by cases b <;> simp
    have hj : ends j d ∈ ({ends j false, ends j true} : Finset V) := by cases d <;> simp
    exact Finset.disjoint_left.mp (hd hij) hi (hv.symm ▸ hj)
  have hcross (i : Fin p) (b : Bool) (r : R) : ep i b ≠ c r := by
    intro heq
    have hv : ends i b = D.root r := congrArg (fun x : X => x.val) heq
    apply D.avoids_ends r
    rw [← hv]
    cases b
    · exact left_mem_pairEnds ends i
    · exact right_mem_pairEnds ends i
  obtain ⟨N, hN, Q, havoid⟩ := split_rooted_clique_matching M hM c hc ep hepair hseparate hcross
  exact restore_woven_roots D N hN Q havoid

end HadwigerConstant.Graph
