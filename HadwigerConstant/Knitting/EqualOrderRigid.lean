import HadwigerConstant.Knitting.RigidPathTransport
import HadwigerConstant.Graph.SeparationLeftExtension

/-!
# The equal-order rigid-separation reduction

This is the case |A intersection B|=|S| in Section4's exclusion of
small rooted rigid separations. A full near-side path system would
transport goodness and contradict badness. A smaller minimum cut gives
a new rigid separation with strictly smaller order and near side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths Paths.Menger
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The exact equal-order reduction from the paper's no-rigid-separation
claim. It does not assume a minimal counterexample or a minimum choice
of the original near side. -/
theorem smaller_rigid_separation_of_equal_order (S : Finset V) {a s : ℕ}
    (hs : 1 ≤ s) (hbad : ¬ Good G S a s) (R : Separation G)
    (_hRnontrivial : R.Nontrivial) (hrooted : S ⊆ R.left)
    (horder : R.order = S.card) (hrigid : Rigid R a s) :
    ∃ T : Separation G, T.Nontrivial ∧ S ⊆ T.left ∧ T.order < S.card ∧
      Rigid T a s ∧ T.left.card < R.left.card := by
  let A := (R.left : Set V)
  let H := G.induce A
  let S₀ := S.subtype (fun v => v ∈ A)
  let X₀ := R.separator.subtype (fun v => v ∈ A)
  have hSA : (S : Set V) ⊆ A := hrooted
  have hXA : (R.separator : Set V) ⊆ A := fun _ hx => (Finset.mem_inter.mp hx).1
  have hScard : S₀.card = S.card := card_roots_subtype S hSA
  have hXcard : X₀.card = S₀.card := by
    change (R.separator.subtype (fun v => v ∈ A)).card = _
    rw [card_roots_subtype R.separator hXA, hScard]
    exact horder
  have hno : ¬ HasABPaths H (S₀ : Set A) (X₀ : Set A) S₀.card := by
    rintro ⟨Q, hQ⟩
    apply hbad
    have hg : GoodWithin G Set.univ (S₀.image Subtype.val) a s :=
      goodWithin_of_rigid_induced_system R hs hrigid S₀ Q
        (fun i v hv hvX => (hQ i).2.2.2 v hv hvX) Set.univ
        (Set.subset_univ _) (fun _ => Set.subset_univ _)
    have himage : S₀.image Subtype.val = S := image_roots_subtype S hSA
    simpa only [himage] using hg.good
  obtain ⟨Z, hZ⟩ := exists_minimum_separator (G := H) (A := (S₀ : Set A)) (B := (X₀ : Set A))
  have hsmall : Z.card < S₀.card := by
    by_contra hn
    have hbound : S₀.card ≤ Z.card := Nat.le_of_not_gt hn
    have hnone : NoSmallSeparator H (S₀ : Set A) (X₀ : Set A) S₀.card := by
      intro Y hY
      apply (survives_iff_not_separates Y).mpr
      intro hsep
      exact not_lt_of_ge (hbound.trans (hZ.2 Y hsep)) hY
    exact hno (Extraction.vertex_menger hnone)
  let U := reachableSide H (S₀ : Set A) Z
  let T₀ := reachableSeparation (G := H) (A := (S₀ : Set A)) Z
  have hAexists : ∃ v ∈ (S₀ : Set A), v ∉ Z := by
    obtain ⟨v, hv, hvZ⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    exact ⟨v, hv, hvZ⟩
  have hBexists : ∃ v ∈ (X₀ : Set A), v ∉ Z := by
    obtain ⟨v, hv, hvZ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show Z.card < X₀.card by omega)
    exact ⟨v, hv, hvZ⟩
  have hT₀ : T₀.Nontrivial := reachableSeparation_nontrivial hZ.1 hAexists hBexists
  have hsep : R.separator ⊆ T₀.right.image Subtype.val := by
    intro v hv
    let x : A := ⟨v, hXA hv⟩
    have hxX : x ∈ X₀ := Finset.mem_subtype.mpr hv
    have hxU : x ∉ U := not_mem_reachableSide_of_end hZ.1 hxX
    have hxR : x ∈ T₀.right := by
      change x ∈ U.toFinsetᶜ
      simpa only [Finset.mem_compl, Set.mem_toFinset] using hxU
    exact Finset.mem_image.mpr ⟨x, hxR, rfl⟩
  let T := R.extendFar T₀ hsep
  have hT : T.Nontrivial := R.extendFar_nontrivial T₀ hsep hT₀
  have hTrooted : S ⊆ T.left := by
    intro v hv
    let x : A := ⟨v, hSA hv⟩
    have hxS : x ∈ S₀ := Finset.mem_subtype.mpr hv
    have hxL : x ∈ T₀.left := reachableSeparation_rooted Z Set.Subset.rfl hxS
    exact Finset.mem_image.mpr ⟨x, hxL, rfl⟩
  have hsep₀ : T₀.separator = Z := reachableSeparation_separator Z
  have hsepT : T.separator = Z.image Subtype.val := by
    calc
      _ = T₀.separator.image Subtype.val := R.extendFar_separator T₀ hsep
      _ = _ := congrArg (fun F : Finset A => F.image Subtype.val) hsep₀
  have hTorder : T.order < S.card := by
    change T.separator.card < S.card
    rw [hsepT, Finset.card_image_of_injective _ Subtype.val_injective]
    exact hsmall.trans_eq hScard
  obtain ⟨Q, hQstrict, hQavoid⟩ := hZ.has_tails_avoiding_reachable_side
  have hBL : (R.right : Set V) ⊆ (T.right : Set V) :=
    fun _ hv => Finset.mem_union_left _ hv
  have hpaths : ∀ i, (liftInducedPath (Q.path i)).vertices ⊆ (T.right : Set V) := by
    intro i v hv
    rw [liftInducedPath_vertices] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have hxU : x ∉ U := hQavoid ⟨i, hx⟩
    have hxR : x ∈ T₀.right := by
      change x ∈ U.toFinsetᶜ
      simpa only [Finset.mem_compl, Set.mem_toFinset] using hxU
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hxR, rfl⟩)
  have hgoodfar : GoodWithin G (T.right : Set V) (Z.image Subtype.val) a s :=
    goodWithin_of_rigid_induced_system R hs hrigid Z Q hQstrict (T.right : Set V) hBL hpaths
  have hTrigid : Rigid T a s := by
    unfold Rigid
    rw [hsepT]
    exact good_induced_of_goodWithin hs hgoodfar
  exact ⟨T, hT, hTrooted, hTorder, hTrigid, R.extendFar_left_card_lt T₀ hsep hT₀⟩

end HadwigerConstant.Knitting
