import HadwigerConstant.Linkage.SideClosures

/-! # Optimal TW partial linkages and proper flips on a smaller side -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k}

noncomputable def sideMinimum (L : Partial G ends bound) (i : Fin k) : ℕ :=
  min (L.side i false).card (L.side i true).card

/-- Source O1--O3 with the useful positive-side choice made explicit. -/
structure IsOptimal (L : Partial G ends bound) (i : Fin k) : Prop where
  minimum : L.IsMinimum
  unresolved : L.route i = none
  positive : 0 < L.sideMinimum i
  least : ∀ K : Partial G ends bound, ∀ j : Fin k, K.IsMinimum → K.route j = none →
    0 < K.sideMinimum j → L.sideMinimum i ≤ K.sideMinimum j

lemma sideMinimum_eq_small (L : Partial G ends bound) (i : Fin k) (b : Bool)
    (hsmall : (L.side i b).card ≤ (L.side i (!b)).card) :
    L.sideMinimum i = (L.side i b).card := by
  cases b
  · exact Nat.min_eq_left hsmall
  · exact Nat.min_eq_right hsmall

lemma IsOptimal.side_positive (hL : L.IsOptimal i) (b : Bool) : 0 < (L.side i b).card := by
  have h := hL.positive
  cases b
  · exact h.trans_le (Nat.min_le_left _ _)
  · exact h.trans_le (Nat.min_le_right _ _)

/-- The paper's optimal choice exists as soon as one minimum partial
linkage has an unresolved pair with both sides nonempty. -/
theorem exists_optimal
    (hex : ∃ L : Partial G ends bound, ∃ i : Fin k,
      L.IsMinimum ∧ L.route i = none ∧ 0 < L.sideMinimum i) :
    ∃ L : Partial G ends bound, ∃ i : Fin k, L.IsOptimal i := by
  let P : ℕ → Prop := fun n => ∃ L : Partial G ends bound, ∃ i : Fin k,
    L.IsMinimum ∧ L.route i = none ∧ 0 < L.sideMinimum i ∧ L.sideMinimum i = n
  have hP : ∃ n, P n := by
    obtain ⟨L, i, hL, hi, hpos⟩ := hex
    exact ⟨L.sideMinimum i, L, i, hL, hi, hpos, rfl⟩
  obtain ⟨L, i, hL, hi, hpos, heq⟩ := Nat.find_spec hP
  refine ⟨L, i, hL, hi, hpos, ?_⟩
  intro K j hK hj hKpos
  rw [heq]
  exact Nat.find_min' hP ⟨K, j, hK, hj, hKpos, rfl⟩

lemma Related.optimal (h : Related i L K) (hL : L.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) : K.IsOptimal i := by
  have heq : K.sideMinimum i = L.sideMinimum i := by
    unfold sideMinimum
    rw [h.side_cards hbound hinj horder hdegree false, h.side_cards hbound hinj horder hdegree true]
  refine ⟨h.target_minimum hL.minimum, h.target_unresolved hL.unresolved, ?_, ?_⟩
  · exact heq.symm ▸ hL.positive
  · intro J j hJ hj hpos
    exact heq.symm ▸ hL.least J j hJ hj hpos

/-- Full TW Claim4.11 for whichever side has smaller order. Every actual
flip whose new vertex belongs to that side is proper. -/
theorem IsOptimal.flip_proper (hL : L.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (b : Bool) (hsmall : (L.side i b).card ≤ (L.side i (!b)).card)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hl : G.Adj v (p.walk.getVert a)) (hm : G.Adj v (p.walk.getVert (a + 1)))
    (hr : G.Adj v (p.walk.getVert (a + 2))) (hvS : v ∈ L.side i b) :
    ∃ y ∈ (L.side i b).erase v, G.Adj (p.walk.getVert (a + 1)) y := by
  by_contra hnot
  let K := flip hL.minimum j p hp v hv a ha hl hr
  let u := p.walk.getVert (a + 1)
  have hK : K.IsMinimum := flip_minimum hL.minimum j p hp v hv a ha hl hr
  have hiK : K.route i = none := flip_unresolved hL.minimum j p hp v hv a ha hl hr i hL.unresolved
  have hflip := hL.minimum.flip_sides hbound hinj horder hdegree i hL.unresolved j p hp v hv a ha hl hm hr b
  have huNot : u ∉ K.side i b := fun hu => hnot (hflip.2.mp hu)
  have hsame : K.side i b = (L.side i b).erase v := by
    have hh := hflip.1
    rw [Finset.erase_eq_of_notMem huNot] at hh
    exact hh
  have hcard : (K.side i b).card + 1 = (L.side i b).card := by
    rw [hsame]
    exact Finset.card_erase_add_one hvS
  have hvNot : v ∉ L.side i (!b) := fun hh =>
    Finset.disjoint_left.mp (hL.minimum.side_disjoint_of_ne hbound i hL.unresolved (fun he => Bool.not_ne_self b he.symm)) hvS hh
  have hsameOther : (K.side i (!b)).erase u = L.side i (!b) := by
    have hh := (hL.minimum.flip_sides hbound hinj horder hdegree i hL.unresolved j p hp v hv a ha hl hm hr (!b)).1
    rw [Finset.erase_eq_of_notMem hvNot] at hh
    exact hh
  have hother : (L.side i (!b)).card ≤ (K.side i (!b)).card := by
    rw [← hsameOther]
    exact Finset.card_le_card (Finset.erase_subset _ _)
  have hlow : 2 * k + 3 ≤ (L.side i b).card :=
    hL.minimum.side_card_lower hbound hinj horder hdegree i hL.unresolved b
      (Finset.card_pos.mp (hL.side_positive b))
  have hposB : 0 < (K.side i b).card := by omega
  have hposOther : 0 < (K.side i (!b)).card := (hL.side_positive (!b)).trans_le hother
  have hposK : 0 < K.sideMinimum i := by
    cases b
    · exact lt_min hposB hposOther
    · exact lt_min hposOther hposB
  have hminK : K.sideMinimum i ≤ (K.side i b).card := by
    cases b
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_right _ _
  have hleast := hL.least K i hK hiK hposK
  rw [sideMinimum_eq_small L i b hsmall] at hleast
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
