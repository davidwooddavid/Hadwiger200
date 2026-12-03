import HadwigerConstant.Knitting.LRYNonempty

/-!
# The complement has at least six vertices in Liu--Rolek--Yu

An outside minimum degree of two first gives at least three outside
vertices. Distinct nonadjacent outside vertices force at least four.
When there are at most five, their two outside neighbour sets intersect.
The resulting walk uses at most three outside vertices and contradicts
the actual proper-partial-knit minimum.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I]
  {G : SimpleGraph V} {groups : I → Finset V}

namespace SmallComplement

/-- Distinct nonadjacent ends are absent from either restricted neighbourhood. -/
lemma restricted_neighbors_subset {Z : Finset V} {u v : V} (hnadj : ¬ G.Adj u v) :
    G.neighborFinset u ∩ Z ⊆ Z \ {u, v} := by
  intro a ha
  obtain ⟨haN, haZ⟩ := Finset.mem_inter.mp ha
  have hua := (G.mem_neighborFinset u a).mp haN
  refine Finset.mem_sdiff.mpr ⟨haZ, ?_⟩
  intro ham
  rcases Finset.mem_insert.mp ham with hau | hav
  · exact hua.ne hau.symm
  · exact hnadj (Finset.mem_singleton.mp hav ▸ hua)

omit [Fintype V] in
lemma complement_pair_card {Z : Finset V} {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v) :
    (Z \ {u, v}).card + 2 = Z.card := by
  have hsub : ({u, v} : Finset V) ⊆ Z := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hu
    · exact Finset.mem_singleton.mp ha ▸ hv
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rwa [Finset.card_pair hne] at h

lemma at_least_four {Z : Finset V} {u v : V} (hu : u ∈ Z) (hv : v ∈ Z)
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hdegree : 2 ≤ (G.neighborFinset u ∩ Z).card) :
    4 ≤ Z.card := by
  have hsub := Finset.card_le_card (restricted_neighbors_subset (Z := Z) hnadj)
  have hc := complement_pair_card hu hv hne
  omega

lemma common_neighbor {Z : Finset V} (hZ : Z.card ≤ 5) {u v : V}
    (hu : u ∈ Z) (hv : v ∈ Z) (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hdu : 2 ≤ (G.neighborFinset u ∩ Z).card) (hdv : 2 ≤ (G.neighborFinset v ∩ Z).card) :
    ∃ w ∈ Z, G.Adj u w ∧ G.Adj w v := by
  let A := G.neighborFinset u ∩ Z
  let B := G.neighborFinset v ∩ Z
  have hsub : A ∪ B ⊆ Z \ {u, v} := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact restricted_neighbors_subset hnadj ha
    · have hh := restricted_neighbors_subset (Z := Z) (fun h => hnadj h.symm) ha
      simpa only [Finset.pair_comm] using hh
  have hc := Finset.card_le_card hsub
  have hpair := complement_pair_card hu hv hne
  have hsum := Finset.card_union_add_card_inter A B
  have hpos : 0 < (A ∩ B).card := by
    change 2 ≤ A.card at hdu
    change 2 ≤ B.card at hdv
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  obtain ⟨hwA, hwB⟩ := Finset.mem_inter.mp hw
  obtain ⟨hwu, hwZ⟩ := Finset.mem_inter.mp hwA
  have hwv := (Finset.mem_inter.mp hwB).1
  exact ⟨w, hwZ, (G.mem_neighborFinset u w).mp hwu, ((G.mem_neighborFinset v w).mp hwv).symm⟩

end SmallComplement
namespace IsExtremal

variable {C : Configuration G groups} (hC : IsExtremal C)
include hC

/-- Lemma 4 of the primary proof, with the actual minimum-degree and
proper-forest hypotheses and no assumed short-path obstruction. -/
theorem outside_size_at_least_six (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2) :
    6 ≤ (Finset.univ \ C.forest.vertices).card := by
  let Z := Finset.univ \ C.forest.vertices
  have hZ₃ : 3 ≤ Z.card := C.outside_size_at_least_three k hk hn hdegree
  obtain ⟨u, hu⟩ := hC.first_left_nonempty k hk (by omega) hdegree
  obtain ⟨v, hv⟩ := hC.first_right_nonempty k hk hn hdegree
  obtain ⟨hxu, huF⟩ := (C.mem_first C.x u).mp hu
  obtain ⟨hyv, hvF⟩ := (C.mem_first C.y v).mp hv
  have huZ : u ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huF⟩
  have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvF⟩
  have hneigh (a : V) : G.neighborFinset a ∩ Z = G.neighborFinset a \ C.forest.vertices := by
    ext b
    simp [Z]
  have hdu : 2 ≤ (G.neighborFinset u ∩ Z).card := by
    rw [hneigh]
    exact C.outside_neighbors_at_least_two k hk hn hdegree u huF
  have hdv : 2 ≤ (G.neighborFinset v ∩ Z).card := by
    rw [hneigh]
    exact C.outside_neighbors_at_least_two k hk hn hdegree v hvF
  by_contra hlarge
  change ¬ 6 ≤ Z.card at hlarge
  have hZ₅ : Z.card ≤ 5 := by omega
  by_cases huv : u = v
  · subst v
    apply C.no_external_connector hxu hyv (SimpleGraph.Walk.nil : G.Walk u u)
    · intro z hz
      exact (SimpleGraph.Walk.mem_support_nil_iff.mp hz) ▸ huF
    · simpa using (show 1 < Z.card by omega)
  by_cases hadj : G.Adj u v
  · let p : G.Walk u v := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
    apply C.no_external_connector hxu hyv p
    · intro z hz
      have hz' : z = u ∨ z = v := by simpa [p] using hz
      rcases hz' with rfl | rfl
      · exact huF
      · exact hvF
    · have hsub : p.support.toFinset ⊆ ({u, v} : Finset V) := by
        intro z hz
        simpa [p] using hz
      have hc := (Finset.card_le_card hsub).trans Finset.card_le_two
      change p.support.toFinset.card < Z.card
      omega
  have hZ₄ := SmallComplement.at_least_four huZ hvZ huv hadj hdu
  obtain ⟨w, hwZ, huw, hwv⟩ := SmallComplement.common_neighbor hZ₅ huZ hvZ huv hadj hdu hdv
  have hwF := (Finset.mem_sdiff.mp hwZ).2
  let p : G.Walk u v := SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv SimpleGraph.Walk.nil)
  apply C.no_external_connector hxu hyv p
  · intro z hz
    have hz' : z = u ∨ z = w ∨ z = v := by simpa [p] using hz
    rcases hz' with rfl | rfl | rfl
    · exact huF
    · exact hwF
    · exact hvF
  · have hsub : p.support.toFinset ⊆ ({u, w, v} : Finset V) := by
      intro z hz
      simpa [p] using hz
    have hc := (Finset.card_le_card hsub).trans Finset.card_le_three
    change p.support.toFinset.card < Z.card
    omega

end IsExtremal
end HadwigerConstant.Knitting.LRY
