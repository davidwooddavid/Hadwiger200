import HadwigerConstant.Linkage.EndpointTotals

/-!
# The full five-neighbour assertion in Thomas--Wollan Claim4.3

The final union count omits a separate singleton v, because v may belong
to the first-neighbourhood union. The exact unresolved-pair saving two
proved above more than compensates and gives the cited bound uniformly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

noncomputable def firstNeighbors (L : Partial G ends bound) (i : Fin k) (b : Bool) : Finset V :=
  G.neighborFinset (ends i b) \ L.vertices

lemma IsMinimum.firstNeighbors_disjoint (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (i : Fin k) (hi : L.route i = none) : Disjoint (L.firstNeighbors i false) (L.firstNeighbors i true) := by
  apply Finset.disjoint_left.mpr
  intro v hs ht
  obtain ⟨hvs, hv⟩ := Finset.mem_sdiff.mp hs
  obtain ⟨hvt, _⟩ := Finset.mem_sdiff.mp ht
  exact hL.no_common_unresolved hbound i hi v hv
    ⟨((G.mem_neighborFinset _ _).mp hvs).symm, ((G.mem_neighborFinset _ _).mp hvt).symm⟩

lemma degree_split (L : Partial G ends bound) (v : V) :
    (G.neighborFinset v \ L.vertices).card + (G.neighborFinset v ∩ L.vertices).card = G.degree v := by
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
    Finset.card_sdiff_add_card_inter (G.neighborFinset v) L.vertices

lemma IsMinimum.firstNeighbors_union_lower (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (hdegree : ∀ v, 5 * k ≤ G.degree v) (i : Fin k) (hi : L.route i = none)
    (v : V) (hv : v ∉ L.vertices) :
    8 * k + 4 ≤ L.vertices.card + (L.exceptionalThree i).card +
      (L.firstNeighbors i false ∪ L.firstNeighbors i true).card := by
  have hs := L.degree_split (ends i false)
  have ht := L.degree_split (ends i true)
  have hds := hdegree (ends i false)
  have hdt := hdegree (ends i true)
  have hU := Finset.card_union_of_disjoint (hL.firstNeighbors_disjoint hbound i hi)
  have hends := hL.endpoint_total hbound hinj i hi v hv
  change _ + _ + 4 ≤ L.vertices.card + 2 * k + (L.exceptionalThree i).card at hends
  change (L.firstNeighbors i false).card + _ = _ at hs
  change (L.firstNeighbors i true).card + _ = _ at ht
  omega

lemma union_overlap_count (B U N : Finset V) (hBU : Disjoint B U) (hBN : Disjoint B N) :
    B.card + U.card + N.card ≤ Fintype.card V + (U ∩ N).card := by
  have hd : Disjoint B (U ∪ N) := Finset.disjoint_union_right.mpr ⟨hBU, hBN⟩
  have hcard := Finset.card_le_univ (B ∪ (U ∪ N))
  rw [Finset.card_union_of_disjoint hd] at hcard
  have hu := Finset.card_inter_add_card_union U N
  omega

/-- The exact conclusion of source Claim4.3. The proof explicitly repairs
the source's singleton overlap when v is itself a first neighbour. -/
theorem IsMinimum.first_neighborhood_five (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (v : V) (hv : v ∉ L.vertices) :
    5 ≤ (G.neighborFinset v ∩ (L.firstNeighbors i false ∪ L.firstNeighbors i true)).card := by
  let B := L.vertices
  let U := L.firstNeighbors i false ∪ L.firstNeighbors i true
  let N := G.neighborFinset v \ B
  have hBU : Disjoint B U := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxU
    rcases Finset.mem_union.mp hxU with hx | hx
    · exact (Finset.mem_sdiff.mp hx).2 hxB
    · exact (Finset.mem_sdiff.mp hx).2 hxB
  have hBN : Disjoint B N := by
    apply Finset.disjoint_left.mpr
    intro x hxB hxN
    exact (Finset.mem_sdiff.mp hxN).2 hxB
  have hcount := union_overlap_count B U N hBU hBN
  have hU := hL.firstNeighbors_union_lower hbound hinj hdegree i hi v hv
  change 8 * k + 4 ≤ B.card + (L.exceptionalThree i).card + U.card at hU
  have hinside := hL.refined_exterior_neighbor_bound hbound hinj i hi v hv
  have hsplit := L.degree_split v
  have hd := hdegree v
  have hN : 2 * k + (L.exceptionalThree i).card + 2 ≤ N.card := by
    change N.card + (G.neighborFinset v ∩ L.vertices).card = G.degree v at hsplit
    omega
  have heq : U ∩ N = G.neighborFinset v ∩ U := by
    ext x
    simp only [N, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hxU, hxN, _⟩; exact ⟨hxN, hxU⟩
    · rintro ⟨hxN, hxU⟩
      exact ⟨hxU, hxN, fun hxB => Finset.disjoint_left.mp hBU hxB hxU⟩
  rw [heq] at hcount
  change 5 ≤ (G.neighborFinset v ∩ U).card
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
