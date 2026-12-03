import HadwigerConstant.Linkage.FirstNeighborhoods
import HadwigerConstant.Linkage.PartialResolve

/-! # The actual residual sides in Thomas--Wollan Claims4.4--4.5 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

noncomputable def side (L : Partial G ends bound) (i : Fin k) (b : Bool) : Finset V :=
  (Finset.univ \ L.vertices).filter (fun v => v ∈ L.firstNeighbors i b ∨
    ∃ u ∈ L.firstNeighbors i b, G.Adj u v)

lemma mem_side (L : Partial G ends bound) (i : Fin k) (b : Bool) (v : V) :
    v ∈ L.side i b ↔ v ∉ L.vertices ∧
      (v ∈ L.firstNeighbors i b ∨ ∃ u ∈ L.firstNeighbors i b, G.Adj u v) := by
  simp only [side, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]

lemma side_outside (L : Partial G ends bound) (i : Fin k) (b : Bool) {v : V} (hv : v ∈ L.side i b) :
    v ∉ L.vertices := ((L.mem_side i b v).mp hv).1

lemma firstNeighbors_subset_side (L : Partial G ends bound) (i : Fin k) (b : Bool) :
    L.firstNeighbors i b ⊆ L.side i b := by
  intro v hv
  exact (L.mem_side i b v).mpr ⟨(Finset.mem_sdiff.mp hv).2, Or.inl hv⟩

/-- Every side vertex has the actual length-at-most-two route from its
named terminal, meeting the old partial linkage only at that terminal. -/
theorem side_walk (L : Partial G ends bound) (i : Fin k) (b : Bool) (v : V) (hv : v ∈ L.side i b) :
    ∃ w : G.Walk (ends i b) v, w.length ≤ 2 ∧
      ∀ x ∈ w.support, x ∈ L.vertices → x = ends i b := by
  obtain ⟨hvout, hv⟩ := (L.mem_side i b v).mp hv
  rcases hv with hv | ⟨u, hu, huv⟩
  · have hrootv : G.Adj (ends i b) v := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hv).1
    let w : G.Walk (ends i b) v := .cons hrootv .nil
    refine ⟨w, by simp [w], ?_⟩
    intro x hx hxL
    have hx' : x = ends i b ∨ x = v := by simpa [w] using hx
    rcases hx' with h | rfl
    · exact h
    · exact (hvout hxL).elim
  · have hrootu : G.Adj (ends i b) u := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hu).1
    have huout : u ∉ L.vertices := (Finset.mem_sdiff.mp hu).2
    let w : G.Walk (ends i b) v := .cons hrootu (.cons huv .nil)
    refine ⟨w, by simp [w], ?_⟩
    intro x hx hxL
    have hx' : x = ends i b ∨ x = u ∨ x = v := by simpa [w] using hx
    rcases hx' with h | rfl | rfl
    · exact h
    · exact (huout hxL).elim
    · exact (hvout hxL).elim

lemma IsMinimum.no_cross_sides (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (i : Fin k) (hi : L.route i = none) (v w : V) (hv : v ∈ L.side i false) (hw : w ∈ L.side i true) :
    ¬ (v = w ∨ G.Adj v w) := by
  obtain ⟨p, hp, hpclean⟩ := L.side_walk i false v hv
  obtain ⟨q, hq, hqclean⟩ := L.side_walk i true w hw
  have hqrev : ∀ x ∈ q.reverse.support, x ∈ L.vertices → x = ends i true := by
    intro x hx hxL
    exact hqclean x (by simpa using hx) hxL
  rintro (heq | hadj)
  · subst w
    let r := p.append q.reverse
    have hlen : r.length ≤ bound := by
      simp only [r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      omega
    apply hL.no_external_walk i hi r hlen
    intro x hx hxL
    simp only [r, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · exact Or.inl (hpclean x hx hxL)
    · exact Or.inr (hqrev x hx hxL)
  · let r := p.append (.cons hadj q.reverse)
    have hlen : r.length ≤ bound := by
      simp only [r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
      omega
    apply hL.no_external_walk i hi r hlen
    intro x hx hxL
    simp only [r, SimpleGraph.Walk.mem_support_append_iff] at hx
    rcases hx with hx | hx
    · exact Or.inl (hpclean x hx hxL)
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (L.side_outside i false hv hxL).elim
      · exact Or.inr (hqrev x hx hxL)

/-- The first two assertions of source Claim4.4. -/
theorem IsMinimum.sides_disjoint_anticomplete (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (i : Fin k) (hi : L.route i = none) :
    Disjoint (L.side i false) (L.side i true) ∧
      ∀ v ∈ L.side i false, ∀ w ∈ L.side i true, ¬ G.Adj v w := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro v hv hw
    exact hL.no_cross_sides hbound i hi v v hv hw (Or.inl rfl)
  · intro v hv w hw hadj
    exact hL.no_cross_sides hbound i hi v w hv hw (Or.inr hadj)

/-- The final assertion of source Claim4.4, with the actual first-neighbour
bound supplying an actual side witness for every residual vertex. -/
theorem IsMinimum.sides_cover (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) :
    L.side i false ∪ L.side i true = Finset.univ \ L.vertices := by
  ext v
  constructor
  · intro hv
    have hout : v ∉ L.vertices := by
      rcases Finset.mem_union.mp hv with hv | hv
      · exact L.side_outside i false hv
      · exact L.side_outside i true hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩
  · intro hv
    have hout := (Finset.mem_sdiff.mp hv).2
    have hm := hL.first_neighborhood_five (by omega) hinj horder hdegree i hi v hout
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v ∩
      (L.firstNeighbors i false ∪ L.firstNeighbors i true)).card by omega)
    obtain ⟨huN, huF⟩ := Finset.mem_inter.mp hu
    have huv := ((G.mem_neighborFinset v u).mp huN).symm
    rcases Finset.mem_union.mp huF with huS | huT
    · exact Finset.mem_union_left _ ((L.mem_side i false v).mpr ⟨hout, Or.inr ⟨u, huS, huv⟩⟩)
    · exact Finset.mem_union_right _ ((L.mem_side i true v).mpr ⟨hout, Or.inr ⟨u, huT, huv⟩⟩)

end HadwigerConstant.Linkage.ThomasWollan.Partial
