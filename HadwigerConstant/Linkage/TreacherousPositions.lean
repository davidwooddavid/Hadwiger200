import HadwigerConstant.Linkage.RestrictedDegree
import HadwigerConstant.Combinatorics.FourPositions

/-! # The two-treacherous-vertices bound on each five-edge TW route -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- A treacherous vertex at an actual path position is internal, and
its named owner is adjacent to the preceding and following positions. -/
lemma Treacherous.at_position {u v : V} (htr : L.Treacherous i u v)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p) (n : ℕ)
    (hn : n ≤ p.length) (hu : u = p.walk.getVert n) :
    1 ≤ n ∧ n + 1 ≤ p.length ∧ G.Adj v (p.walk.getVert (n - 1)) ∧
      G.Adj v (p.walk.getVert (n + 1)) := by
  obtain ⟨l, q, hq, a, ha, huq, hv, hadj, hl, hr, huniq⟩ := htr
  have hjl : l = j := route_owner_eq_of_shared hq hp
    (huq.symm ▸ q.walk.getVert_mem_support _) (hu.symm ▸ p.walk.getVert_mem_support _)
  subst l
  have hqp : q = p := Option.some.inj (hq.symm.trans hp)
  subst q
  have hidx : a + 1 = n := p.simple.getVert_injOn (by change a + 1 ≤ p.length; omega) hn (huq.symm.trans hu)
  have hn1 : n - 1 = a := by omega
  have hnplus : n + 1 = a + 2 := by omega
  exact ⟨by omega, by omega, hn1.symm ▸ hl, hnplus.symm ▸ hr⟩

lemma IsMinimum.no_consecutive_treacherous (hL : L.IsMinimum)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (n : ℕ) (hn : n + 1 ≤ p.length) {v w : V}
    (htr : L.Treacherous i (p.walk.getVert n) v)
    (htr' : L.Treacherous i (p.walk.getVert (n + 1)) w) : False := by
  obtain ⟨hn1, hnNext, hvprev, hvnext⟩ := htr.at_position j p hp n (by omega) rfl
  obtain ⟨_, hnNext', hwprev, hwnext⟩ := htr'.at_position j p hp (n + 1) hn rfl
  have hvw : v = w := htr'.unique htr.side hvnext.symm
  have hwlast : G.Adj v (p.walk.getVert (n + 2)) := by
    simpa only [← hvw, Nat.add_assoc] using hwnext
  have hvout : v ∉ L.vertices := L.side_outside i true htr.side
  have hclose := hL.neighbor_positions_close j p hp v hvout (n - 1) (n + 2)
    (by omega) (by omega) hvprev hwlast
  omega

noncomputable def treacherousVertices (L : Partial G ends bound) (i : Fin k) : Finset V :=
  Finset.univ.filter (fun u => ∃ v, L.Treacherous i u v)

lemma mem_treacherousVertices {u : V} : u ∈ L.treacherousVertices i ↔ ∃ v, L.Treacherous i u v := by
  simp only [treacherousVertices, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def treacherousPositions (L : Partial G ends bound) (i : Fin k) (p : GraphPath G) : Finset ℕ :=
  (Finset.range (p.length + 1)).filter (fun n => p.walk.getVert n ∈ L.treacherousVertices i)

lemma IsMinimum.treacherous_positions_le_two (hL : L.IsMinimum) (hupper : bound ≤ 5)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p) :
    (L.treacherousPositions i p).card ≤ 2 := by
  apply Combinatorics.four_positions_card_le_two
  · intro n hn
    obtain ⟨hnR, hnT⟩ := Finset.mem_filter.mp hn
    have hnLen : n ≤ p.length := by have := Finset.mem_range.mp hnR; omega
    obtain ⟨v, htr⟩ := mem_treacherousVertices.mp hnT
    have hb := htr.at_position j p hp n hnLen rfl
    have hpLen := L.length j p hp
    omega
  · intro n hn hnnext
    obtain ⟨hnR, hnT⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnR', hnT'⟩ := Finset.mem_filter.mp hnnext
    have hnLen : n + 1 ≤ p.length := by have := Finset.mem_range.mp hnR'; omega
    obtain ⟨v, htr⟩ := mem_treacherousVertices.mp hnT
    obtain ⟨w, htr'⟩ := mem_treacherousVertices.mp hnT'
    exact hL.no_consecutive_treacherous j p hp n hnLen htr htr'

lemma treacherous_on_route_eq_image (L : Partial G ends bound) (i j : Fin k)
    (p : GraphPath G) (hp : L.route j = some p) :
    L.treacherousVertices i ∩ L.branch j = (L.treacherousPositions i p).image p.walk.getVert := by
  ext u
  constructor
  · intro hu
    obtain ⟨huT, huB⟩ := Finset.mem_inter.mp hu
    rw [branch_some j p hp] at huB
    obtain ⟨n, hnu, hnLen⟩ := p.walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp huB)
    apply Finset.mem_image.mpr
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, hnu⟩
    · change n ≤ p.length at hnLen
      omega
    · exact hnu.symm ▸ huT
  · intro hu
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hn).2, ?_⟩
    rw [branch_some j p hp]
    exact List.mem_toFinset.mpr (p.walk.getVert_mem_support _)

lemma IsMinimum.treacherous_on_branch_le_two (hL : L.IsMinimum) (hupper : bound ≤ 5) (j : Fin k) :
    (L.treacherousVertices i ∩ L.branch j).card ≤ 2 := by
  cases hp : L.route j with
  | some p =>
    rw [treacherous_on_route_eq_image L i j p hp]
    exact Finset.card_image_le.trans (hL.treacherous_positions_le_two hupper j p hp)
  | none =>
    have heq : L.treacherousVertices i ∩ L.branch j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨huT, huB⟩ := Finset.mem_inter.mp hu
      obtain ⟨v, l, p, hl, a, ha, huP, hv, hadj, hvl, hvr, huniq⟩ := mem_treacherousVertices.mp huT
      have huBl : u ∈ L.branch l := by
        rw [branch_some l p hl, huP]
        exact List.mem_toFinset.mpr (p.walk.getVert_mem_support _)
      have hjl : j = l := by
        by_contra hjl
        exact Finset.disjoint_left.mp (L.disjoint hjl) huB huBl
      subst l
      rw [hp] at hl
      cases hl
    rw [heq]
    norm_num

end HadwigerConstant.Linkage.ThomasWollan.Partial
