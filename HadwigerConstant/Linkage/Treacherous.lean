import HadwigerConstant.Linkage.Optimal

/-! # The literal treacherous vertices of the Thomas--Wollan proof -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- Source treachery with the unique exterior neighbour named. The
internal vertex and its two path neighbours are actual recorded positions. -/
def Treacherous (L : Partial G ends bound) (i : Fin k) (u v : V) : Prop :=
  ∃ (j : Fin k) (p : GraphPath G), L.route j = some p ∧
    ∃ a : ℕ, a + 2 ≤ p.length ∧ u = p.walk.getVert (a + 1) ∧
      v ∈ L.side i true ∧ G.Adj v u ∧ G.Adj v (p.walk.getVert a) ∧
      G.Adj v (p.walk.getVert (a + 2)) ∧
      ∀ w ∈ L.side i true, G.Adj u w → w = v

lemma Treacherous.side {u v : V} (h : L.Treacherous i u v) : v ∈ L.side i true := by
  obtain ⟨j, p, hp, a, ha, hu, hv, hadj, hl, hr, huniq⟩ := h
  exact hv

lemma Treacherous.adjacent {u v : V} (h : L.Treacherous i u v) : G.Adj v u := by
  obtain ⟨j, p, hp, a, ha, hu, hv, hadj, hl, hr, huniq⟩ := h
  exact hadj

lemma Treacherous.internal {u v : V} (h : L.Treacherous i u v) : u ∈ L.vertices := by
  obtain ⟨j, p, hp, a, ha, rfl, hv, hadj, hl, hr, huniq⟩ := h
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_univ _, ?_⟩
  rw [branch_some j p hp]
  exact List.mem_toFinset.mpr (p.walk.getVert_mem_support _)

omit [Fintype V] in
lemma route_owner_eq_of_shared {j l : Fin k} {p q : GraphPath G}
    (hp : L.route j = some p) (hq : L.route l = some q) {u : V}
    (hup : u ∈ p.vertices) (huq : u ∈ q.vertices) : j = l := by
  by_contra hjl
  have hB : u ∈ L.branch j := by
    rw [branch_some j p hp]
    exact List.mem_toFinset.mpr hup
  have hC : u ∈ L.branch l := by
    rw [branch_some l q hq]
    exact List.mem_toFinset.mpr huq
  exact Finset.disjoint_left.mp (L.disjoint hjl) hB hC

/-- Full TW Claim4.15. A flip at any other exterior vertex cannot touch
an actual treacherous vertex anywhere in its three-vertex base. -/
theorem IsOptimal.treacherous_not_in_other_base (hL : L.IsOptimal i)
    (hsmall : (L.side i false).card ≤ (L.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {u v : V} (htr : L.Treacherous i u v) (w : V) (hw : w ∉ L.vertices)
    (hwSide : w ∈ L.side i false ∪ L.side i true) (hwv : w ≠ v)
    (l : Fin k) (q : GraphPath G) (hq : L.route l = some q)
    (d : ℕ) (hd : d + 2 ≤ q.length) (hql : G.Adj w (q.walk.getVert d))
    (hqm : G.Adj w (q.walk.getVert (d + 1))) (hqr : G.Adj w (q.walk.getVert (d + 2))) :
    u ∉ ({q.walk.getVert d, q.walk.getVert (d + 1), q.walk.getVert (d + 2)} : Finset V) := by
  intro huBase
  obtain ⟨j, p, hp, a, ha, hu, hvT, hvu, hvl, hvr, huniq⟩ := htr
  have hwu : G.Adj w u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at huBase
    rcases huBase with heq | heq | heq
    · exact heq ▸ hql
    · exact heq ▸ hqm
    · exact heq ▸ hqr
  have hwS : w ∈ L.side i false := by
    rcases Finset.mem_union.mp hwSide with hwS | hwT
    · exact hwS
    · exact (hwv (huniq w hwT hwu.symm)).elim
  have hup : u ∈ p.vertices := hu.symm ▸ p.walk.getVert_mem_support (a + 1)
  have huq : u ∈ q.vertices := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at huBase
    rcases huBase with rfl | rfl | rfl <;> exact q.walk.getVert_mem_support _
  have hjl : j = l := route_owner_eq_of_shared hp hq hup huq
  subst l
  have hpq : p = q := Option.some.inj (hp.symm.trans hq)
  subst q
  have hvmid : G.Adj v (p.walk.getVert (d + 1)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at huBase
    rcases huBase with heq | heq | heq
    · have hidx : a + 1 = d := p.simple.getVert_injOn (by change a + 1 ≤ p.length; omega)
        (by change d ≤ p.length; omega) (hu.symm.trans heq)
      have heq' : d + 1 = a + 2 := by omega
      exact heq'.symm ▸ hvr
    · exact heq ▸ hvu
    · have hidx : a + 1 = d + 2 := p.simple.getVert_injOn (by change a + 1 ≤ p.length; omega)
        (by change d + 2 ≤ p.length; omega) (hu.symm.trans heq)
      have heq' : d + 1 = a := by omega
      exact heq'.symm ▸ hvl
  have hproper := hL.flip_proper hbound hinj horder hdegree false hsmall j p hq w hw d hd hql hqm hqr hwS
  let K := flip hL.minimum j p hq w hw d hd hql hqr
  have hK : K.IsMinimum := flip_minimum hL.minimum j p hq w hw d hd hql hqr
  have hiK : K.route i = none := flip_unresolved hL.minimum j p hq w hw d hd hql hqr i hL.unresolved
  have hmidS : p.walk.getVert (d + 1) ∈ K.side i false :=
    (hL.minimum.flip_sides hbound hinj horder hdegree i hL.unresolved j p hq w hw d hd hql hqm hqr false).2.mpr hproper
  have hsame := (hL.minimum.flip_sides hbound hinj horder hdegree i hL.unresolved j p hq w hw d hd hql hqm hqr true).1
  have hvKeep : v ∈ K.side i true := Finset.mem_of_mem_erase (hsame.symm ▸
    Finset.mem_erase.mpr ⟨fun he => hwv he.symm, hvT⟩)
  exact (hK.sides_disjoint_anticomplete hbound i hiK).2 _ hmidS _ hvKeep hvmid.symm

end HadwigerConstant.Linkage.ThomasWollan.Partial
