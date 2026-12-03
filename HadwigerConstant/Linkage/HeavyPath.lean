import HadwigerConstant.Linkage.FirstExchange

/-! # The literal finite heavy-path cases in TW Claim4.10 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

omit [Fintype V] [DecidableEq V] in
private lemma position_ne_position (p : GraphPath G) (a b : ℕ) (ha : a ≤ p.length) (hb : b ≤ p.length)
    (hab : a ≠ b) : p.walk.getVert a ≠ p.walk.getVert b :=
  fun h => hab (p.simple.getVert_injOn ha hb h)

/-- The six-vertex two-internal-vertex exchange. The displayed index
alternative is checked by the four literal cases in the next theorem. -/
lemma NoBothSides.no_two_internal_heavy_connector (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i j : Fin k) (hij : i ≠ j) (hi : L.route i = none) (hS : L.side i false = ∅)
    (p : GraphPath G) (hp : L.route j = some p) (hplen : p.length = 5)
    (v : V) (hvT : v ∈ L.side i true) (m n : ℕ)
    (hm0 : 1 ≤ m) (hm : m < p.length) (hn0 : 1 ≤ n) (hn : n < p.length)
    (hsi : G.Adj (ends i false) (p.walk.getVert m))
    (hmn : G.Adj (p.walk.getVert m) (p.walk.getVert n)) (hnv : G.Adj (p.walk.getVert n) v)
    (hindices : ((1 ≠ m ∧ 1 ≠ n) ∧ (4 ≠ m ∧ 4 ≠ n)) ∨
      ∃ r : ℕ, 2 ≤ r ∧ r ≤ 3 ∧ r ≠ m ∧ r ≠ n ∧ G.Adj (ends i false) (p.walk.getVert r)) : False := by
  obtain ⟨w, hwlen, hwclean, hwfoot⟩ := two_internal_connector L i j v hvT
    (p.walk.getVert m) (p.walk.getVert n) (position_mem_branch j p hp m) (position_mem_branch j p hp n)
    (position_ne_start j p hp m hm0 hm.le) (position_ne_finish j p hp m hm)
    (position_ne_start j p hp n hn0 hn.le) (position_ne_finish j p hp n hn) hsi hmn hnv
  let U : Finset V := {p.walk.getVert m, p.walk.getVert n}
  have hfoot : L.SwapFootprint i U w := by
    intro x hx hxL
    rcases hwfoot x hx hxL with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Finset.mem_insert.mpr (Or.inl h)))
    · exact Or.inr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
  have avoid (r : ℕ) (hr : r ≤ p.length) (hrm : r ≠ m) (hrn : r ≠ n) : p.walk.getVert r ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨position_ne_position p r m hr hm.le hrm, position_ne_position p r n hr hn.le hrn⟩
  rcases hindices with ⟨h1, h4⟩ | ⟨r, hr2, hr3, hrm, hrn, hsr⟩
  · have hlast : p.length - 1 = 4 := by omega
    exact hNoBoth.no_exchange_avoiding_near_ends hL hinj i j hij hi p hp (by omega) w
      (by omega) hwclean U hfoot (avoid 1 (by omega) h1.1 h1.2)
      (hlast.symm ▸ avoid 4 (by omega) h4.1 h4.2)
  · exact hNoBoth.no_exchange_missing_central hL hupper hbound hinj horder hdegree i j hij hi hS p hp
      (by omega) w (by omega) hwclean U hfoot r hr2 (by omega) (avoid r (by omega) hrm hrn) hsr

/-- The heavy-path case of source Claim4.10. Five neighbours of s_i on
one resolved path forbid two neighbours there for any exterior T-vertex
under the global no-two-sides assumption. -/
theorem NoBothSides.heavy_path_neighbor_bound (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (hS : L.side i false = ∅)
    (v : V) (hvT : v ∈ L.side i true) (j : Fin k)
    (hfive : 5 ≤ (G.neighborFinset (ends i false) ∩ L.branch j).card) :
    (G.neighborFinset v ∩ L.branch j).card ≤ 1 := by
  by_contra htwo
  have hv : v ∉ L.vertices := L.side_outside i true hvT
  obtain ⟨p, hp⟩ : ∃ p : GraphPath G, L.route j = some p := by
    cases hp : L.route j with
    | none =>
      have hb : (G.neighborFinset (ends i false) ∩ L.branch j).card ≤ 2 := by
        apply (Finset.card_le_card Finset.inter_subset_right).trans
        simp only [branch, hp, routeSupport]
        exact (Finset.card_insert_le _ _).trans (by simp)
      omega
    | some p => exact ⟨p, rfl⟩
  have hij : i ≠ j := by intro h; subst j; rw [hi] at hp; cases hp
  have hplen4 : 4 ≤ p.length := five_neighbors_length_lower j p hp (ends i false) hfive
  have hplen5 : p.length ≤ 5 := (L.length j p hp).trans hupper
  have htwoOn : 2 ≤ (p.neighborsOn v).card := by
    have heq : G.neighborFinset v ∩ L.branch j = p.neighborsOn v := by
      ext x
      rw [branch_some j p hp]
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
        GraphPath.neighborsOn, Finset.mem_filter]
      exact and_comm
    rw [← heq]
    omega
  obtain ⟨n, hn0, hn, hvn⟩ := hL.exists_internal_neighbor j p hp v hv (by omega) htwoOn
  by_cases hsin : G.Adj (ends i false) (p.walk.getVert n)
  · obtain ⟨w, hwlen, hwclean, hwfoot⟩ := one_internal_connector L i j v hvT (p.walk.getVert n)
      (position_mem_branch j p hp n) (position_ne_start j p hp n hn0 hn.le)
      (position_ne_finish j p hp n hn) hsin hvn.symm
    have hwplen : w.length ≤ p.length := by omega
    have hlength := hL.swap_walk_length_eq hinj i j hij hi p hp w hwplen hwclean
    have hp4 : p.length = 4 := by omega
    let U : Finset V := {p.walk.getVert n}
    have hfoot : L.SwapFootprint i U w := by
      intro x hx hxL
      rcases hwfoot x hx hxL with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mpr h))
    by_cases hn2 : n = 2
    · have hlast : p.length - 1 = 3 := by omega
      apply hNoBoth.no_exchange_avoiding_near_ends hL hinj i j hij hi p hp (by omega) w hwplen hwclean U hfoot
      · exact fun h => position_ne_position p 1 n (by omega) hn.le (by omega) (Finset.mem_singleton.mp h)
      · rw [hlast]
        exact fun h => position_ne_position p 3 n (by omega) hn.le (by omega) (Finset.mem_singleton.mp h)
    · apply hNoBoth.no_exchange_missing_central hL hupper hbound hinj horder hdegree i j hij hi hS p hp hplen4
        w hwplen hwclean U hfoot 2 (by omega) (by omega)
      · exact fun h => position_ne_position p 2 n (by omega) hn.le (fun he => hn2 he.symm) (Finset.mem_singleton.mp h)
      · exact five_neighbors_on_four j p hp (ends i false) hfive hp4 2
  · obtain ⟨hp5, hother⟩ := five_neighbors_missing_one hupper j p hp (ends i false) hfive n hn.le hsin
    have hn1 : n ≤ 4 := by omega
    interval_cases n
    · have hadj : G.Adj (p.walk.getVert 2) (p.walk.getVert 1) :=
        (p.walk.adj_getVert_succ (i := 1) (by change 1 < p.length; omega)).symm
      exact hNoBoth.no_two_internal_heavy_connector hL hupper hbound hinj horder hdegree i j hij hi hS p hp hp5 v hvT 2 1
        (by omega) (by omega) (by omega) (by omega) (hother 2 (by omega) (by omega)) hadj hvn.symm
        (Or.inr ⟨3, by omega, by omega, by omega, by omega, hother 3 (by omega) (by omega)⟩)
    · have hadj : G.Adj (p.walk.getVert 3) (p.walk.getVert 2) :=
        (p.walk.adj_getVert_succ (i := 2) (by change 2 < p.length; omega)).symm
      exact hNoBoth.no_two_internal_heavy_connector hL hupper hbound hinj horder hdegree i j hij hi hS p hp hp5 v hvT 3 2
        (by omega) (by omega) (by omega) (by omega) (hother 3 (by omega) (by omega)) hadj hvn.symm
        (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    · have hadj : G.Adj (p.walk.getVert 2) (p.walk.getVert 3) :=
        p.walk.adj_getVert_succ (i := 2) (by change 2 < p.length; omega)
      exact hNoBoth.no_two_internal_heavy_connector hL hupper hbound hinj horder hdegree i j hij hi hS p hp hp5 v hvT 2 3
        (by omega) (by omega) (by omega) (by omega) (hother 2 (by omega) (by omega)) hadj hvn.symm
        (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
    · have hadj : G.Adj (p.walk.getVert 3) (p.walk.getVert 4) :=
        p.walk.adj_getVert_succ (i := 3) (by change 3 < p.length; omega)
      exact hNoBoth.no_two_internal_heavy_connector hL hupper hbound hinj horder hdegree i j hij hi hS p hp hp5 v hvT 3 4
        (by omega) (by omega) (by omega) (by omega) (hother 3 (by omega) (by omega)) hadj hvn.symm
        (Or.inr ⟨2, by omega, by omega, by omega, by omega, hother 2 (by omega) (by omega)⟩)

end HadwigerConstant.Linkage.ThomasWollan.Partial
