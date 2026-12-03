import HadwigerConstant.Paths.WeightedSystems
import HadwigerConstant.Paths.WeightedShortcut

/-!
# Exterior neighbours of minimum-weight mixed paths

This is part(ii) of paper Lemma6.6. The shortcut keeps every prescribed
start and end. Four positive-cost neighbours give two distinct removed
positive-cost vertices, while the shortcut adds only one exterior vertex.
-/

set_option autoImplicit false
namespace HadwigerConstant.Paths.RelativeAugmentation.MixedSystem

open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T : Finset V} {a : ℕ}

/-- Replace one mixed path by a path on its old vertices and one exterior
vertex, keeping both of its actual endpoints. -/
noncomputable def reroute (P : MixedSystem G W C T a) (i : W ⊕ Fin a) (v : V)
    (hv : v ∉ P.vertices) (hvends : v ∉ W ∪ C ∪ T)
    (p : GraphPath G) (hp : p.vertices ⊆ (P.path i).vertices ∪ {v})
    (hstart : p.start = (P.path i).start) (hfinish : p.finish = (P.path i).finish) :
    MixedSystem G W C T a where
  path := Function.update P.path i p
  start_Z := by
    intro w
    by_cases h : Sum.inl w = i
    · rw [h, Function.update_self, hstart, ← h]
      exact P.start_Z w
    · simpa [Function.update_of_ne h] using P.start_Z w
  start_C := by
    intro j
    by_cases h : Sum.inr j = i
    · rw [h, Function.update_self, hstart, ← h]
      exact P.start_C j
    · simpa [Function.update_of_ne h] using P.start_C j
  finish_T := by
    intro j
    by_cases h : j = i
    · subst j
      simpa [hfinish] using P.finish_T i
    · simpa [Function.update_of_ne h] using P.finish_T j
  disjoint := by
    have hd (j : W ⊕ Fin a) (hji : j ≠ i) : Disjoint p.vertices (P.path j).vertices := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases hp hx with hx | hx
      · exact Set.disjoint_left.mp (P.disjoint hji.symm) hx hy
      · have heq : x = v := Set.mem_singleton_iff.mp hx
        subst x
        exact hv ⟨j, hy⟩
    intro j k hjk
    by_cases hj : j = i
    · subst j
      simpa [Function.update_of_ne hjk.symm] using hd k hjk.symm
    · by_cases hk : k = i
      · subst k
        simpa [Function.update_of_ne hj] using (hd j hj).symm
      · simpa [Function.update_of_ne hj, Function.update_of_ne hk] using P.disjoint hjk
  Z_only_start := by
    intro j x hx hxW
    by_cases h : j = i
    · subst j
      simp only [Function.update_self] at hx ⊢
      rcases hp hx with hx | hx
      · exact (P.Z_only_start i x hx hxW).trans hstart.symm
      · have heq : x = v := Set.mem_singleton_iff.mp hx
        subst x
        exact (hvends (Finset.mem_union_left _ (Finset.mem_union_left _ hxW))).elim
    · simpa [Function.update_of_ne h] using P.Z_only_start j x (by simpa [Function.update_of_ne h] using hx) hxW
  C_only_start := by
    intro j x hx hxC
    by_cases h : j = i
    · subst j
      simp only [Function.update_self] at hx ⊢
      rcases hp hx with hx | hx
      · exact (P.C_only_start i x hx hxC).trans hstart.symm
      · have heq : x = v := Set.mem_singleton_iff.mp hx
        subst x
        exact (hvends (Finset.mem_union_left _ (Finset.mem_union_right _ hxC))).elim
    · simpa [Function.update_of_ne h] using P.C_only_start j x (by simpa [Function.update_of_ne h] using hx) hxC
  T_only_finish := by
    intro j x hx hxT
    by_cases h : j = i
    · subst j
      simp only [Function.update_self] at hx ⊢
      rcases hp hx with hx | hx
      · exact (P.T_only_finish i x hx hxT).trans hfinish.symm
      · have heq : x = v := Set.mem_singleton_iff.mp hx
        subst x
        exact (hvends (Finset.mem_union_right _ hxT)).elim
    · simpa [Function.update_of_ne h] using P.T_only_finish j x (by simpa [Function.update_of_ne h] using hx) hxT

/-- If the new path omits two specified old vertices, the whole rerouted
system omits them. Other paths cannot contain either old vertex. -/
lemma reroute_vertexSet_subset (P : MixedSystem G W C T a) (i : W ⊕ Fin a) (v : V)
    (hv : v ∉ P.vertices) (hvends : v ∉ W ∪ C ∪ T)
    (p : GraphPath G) (hp : p.vertices ⊆ (P.path i).vertices ∪ {v})
    (hstart : p.start = (P.path i).start) (hfinish : p.finish = (P.path i).finish)
    (x y : V) (hx : x ∈ (P.path i).vertices) (hy : y ∈ (P.path i).vertices)
    (hpx : x ∉ p.vertices) (hpy : y ∉ p.vertices) :
    (P.reroute i v hv hvends p hp hstart hfinish).vertexSet ⊆
      insert v ((P.vertexSet.erase x).erase y) := by
  intro z hz
  obtain ⟨j, hj⟩ := (mem_vertexSet _ _).mp hz
  by_cases hji : j = i
  · subst j
    change z ∈ (Function.update P.path i p i).vertices at hj
    rw [Function.update_self] at hj
    rcases hp hj with hold | hnew
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_erase.mpr ⟨(fun heq => hpy (heq ▸ hj)),
        Finset.mem_erase.mpr ⟨(fun heq => hpx (heq ▸ hj)), (mem_vertexSet P _).mpr ⟨i, hold⟩⟩⟩
    · exact Finset.mem_insert.mpr (Or.inl (Set.mem_singleton_iff.mp hnew))
  · change z ∈ (Function.update P.path i p j).vertices at hj
    rw [Function.update_of_ne hji] at hj
    apply Finset.mem_insert_of_mem
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (mem_vertexSet P _).mpr ⟨j, hj⟩⟩⟩
    · intro heq
      subst z
      exact Set.disjoint_left.mp (P.disjoint hji) hj hy
    · intro heq
      subst z
      exact Set.disjoint_left.mp (P.disjoint hji) hj hx

/-- Removing two distinct positive-cost old vertices and adding at most
one vertex strictly decreases the exact minimum-weight objective. -/
lemma weight_reroute_lt (P : MixedSystem G W C T a) (K : Finset V)
    (i : W ⊕ Fin a) (v : V) (hv : v ∉ P.vertices) (hvends : v ∉ W ∪ C ∪ T)
    (p : GraphPath G) (hp : p.vertices ⊆ (P.path i).vertices ∪ {v})
    (hstart : p.start = (P.path i).start) (hfinish : p.finish = (P.path i).finish)
    (x y : V) (hx : x ∈ (P.path i).vertices) (hy : y ∈ (P.path i).vertices)
    (hxy : x ≠ y) (hxK : x ∉ K) (hyK : y ∉ K)
    (hpx : x ∉ p.vertices) (hpy : y ∉ p.vertices) :
    (P.reroute i v hv hvends p hp hstart hfinish).weight K < P.weight K := by
  let old := P.vertexSet \ K
  have hxold : x ∈ old := Finset.mem_sdiff.mpr ⟨(mem_vertexSet P _).mpr ⟨i, hx⟩, hxK⟩
  have hyold : y ∈ old.erase x := Finset.mem_erase.mpr
    ⟨hxy.symm, Finset.mem_sdiff.mpr ⟨(mem_vertexSet P _).mpr ⟨i, hy⟩, hyK⟩⟩
  have hsub : (P.reroute i v hv hvends p hp hstart hfinish).vertexSet \ K ⊆
      insert v ((old.erase x).erase y) := by
    intro z hz
    obtain ⟨hzP, hzK⟩ := Finset.mem_sdiff.mp hz
    have h := P.reroute_vertexSet_subset i v hv hvends p hp hstart hfinish x y hx hy hpx hpy hzP
    rcases Finset.mem_insert.mp h with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · obtain ⟨hzy, h⟩ := Finset.mem_erase.mp h
      obtain ⟨hzx, h⟩ := Finset.mem_erase.mp h
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy,
        Finset.mem_erase.mpr ⟨hzx, Finset.mem_sdiff.mpr ⟨h, hzK⟩⟩⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le v ((old.erase x).erase y))
  have hc1 := Finset.card_erase_add_one hxold
  have hc2 := Finset.card_erase_add_one hyold
  change (P.reroute i v hv hvends p hp hstart hfinish).weight K ≤ _ at hle
  change (old.erase x).card + 1 = P.weight K at hc1
  omega

/-- Part(ii) of paper Lemma6.6: an exterior vertex has at most three
neighbours outside K on each path of a minimum-weight mixed system. -/
theorem IsMinimumWeight.positive_neighborsOn_le_three
    (P : MixedSystem G W C T a) (K : Finset V) (hP : P.IsMinimumWeight K)
    (hW : W ⊆ K) (hT : T ⊆ K) (v : V)
    (hvP : v ∉ P.vertices) (hvK : v ∉ K) (hvC : v ∉ C) (i : W ⊕ Fin a) :
    (((P.path i).neighborsOn v) \ K).card ≤ 3 := by
  by_contra hmany
  let p := P.path i
  change ¬ ((p.neighborsOn v) \ K).card ≤ 3 at hmany
  let S := (p.neighborPositions v).filter (fun n => p.walk.getVert n ∉ K)
  have himage : (p.neighborsOn v) \ K = S.image p.walk.getVert := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxN, hxK⟩ := Finset.mem_sdiff.mp hx
      rw [p.neighborsOn_eq_image v] at hxN
      obtain ⟨n, hn, heq⟩ := Finset.mem_image.mp hxN
      exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, heq ▸ hxK⟩, heq⟩
    · intro hx
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hnN, hnK⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_sdiff.mpr ⟨?_, hnK⟩
      rw [p.neighborsOn_eq_image v]
      exact Finset.mem_image.mpr ⟨n, hnN, rfl⟩
  have hfour : 4 ≤ S.card := by
    have hm : 4 ≤ ((p.neighborsOn v) \ K).card := by omega
    rw [himage] at hm
    exact hm.trans Finset.card_image_le
  let e : Fin 4 ↪o ℕ := S.orderEmbOfCardLe hfour
  have he (j : Fin 4) : e j ≤ p.length ∧ G.Adj v (p.walk.getVert (e j)) ∧
      p.walk.getVert (e j) ∉ K := by
    have hj := S.orderEmbOfCardLe_mem hfour j
    obtain ⟨hjN, hjK⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjr, hjadj⟩ := Finset.mem_filter.mp hjN
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hjr), hjadj, hjK⟩
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have hvp : v ∉ p.vertices := fun h => hvP ⟨i, h⟩
  obtain ⟨q, hstart, hfinish, hsub, homit⟩ := p.exists_shortcut v hvp (e 0) (e 3)
    (he 0).1 (he 3).1 (he 0).2.1 (he 3).2.1
  have hvends : v ∉ W ∪ C ∪ T := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hvK (hW h)
      · exact hvC h
    · exact hvK (hT h)
  have hneq : p.walk.getVert (e 1) ≠ p.walk.getVert (e 2) := by
    intro h
    have hi := p.simple.getVert_injOn (he 1).1 (he 2).1 h
    exact (ne_of_lt h12) hi
  have hlt := P.weight_reroute_lt K i v hvP hvends q hsub hstart hfinish
    (p.walk.getVert (e 1)) (p.walk.getVert (e 2))
    (p.walk.getVert_mem_support (e 1)) (p.walk.getVert_mem_support (e 2)) hneq
    (he 1).2.2 (he 2).2.2
    (homit (e 1) h01 (h12.trans h23)) (homit (e 2) (h01.trans h12) h23)
  exact not_lt_of_ge (hP (P.reroute i v hvP hvends q hsub hstart hfinish)) hlt

end HadwigerConstant.Paths.RelativeAugmentation.MixedSystem
