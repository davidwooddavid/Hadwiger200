import HadwigerConstant.Graph.MinorTransport

/-!
# Vertices with many neighbours in a fixed set

This file follows Lemma `del:many-neighbours` (6.2). Its proof greedily
assigns a previously unused neighbour pair to each eligible outside
vertex. A failed assignment gives the paper's subdivision of `K_t`.
The first lemmas spell out its contraction to a clique model.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The connected stars used to contract the two-edge paths in the
subdivision argument of Lemma `del:many-neighbours`. -/
theorem connected_star {S : Set V} (c : V) (hc : c ∈ S)
    (hedge : ∀ x ∈ S, x ≠ c → G.Adj c x) : (G.induce S).Connected := by
  let center : S := ⟨c, hc⟩
  have hreach (x : S) : (G.induce S).Reachable center x := by
    by_cases hx : x.val = c
    · have hxc : x = center := Subtype.ext hx
      subst x
      exact SimpleGraph.Reachable.refl center
    · have h : (G.induce S).Adj center x := hedge x.val x.property hx
      exact h.reachable
  exact
    { preconnected := fun x y => (hreach x).symm.trans (hreach y)
      nonempty := ⟨center⟩ }

/-- The smaller endpoint determines an ordered pair. This is used to
assign each subdivision vertex to one of its two branch vertices in the
clique-model form of Lemma `del:many-neighbours`. -/
theorem first_eq_of_ordered_pair_eq {t : ℕ} {i j k l : Fin t}
    (hij : i < j) (hkl : k < l) (hp : ({i, j} : Finset (Fin t)) = {k, l}) : i = k := by
  have hi : i = k ∨ i = l := by
    have hmem : i ∈ ({k, l} : Finset (Fin t)) := by rw [← hp]; simp
    simpa using hmem
  have hk : k = i ∨ k = j := by
    have hmem : k ∈ ({i, j} : Finset (Fin t)) := by rw [hp]; simp
    simpa using hmem
  rcases hi with hi | hi
  · exact hi
  rcases hk with hk | hk
  · exact hk.symm
  · omega

/-- Contract the paper's subdivision of `K_t` by assigning each internal
vertex to the star centred at the smaller endpoint of its pair.
The hypotheses say that different pairs have different internal vertices
and that no internal vertex is a branch vertex. -/
def cliqueModel_of_two_edge_paths {t : ℕ} (b : Fin t → V)
    (hb : Function.Injective b) (m : Fin t → Fin t → V)
    (hsymm : ∀ i j, m i j = m j i)
    (hout : ∀ i j k, i ≠ j → m i j ≠ b k)
    (hinj : ∀ i j k l, i ≠ j → k ≠ l → m i j = m k l →
      ({i, j} : Finset (Fin t)) = {k, l})
    (hedge : ∀ i j, i ≠ j → G.Adj (b i) (m i j)) : CliqueModel G t := by
  let B : Fin t → Set V := fun i => {x | x = b i ∨ ∃ j, i < j ∧ x = m i j}
  refine { branch := B, connected := ?_, disjoint := ?_, adjacent := ?_ }
  · intro i
    apply connected_star (b i) (Or.inl rfl)
    intro x hx hxc
    rcases hx with hx | ⟨j, hij, rfl⟩
    · exact (hxc hx).elim
    · exact hedge i j (ne_of_lt hij)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro x (hxi | ⟨a, hia, hxa⟩) (hxj | ⟨b', hjb, hxb⟩)
    · exact hij (hb (hxi.symm.trans hxj))
    · exact hout j b' i (ne_of_lt hjb) (hxb.symm.trans hxi)
    · exact hout i a j (ne_of_lt hia) (hxa.symm.trans hxj)
    · have hp := hinj i a j b' (ne_of_lt hia) (ne_of_lt hjb) (hxa.symm.trans hxb)
      exact hij (first_eq_of_ordered_pair_eq hia hjb hp)
  · intro i j hij
    by_cases hlt : i < j
    · refine ⟨m i j, Or.inr ⟨j, hlt, rfl⟩, b j, Or.inl rfl, ?_⟩
      have h := hedge j i hij.symm
      rw [hsymm j i] at h
      exact h.symm
    · have hjlt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) hij.symm
      refine ⟨b i, Or.inl rfl, m j i, Or.inr ⟨i, hjlt, rfl⟩, ?_⟩
      rw [← hsymm i j]
      exact hedge i j hij

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [Fintype V] in
/-- The failed greedy step in Lemma `del:many-neighbours`: if every pair
of neighbours of the current vertex is already assigned to an outside
vertex, choose `t` neighbours and use the assigned vertices as distinct
internal vertices of two-edge paths. -/
theorem hasCliqueMinor_of_pair_cover (X S : Finset V) (v : V) (t : ℕ)
    (hSX : Disjoint S X) (hmany : t ≤ (X.filter fun x => G.Adj v x).card)
    (f : V → Finset V) (hassign : ∀ u ∈ S, ∀ x ∈ f u, G.Adj u x)
    (hcover : ∀ p ∈ (X.filter fun x => G.Adj v x).powersetCard 2,
      ∃ u ∈ S, f u = p) : HasCliqueMinor G t := by
  classical
  let T := X.filter fun x => G.Adj v x
  obtain ⟨W, hWT, hWcard⟩ := Finset.exists_subset_card_eq hmany
  let e : Fin t ≃ W := Fintype.equivOfCardEq (by simp [hWcard])
  let b : Fin t → V := fun i => (e i).val
  have hb : Function.Injective b := Subtype.val_injective.comp e.injective
  have hbT (i : Fin t) : b i ∈ T := hWT (e i).property
  have hpair (i j : Fin t) (hij : i ≠ j) :
      ({b i, b j} : Finset V) ∈ T.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hbT i
      · exact hbT j
    · simp [hb.ne hij]
  let internal : Finset V → V := fun p =>
    if hp : p ∈ T.powersetCard 2 then (hcover p hp).choose else v
  have hinternal (p : Finset V) (hp : p ∈ T.powersetCard 2) :
      internal p ∈ S ∧ f (internal p) = p := by
    simp only [internal, dif_pos hp]
    exact (hcover p hp).choose_spec
  let m : Fin t → Fin t → V := fun i j => internal {b i, b j}
  have hm (i j : Fin t) (hij : i ≠ j) : m i j ∈ S ∧ f (m i j) = {b i, b j} :=
    hinternal _ (hpair i j hij)
  refine ⟨cliqueModel_of_two_edge_paths b hb m ?_ ?_ ?_ ?_⟩
  · intro i j
    exact congrArg internal (Finset.pair_comm (b i) (b j))
  · intro i j k hij heq
    have hmX : m i j ∈ X := by
      rw [heq]
      exact (Finset.mem_filter.mp (hbT k)).1
    exact Finset.disjoint_left.mp hSX (hm i j hij).1 hmX
  · intro i j k l hij hkl heq
    apply Finset.image_injective hb
    have hp : ({b i, b j} : Finset V) = {b k, b l} :=
      (hm i j hij).2.symm.trans ((congrArg f heq).trans (hm k l hkl).2)
    simpa using hp
  · intro i j hij
    have hbi : b i ∈ f (m i j) := by rw [(hm i j hij).2]; simp
    exact (hassign (m i j) (hm i j hij).1 (b i) hbi).symm

omit [Fintype V] in
/-- The greedy assignment in Lemma `del:many-neighbours`. Processing a
finite set of eligible vertices yields distinct two-element subsets of
`X`, each consisting of neighbours of its assigned outside vertex. -/
theorem exists_greedy_pair_assignment (X S : Finset V) (t : ℕ)
    (hno : ¬ HasCliqueMinor G t)
    (hS : ∀ v ∈ S, v ∉ X ∧ t ≤ (X.filter fun x => G.Adj v x).card) :
    ∃ f : V → Finset V,
      Set.InjOn f (S : Set V) ∧
      ∀ v ∈ S, f v ∈ X.powersetCard 2 ∧ ∀ x ∈ f v, G.Adj v x := by
  classical
  revert hS
  induction S using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨fun _ => ∅, by simp [Set.InjOn], by simp⟩
  | @insert v S hvS ih =>
      intro hS
      obtain ⟨f, hfi, hf⟩ := ih (fun u hu => hS u (Finset.mem_insert_of_mem hu))
      have hSX : Disjoint S X := by
        apply Finset.disjoint_left.mpr
        intro u hu huX
        exact (hS u (Finset.mem_insert_of_mem hu)).1 huX
      have hmany := (hS v (by simp)).2
      have hfree : ∃ p ∈ (X.filter fun x => G.Adj v x).powersetCard 2,
          p ∉ S.image f := by
        by_contra h
        push Not at h
        apply hno
        apply hasCliqueMinor_of_pair_cover X S v t hSX hmany f
          (fun u hu => (hf u hu).2)
        intro p hp
        exact Finset.mem_image.mp (h p hp)
      obtain ⟨p, hp, hpfresh⟩ := hfree
      let g : V → Finset V := Function.update f v p
      refine ⟨g, ?_, ?_⟩
      · intro a ha b hb hab
        by_cases hav : a = v
        · subst a
          by_cases hbv : b = v
          · exact hbv.symm
          · exfalso
            apply hpfresh
            refine Finset.mem_image.mpr ⟨b, ?_, ?_⟩
            · simpa [hbv] using hb
            · simpa [g, hbv] using hab.symm
        · by_cases hbv : b = v
          · subst b
            exfalso
            apply hpfresh
            refine Finset.mem_image.mpr ⟨a, ?_, ?_⟩
            · simpa [hav] using ha
            · simpa [g, hav] using hab
          · apply hfi
            · simpa [hav] using ha
            · simpa [hbv] using hb
            · simpa [g, hav, hbv] using hab
      · intro u hu
        by_cases huv : u = v
        · subst u
          have hpdata := Finset.mem_powersetCard.mp hp
          have hpX : p ∈ X.powersetCard 2 :=
            Finset.mem_powersetCard.mpr
              ⟨hpdata.1.trans (Finset.filter_subset _ _), hpdata.2⟩
          have hpadj : ∀ x ∈ p, G.Adj v x := by
            intro x hx
            exact (Finset.mem_filter.mp (hpdata.1 hx)).2
          simpa [g] using And.intro hpX hpadj
        · have huS : u ∈ S := by simpa [huv] using hu
          simpa [g, huv] using hf u huS

/-- Neighbour counting in the form used in Lemma `del:many-neighbours`. -/
theorem neighbour_intersection_eq_filter (X : Finset V) (v : V) :
    G.neighborFinset v ∩ X = X.filter fun x => G.Adj v x := by
  ext x
  simp [and_comm]

/-- The eligible outside vertices in Lemma `del:many-neighbours`. -/
def manyNeighbourVertices (X : Finset V) (t : ℕ) : Finset V :=
  (Finset.univ \ X).filter fun v => t ≤ (G.neighborFinset v ∩ X).card

/-- The full injection into the two-element subsets of `X` claimed by
the proof of Lemma `del:many-neighbours`. Every assigned pair consists
of neighbours of its outside vertex. -/
theorem many_neighbours_injection (X : Finset V) (t : ℕ) (_ht : 2 ≤ t)
    (hno : ¬ HasCliqueMinor G t) :
    ∃ F : {v // v ∈ manyNeighbourVertices (G := G) X t} ↪
        {p // p ∈ X.powersetCard 2},
      ∀ v x, x ∈ (F v).val → G.Adj v.val x := by
  classical
  let S := manyNeighbourVertices (G := G) X t
  have hS : ∀ v ∈ S, v ∉ X ∧ t ≤ (X.filter fun x => G.Adj v x).card := by
    intro v hv
    have hmem := Finset.mem_filter.mp hv
    refine ⟨(Finset.mem_sdiff.mp hmem.1).2, ?_⟩
    simpa [neighbour_intersection_eq_filter] using hmem.2
  obtain ⟨f, hfi, hf⟩ := exists_greedy_pair_assignment X S t hno hS
  let F : {v // v ∈ S} ↪ {p // p ∈ X.powersetCard 2} :=
    { toFun := fun v => ⟨f v.val, (hf v.val v.property).1⟩
      inj' := by
        intro a b hab
        apply Subtype.ext
        exact hfi a.property b.property (congrArg Subtype.val hab) }
  exact ⟨F, fun v x hx => (hf v.val v.property).2 x hx⟩

/-- Lemma `del:many-neighbours` (6.2), with exactly the cardinality of
the pair set as its bound. The proof uses the checked greedy injection. -/
theorem many_neighbours_bound (X : Finset V) (t : ℕ) (ht : 2 ≤ t)
    (hno : ¬ HasCliqueMinor G t) :
    (manyNeighbourVertices (G := G) X t).card ≤ X.card.choose 2 := by
  obtain ⟨F, _⟩ := many_neighbours_injection X t ht hno
  have h := Fintype.card_le_of_injective F F.injective
  simpa only [Fintype.card_coe, Finset.card_powersetCard] using h

end Finite

end HadwigerConstant.Graph
