import HadwigerConstant.WoodExtremal.Vendor.Basic

/-!
# Minor operations and counting

Vertex deletion, edge deletion and edge contraction give minors; their numbers of vertices and
edges; the number `tr(uw)` of triangles on an edge; minimum-`v + e` minors.
Used in the proofs of Lemmas 3 and 4 (Section 2 of the paper).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

universe u v

/-- `e(G)`, the number of edges. -/
noncomputable def eC {V : Type u} (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

section Counting

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma eC_eq_card : eC G = G.edgeFinset.card := by
  rw [eC, SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

/-- Handshake: `∑ deg = 2 e`. -/
lemma sum_degree_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ x, G.degree x = 2 * eC G := by
  rw [eC_eq_card]; exact G.sum_degrees_eq_twice_card_edges

/-- If every degree is at least `d` then `d n ≤ 2 e`. -/
lemma min_degree_mul_le (d : ℕ) (h : ∀ x, d ≤ G.degree x) : d * Fintype.card V ≤ 2 * eC G := by
  rw [← sum_degree_eq, mul_comm, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun x _ => h x)

/-- `tr(uw) = |N(u) ∩ N(w)|`. -/
def tr (u w : V) : ℕ := (G.neighborFinset u ∩ G.neighborFinset w).card

/-- Every vertex `w ∈ N(u)` has exactly `tr(uw)` neighbours in `G[N(u)]`. -/
lemma degree_induce_neighborSet (u : V) (w : G.neighborSet u) :
    (G.induce (G.neighborSet u)).degree w = tr G u w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, tr]
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coe_subtype,
    Finset.mem_inter, SimpleGraph.comap_adj, SimpleGraph.induce, Function.Embedding.subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, hwx⟩
    exact ⟨⟨x, hx⟩, hwx, rfl⟩

/-- `v(G[N(u)]) = deg(u)`. -/
lemma card_neighborSet (u : V) : Fintype.card (G.neighborSet u) = G.degree u :=
  G.card_neighborSet_eq_degree u

/-- Deleting a vertex `x`: `n - 1` vertices and `e - deg x` edges. -/
lemma card_compl_singleton (x : V) :
    Fintype.card ↥(({x} : Set V)ᶜ) = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set]; simp

lemma eC_delete_vertex (x : V) :
    eC (G.induce (({x} : Set V)ᶜ)) + G.degree x = eC G := by
  classical
  have h1 := G.card_edgeFinset_induce_compl_singleton x
  have h2 := G.card_edgeFinset_deleteIncidenceSet x
  have h3 : G.degree x ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset x)
  rw [eC_eq_card, eC_eq_card]
  have : (G.induce (({x} : Set V)ᶜ)).edgeFinset.card = G.edgeFinset.card - G.degree x := by
    rw [← h2]; convert h1
  omega

/-- Deleting an edge: `e - 1` edges. -/
lemma eC_delete_edge {x y : V} (hxy : G.Adj x y) :
    eC (G.deleteEdges {s(x, y)}) + 1 = eC G := by
  unfold eC
  rw [SimpleGraph.edgeSet_deleteEdges, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_sdiff_singleton_add_one hxy

end Counting

/-! ## Edge contraction -/

section Contraction

variable {V : Type u} (G : SimpleGraph V)

/-- Contract `y` into `x`: the graph on `V ∖ {y}` in which `x` is also joined to the
neighbours of `y`. -/
def contract (x y : V) : SimpleGraph ↥(({y} : Set V)ᶜ) where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ (a.1 = x ∧ G.Adj y b) ∨ (b.1 = x ∧ G.Adj y a))
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- The contraction of an edge is a minor. -/
lemma isMinor_contract {x y : V} (hxy : G.Adj x y) : IsMinor (contract G x y) G := by
  classical
  have hne : x ≠ y := G.ne_of_adj hxy
  let X : ↥(({y} : Set V)ᶜ) → Set V := fun a => if a.1 = x then {x, y} else {a.1}
  have hX : ∀ a : ↥(({y} : Set V)ᶜ), a.1 ∈ X a := by
    intro a; by_cases h : a.1 = x <;> simp [X, h]
  have hXy : ∀ a : ↥(({y} : Set V)ᶜ), a.1 = x → y ∈ X a := by
    intro a h; simp [X, h]
  refine ⟨⟨X, fun a => ⟨a.1, hX a⟩, ?_, ?_, ?_⟩⟩
  · intro a b hab
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    have ha : a.1 ≠ y := a.2
    have hb : b.1 ≠ y := b.2
    by_cases hax : a.1 = x
    · have hbx : b.1 ≠ x := fun h => hab' (hax.trans h.symm)
      simp only [X, hax, hbx, if_true, if_false]
      rw [Set.disjoint_singleton_right]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hbx, hb⟩
    · by_cases hbx : b.1 = x
      · simp only [X, hax, hbx, if_true, if_false]
        rw [Set.disjoint_singleton_left]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hax, ha⟩
      · simp only [X, hax, hbx, if_false]
        exact Set.disjoint_singleton.mpr hab'
  · intro a
    by_cases hax : a.1 = x
    · simp only [X, hax, if_true]
      have : ({x, y} : Set V) = {x} ∪ {y} := by ext; simp [or_comm]
      rw [this]
      exact connIn_union (connIn_singleton x) (connIn_singleton y) ⟨x, rfl, y, rfl, hxy⟩
    · simp only [X, hax, if_false]; exact connIn_singleton _
  · rintro a b ⟨-, h | ⟨hax, hyb⟩ | ⟨hbx, hya⟩⟩
    · exact ⟨a.1, hX a, b.1, hX b, h⟩
    · exact ⟨y, hXy a hax, b.1, hX b, hyb⟩
    · exact ⟨a.1, hX a, y, hXy b hbx, hya.symm⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Contracting the edge `xy` leaves at least `e - 1 - tr(xy)` edges. -/
lemma eC_contract_ge {x y : V} (hxy : G.Adj x y) :
    eC G ≤ eC (contract G x y) + 1 + tr G x y := by
  classical
  have hne : x ≠ y := G.ne_of_adj hxy
  set C := contract G x y
  let x' : ↥(({y} : Set V)ᶜ) := ⟨x, hne⟩
  -- old edges not at `y`
  let K := G.induce (({y} : Set V)ᶜ)
  have hKC : K ≤ C := by
    intro a b h
    exact ⟨fun hab => K.loopless.irrefl a (hab ▸ h), Or.inl h⟩
  -- new edges `x b` with `b ∈ N(y) ∖ N[x]`
  let A : Finset V := G.neighborFinset y \ insert x (G.neighborFinset x)
  have hAy : ∀ b ∈ A, b ∈ (({y} : Set V)ᶜ) := by
    intro b hb h
    simp only [A, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hb
    rw [Set.mem_singleton_iff] at h
    exact G.loopless.irrefl y (h ▸ hb.1)
  let A' : Finset ↥(({y} : Set V)ᶜ) := A.subtype (· ∈ (({y} : Set V)ᶜ))
  have hA'card : A'.card = A.card := by
    rw [Finset.card_subtype]
    congr 1
    exact Finset.filter_true_of_mem hAy
  let E2 : Finset (Sym2 ↥(({y} : Set V)ᶜ)) := A'.image (fun b => s(x', b))
  have hE2card : E2.card = A'.card := by
    apply Finset.card_image_of_injOn
    intro b _ b' _ h
    exact Sym2.congr_right.mp h
  have hdisj : Disjoint K.edgeFinset E2 := by
    rw [Finset.disjoint_left]
    intro e he he2
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he2
    have hb' : b.1 ∈ A := by simpa [A'] using hb
    simp only [A, Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
      not_or] at hb'
    have : K.Adj x' b := by simpa using he
    exact hb'.2.2 this
  have hsub : K.edgeFinset ∪ E2 ⊆ C.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact SimpleGraph.edgeFinset_mono hKC he
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      have hb' : b.1 ∈ A := by simpa [A'] using hb
      simp only [A, Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
        not_or] at hb'
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      refine ⟨fun h => hb'.2.1 (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hb'.1⟩)⟩
  have hcard : K.edgeFinset.card + A.card ≤ C.edgeFinset.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, hE2card, hA'card] at this
  -- `|A| ≥ deg y - 1 - tr(xy)`
  have hA : G.degree y ≤ A.card + 1 + tr G x y := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := G.neighborFinset y)
      (t := insert x (G.neighborFinset x ∩ G.neighborFinset y))
    have h2 : G.neighborFinset y \ insert x (G.neighborFinset x ∩ G.neighborFinset y) = A := by
      ext b
      simp only [A, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
        SimpleGraph.mem_neighborFinset]
      tauto
    rw [h2, SimpleGraph.card_neighborFinset_eq_degree] at h1
    have h3 := Finset.card_insert_le x (G.neighborFinset x ∩ G.neighborFinset y)
    unfold tr; omega
  have hK : eC K + G.degree y = eC G := eC_delete_vertex G y
  have h1 : eC C = C.edgeFinset.card := eC_eq_card C
  have h2 : eC K = K.edgeFinset.card := eC_eq_card K
  omega

lemma card_contract (x y : V) :
    Fintype.card ↥(({y} : Set V)ᶜ) = Fintype.card V - 1 := card_compl_singleton y

end Contraction

/-! ## A minor has at most as many edges as the graph -/

/-- If `H` is a minor of `G`, then `e(H) ≤ e(G)`: choosing one edge of `G` between the branch
sets of each edge of `H` maps the darts of `H` injectively to the darts of `G`. -/
lemma IsMinor.eC_le {V : Type u} {W : Type v} [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) : eC H ≤ eC G := by
  classical
  obtain ⟨M⟩ := h
  have hch : ∀ d : H.Dart, ∃ p : V × V, p.1 ∈ M.X d.fst ∧ p.2 ∈ M.X d.snd ∧ G.Adj p.1 p.2 := by
    intro d
    obtain ⟨x, hx, y, hy, hxy⟩ := M.adj _ _ d.adj
    exact ⟨(x, y), hx, hy, hxy⟩
  let f : H.Dart → G.Dart := fun d => ⟨Classical.choose (hch d), (Classical.choose_spec (hch d)).2.2⟩
  have hf : Function.Injective f := by
    intro d d' hdd'
    have h1 := Classical.choose_spec (hch d)
    have h2 := Classical.choose_spec (hch d')
    have he : Classical.choose (hch d) = Classical.choose (hch d') := by
      have := congrArg SimpleGraph.Dart.toProd hdd'
      exact this
    have hfst : d.fst = d'.fst := by
      by_contra hne
      have := M.disjoint _ _ hne
      exact Set.disjoint_left.mp this h1.1 (he ▸ h2.1)
    have hsnd : d.snd = d'.snd := by
      by_contra hne
      have := M.disjoint _ _ hne
      exact Set.disjoint_left.mp this h1.2.1 (he ▸ h2.2.1)
    exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst hsnd)
  have hc := Fintype.card_le_of_injective f hf
  rw [H.dart_card_eq_twice_card_edges, G.dart_card_eq_twice_card_edges] at hc
  rw [eC_eq_card, eC_eq_card]
  omega

/-- If `H` is a minor of `G`, then `v(H) ≤ v(G)` (branch sets are disjoint and non-empty). -/
lemma IsMinor.card_le {V : Type u} {W : Type v} [Fintype V] [Fintype W] {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsMinor H G) : Fintype.card W ≤ Fintype.card V := by
  classical
  obtain ⟨M⟩ := h
  let f : W → V := fun a => (M.nonempty a).some
  apply Fintype.card_le_of_injective f
  intro a b hab
  by_contra hne
  have h2 : f a ∈ M.X b := by rw [hab]; exact (M.nonempty b).some_mem
  exact Set.disjoint_left.mp (M.disjoint a b hne) (M.nonempty a).some_mem h2

/-! ## Minimal minors -/

section Minimal

variable {V : Type u} [Fintype V]

private def ScoreP (G : SimpleGraph V) (P : ℕ → ℕ → Prop) (score : ℕ) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
    IsMinor H G ∧ P (Fintype.card W) (eC H) ∧ Fintype.card W + eC H = score

/-- Among the minors `H` of `G` with `P (v(H)) (e(H))`, one with `v + e` minimum. -/
theorem exists_minimal_minor (G : SimpleGraph V) (P : ℕ → ℕ → Prop)
    (hG : P (Fintype.card V) (eC G)) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      IsMinor H G ∧ P (Fintype.card W) (eC H) ∧
      (∀ {X : Type u} [Fintype X] (J : SimpleGraph X),
        IsMinor J G → P (Fintype.card X) (eC J) →
        Fintype.card W + eC H ≤ Fintype.card X + eC J) := by
  classical
  have hP : ∃ score, ScoreP G P score := ⟨_, V, inferInstance, G, IsMinor.refl G, hG, rfl⟩
  obtain ⟨W, instW, H, hminor, hPH, hscore⟩ := Nat.find_spec hP
  refine ⟨W, instW, H, hminor, hPH, ?_⟩
  intro X instX J hJG hPJ
  have hJ : ScoreP G P (Fintype.card X + eC J) := ⟨X, instX, J, hJG, hPJ, rfl⟩
  calc Fintype.card W + eC H = Nat.find hP := hscore
    _ ≤ _ := Nat.find_min' hP hJ

end Minimal

end KtMinor45
