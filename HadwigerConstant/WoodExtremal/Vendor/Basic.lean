import Mathlib

/-!
# Basic definitions: models of `K_s`, minors, and Lemma 2

Section 1 of the paper.  A *model* of `K_s` in a graph `G` is a family `(X₁, …, X_s)` of
pairwise disjoint non-empty subsets of `V(G)` such that each `G[Xᵢ]` is connected and, for all
distinct `i, j`, some edge of `G` joins `Xᵢ` and `Xⱼ`.  `G` has a `K_s` minor iff it has a model
of `K_s`; we take this as the definition (`HasKMinor`).

More generally, a graph `H` is a minor of `G` (`IsMinor H G`) if `G` has an `H`-model: non-empty,
pairwise disjoint, connected branch sets indexed by `V(H)`, with an edge of `G` between the branch
sets of every edge of `H`.  This is the standard equivalent form of the paper's definition
("a graph isomorphic to `H` can be obtained from a subgraph of `G` by contracting edges").
-/

set_option linter.unusedVariables false

namespace KtMinor45

open Finset

universe u v w

section Conn

variable {V : Type u} (G : SimpleGraph V)

/-- Adjacency inside a vertex set `X`. -/
def inAdj (X : Set V) (a b : V) : Prop := a ∈ X ∧ b ∈ X ∧ G.Adj a b

/-- `X` induces a connected subgraph (internal form; see `connected_induce_iff`). -/
def ConnIn (X : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (inAdj G X) x y

variable {G}

lemma inAdj_mono {X Y : Set V} (h : X ⊆ Y) {a b : V} (hab : inAdj G X a b) : inAdj G Y a b :=
  ⟨h hab.1, h hab.2.1, hab.2.2⟩

lemma rtg_mono {X Y : Set V} (h : X ⊆ Y) {a b : V}
    (hab : Relation.ReflTransGen (inAdj G X) a b) : Relation.ReflTransGen (inAdj G Y) a b := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (inAdj_mono h hbc)

lemma rtg_symm {X : Set V} {a b : V}
    (hab : Relation.ReflTransGen (inAdj G X) a b) : Relation.ReflTransGen (inAdj G X) b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

/-- `G[X]` is connected iff `X` is non-empty and `ConnIn G X`. -/
theorem connected_induce_iff (X : Set V) :
    (G.induce X).Connected ↔ X.Nonempty ∧ ConnIn G X := by
  rw [SimpleGraph.connected_iff]
  constructor
  · rintro ⟨hpre, ⟨x0⟩⟩
    refine ⟨⟨x0.1, x0.2⟩, ?_⟩
    intro x hx y hy
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hpre ⟨x, hx⟩ ⟨y, hy⟩)
    have key : ∀ a b : X, Relation.ReflTransGen (G.induce X).Adj a b →
        Relation.ReflTransGen (inAdj G X) a.1 b.1 := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail ⟨by simp, by simp, hbc⟩
    exact key _ _ h
  · rintro ⟨⟨x0, hx0⟩, hc⟩
    refine ⟨?_, ⟨⟨x0, hx0⟩⟩⟩
    intro a b
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have key : ∀ y, Relation.ReflTransGen (inAdj G X) a.1 y → ∀ hy : y ∈ X,
        Relation.ReflTransGen (G.induce X).Adj a ⟨y, hy⟩ := by
      intro y h
      induction h with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail b' c' _ hbc ih =>
        intro hc'
        exact (ih hbc.1).tail (by simpa using hbc.2.2)
    exact key b.1 (hc a.1 a.2 b.1 b.2) b.2

lemma connIn_singleton (x : V) : ConnIn G {x} := by
  intro a ha b hb
  rw [Set.mem_singleton_iff] at ha hb
  subst ha hb
  exact Relation.ReflTransGen.refl

/-- The union of two connected sets joined by an edge is connected. -/
lemma connIn_union {X Y : Set V} (hX : ConnIn G X) (hY : ConnIn G Y)
    (h : ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) : ConnIn G (X ∪ Y) := by
  obtain ⟨x0, hx0, y0, hy0, hxy⟩ := h
  have e : inAdj G (X ∪ Y) x0 y0 := ⟨Or.inl hx0, Or.inr hy0, hxy⟩
  have toY : ∀ a ∈ X ∪ Y, Relation.ReflTransGen (inAdj G (X ∪ Y)) a y0 := by
    intro a ha
    rcases ha with ha | ha
    · exact (rtg_mono Set.subset_union_left (hX a ha x0 hx0)).tail e
    · exact rtg_mono Set.subset_union_right (hY a ha y0 hy0)
  intro a ha b hb
  exact (toY a ha).trans (rtg_symm (toY b hb))

/-- The union of two connected sets that share a vertex is connected. -/
lemma connIn_union_of_mem {X Y : Set V} (hX : ConnIn G X) (hY : ConnIn G Y)
    {z : V} (hzX : z ∈ X) (hzY : z ∈ Y) : ConnIn G (X ∪ Y) := by
  have toZ : ∀ a ∈ X ∪ Y, Relation.ReflTransGen (inAdj G (X ∪ Y)) a z := by
    intro a ha
    rcases ha with ha | ha
    · exact rtg_mono Set.subset_union_left (hX a ha z hzX)
    · exact rtg_mono Set.subset_union_right (hY a ha z hzY)
  intro a ha b hb
  exact (toZ a ha).trans (rtg_symm (toZ b hb))

lemma connIn_mono_graph {G' : SimpleGraph V} (hle : G ≤ G') {X : Set V} (h : ConnIn G X) :
    ConnIn G' X := by
  intro a ha b hb
  have key : ∀ c, Relation.ReflTransGen (inAdj G X) a c → Relation.ReflTransGen (inAdj G' X) a c := by
    intro c hc
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨hbc.1, hbc.2.1, hle hbc.2.2⟩
  exact key b (h a ha b hb)

end Conn

/-! ## Models of `K_s` -/

section Models

variable {V : Type u}

/-- A model of `K_s` in `G` (Section 1 of the paper). -/
structure IsKModel (G : SimpleGraph V) {s : ℕ} (X : Fin s → Set V) : Prop where
  nonempty : ∀ i, (X i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  connected : ∀ i, (G.induce (X i)).Connected
  adj : ∀ i j, i ≠ j → ∃ x ∈ X i, ∃ y ∈ X j, G.Adj x y

/-- `G` has a `K_s` minor, i.e. a model of `K_s`. -/
def HasKMinor (G : SimpleGraph V) (s : ℕ) : Prop := ∃ X : Fin s → Set V, IsKModel G X

/-- An `H`-model in `G`. -/
structure Model {W : Type v} (H : SimpleGraph W) (G : SimpleGraph V) where
  X : W → Set V
  nonempty : ∀ a, (X a).Nonempty
  disjoint : ∀ a b, a ≠ b → Disjoint (X a) (X b)
  conn : ∀ a, ConnIn G (X a)
  adj : ∀ a b, H.Adj a b → ∃ x ∈ X a, ∃ y ∈ X b, G.Adj x y

/-- `H` is a minor of `G`. -/
def IsMinor {W : Type v} (H : SimpleGraph W) (G : SimpleGraph V) : Prop := Nonempty (Model H G)

lemma hasKMinor_iff_isMinor (G : SimpleGraph V) (s : ℕ) :
    HasKMinor G s ↔ IsMinor (⊤ : SimpleGraph (Fin s)) G := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨⟨X, hX.nonempty, hX.disjoint,
      fun i => ((connected_induce_iff _).mp (hX.connected i)).2,
      fun i j hij => hX.adj i j hij⟩⟩
  · rintro ⟨M⟩
    exact ⟨M.X, ⟨M.nonempty, M.disjoint,
      fun i => (connected_induce_iff _).mpr ⟨M.nonempty i, M.conn i⟩,
      fun i j hij => M.adj i j hij⟩⟩

/-- Minors compose. -/
theorem IsMinor.trans {W : Type v} {U : Type w} {F : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} (hFH : IsMinor F H) (hHG : IsMinor H G) : IsMinor F G := by
  obtain ⟨N⟩ := hFH
  obtain ⟨M⟩ := hHG
  refine ⟨⟨fun f => ⋃ a ∈ N.X f, M.X a, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    obtain ⟨a, ha⟩ := N.nonempty f
    obtain ⟨x, hx⟩ := M.nonempty a
    exact ⟨x, Set.mem_biUnion ha hx⟩
  · intro f f' hff'
    rw [Set.disjoint_iUnion₂_left]
    intro a ha
    rw [Set.disjoint_iUnion₂_right]
    intro b hb
    apply M.disjoint
    rintro rfl
    exact Set.disjoint_left.mp (N.disjoint f f' hff') ha hb
  · intro f
    set Z := ⋃ a ∈ N.X f, M.X a
    have hsub : ∀ a ∈ N.X f, M.X a ⊆ Z := fun a ha => Set.subset_biUnion_of_mem ha
    -- if `a, b ∈ N.X f` are linked in `H`, every vertex of `M.X a` reaches every vertex of `M.X b`
    have key : ∀ a b, Relation.ReflTransGen (inAdj H (N.X f)) a b → a ∈ N.X f →
        ∀ x ∈ M.X a, ∀ y ∈ M.X b, Relation.ReflTransGen (inAdj G Z) x y := by
      intro a b hab
      induction hab with
      | refl =>
        intro ha x hx y hy
        exact rtg_mono (hsub a ha) (M.conn a x hx y hy)
      | @tail b c _ hbc ih =>
        intro ha x hx y hy
        obtain ⟨p, hp, q, hq, hpq⟩ := M.adj b c hbc.2.2
        have h1 := ih ha x hx p hp
        have h2 : inAdj G Z p q := ⟨hsub b hbc.1 hp, hsub c hbc.2.1 hq, hpq⟩
        exact (h1.tail h2).trans (rtg_mono (hsub c hbc.2.1) (M.conn c q hq y hy))
    intro x hx y hy
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
    exact key a b (N.conn f a ha b hb) ha x hxa y hyb
  · intro f f' hff'
    obtain ⟨a, ha, b, hb, hab⟩ := N.adj f f' hff'
    obtain ⟨x, hx, y, hy, hxy⟩ := M.adj a b hab
    exact ⟨x, Set.mem_biUnion ha hx, y, Set.mem_biUnion hb hy, hxy⟩

theorem HasKMinor.of_isMinor {W : Type v} {H : SimpleGraph W} {G : SimpleGraph V} {s : ℕ}
    (hH : HasKMinor H s) (hHG : IsMinor H G) : HasKMinor G s := by
  rw [hasKMinor_iff_isMinor] at hH ⊢
  exact hH.trans hHG

lemma IsMinor.refl (G : SimpleGraph V) : IsMinor G G :=
  ⟨⟨fun a => {a}, fun a => Set.singleton_nonempty a,
    fun a b hab => Set.disjoint_singleton.mpr hab,
    fun a => connIn_singleton a,
    fun a b hab => ⟨a, rfl, b, rfl, hab⟩⟩⟩

/-- A subgraph on the same vertex set is a minor. -/
lemma isMinor_of_le {H G : SimpleGraph V} (h : H ≤ G) : IsMinor H G :=
  ⟨⟨fun a => {a}, fun a => Set.singleton_nonempty a,
    fun a b hab => Set.disjoint_singleton.mpr hab,
    fun a => connIn_singleton a,
    fun a b hab => ⟨a, rfl, b, rfl, h hab⟩⟩⟩

/-- An induced subgraph is a minor. -/
lemma isMinor_induce (G : SimpleGraph V) (S : Set V) : IsMinor (G.induce S) G :=
  ⟨⟨fun a => {a.1}, fun a => Set.singleton_nonempty _,
    fun a b hab => Set.disjoint_singleton.mpr (fun h => hab (Subtype.ext h)),
    fun a => connIn_singleton _,
    fun a b hab => ⟨a.1, rfl, b.1, rfl, hab⟩⟩⟩

/-- **Lemma 2.** If `J[N_J(u)]` has a `K_s` minor, then `J` has a `K_{s+1}` minor. -/
theorem lemma_apex (J : SimpleGraph V) (s : ℕ) (hs : 1 ≤ s) (u : V)
    (h : HasKMinor (J.induce (J.neighborSet u)) s) : HasKMinor J (s + 1) := by
  have _ := hs
  obtain ⟨X, hX⟩ := h
  -- `(X₁, …, X_s, {u})`, the `X i` mapped into `V(J)`
  let Y : Fin (s + 1) → Set V := Fin.lastCases {u} (fun i => Subtype.val '' X i)
  have hYc : ∀ i : Fin s, Y i.castSucc = Subtype.val '' X i := fun i => by simp [Y]
  have hYl : Y (Fin.last s) = {u} := by simp [Y]
  have hsubN : ∀ i : Fin s, Subtype.val '' X i ⊆ J.neighborSet u := by
    rintro i _ ⟨x, -, rfl⟩; exact x.2
  have hu : ∀ i : Fin s, u ∉ Subtype.val '' X i := by
    intro i hu
    exact J.loopless.irrefl u (hsubN i hu)
  have hconn : ∀ i : Fin s, ConnIn J (Subtype.val '' X i) := by
    intro i
    obtain ⟨-, hc⟩ := (connected_induce_iff _).mp (hX.connected i)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := hc x hx y hy
    have key : ∀ b, Relation.ReflTransGen (inAdj (J.induce (J.neighborSet u)) (X i)) x b →
        Relation.ReflTransGen (inAdj J (Subtype.val '' X i)) x.1 b.1 := by
      intro b hb
      induction hb with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.tail ⟨⟨_, hbc.1, rfl⟩, ⟨_, hbc.2.1, rfl⟩, hbc.2.2⟩
    exact key y h
  refine ⟨Y, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hYl]; exact Set.singleton_nonempty u
    · rw [hYc]; exact (hX.nonempty i).image _
  · -- disjointness
    have hd : ∀ i : Fin s, Disjoint (Y i.castSucc) (Y (Fin.last s)) := by
      intro i; rw [hYc, hYl, Set.disjoint_singleton_right]; exact hu i
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => exact (hd j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact hd i
      | cast j =>
        rw [hYc, hYc]
        have hij' : i ≠ j := fun h => hij (by rw [h])
        exact (Set.disjoint_image_iff Subtype.val_injective).mpr (hX.disjoint i j hij')
  · intro i
    rw [connected_induce_iff]
    induction i using Fin.lastCases with
    | last => rw [hYl]; exact ⟨Set.singleton_nonempty u, connIn_singleton u⟩
    | cast i => rw [hYc]; exact ⟨(hX.nonempty i).image _, hconn i⟩
  · -- adjacency: `u` is adjacent to every vertex of every `X i`
    have hl : ∀ i : Fin s, ∃ x ∈ Y i.castSucc, ∃ y ∈ Y (Fin.last s), J.Adj x y := by
      intro i
      obtain ⟨x, hx⟩ := hX.nonempty i
      refine ⟨x.1, by rw [hYc]; exact ⟨x, hx, rfl⟩, u, by rw [hYl]; rfl, ?_⟩
      exact (x.2 : J.Adj u x.1).symm
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        obtain ⟨x, hx, y, hy, hxy⟩ := hl j
        exact ⟨y, hy, x, hx, hxy.symm⟩
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact hl i
      | cast j =>
        have hij' : i ≠ j := fun h => hij (by rw [h])
        obtain ⟨x, hx, y, hy, hxy⟩ := hX.adj i j hij'
        exact ⟨x.1, by rw [hYc]; exact ⟨x, hx, rfl⟩, y.1, by rw [hYc]; exact ⟨y, hy, rfl⟩, hxy⟩

end Models

end KtMinor45
