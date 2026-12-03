import HadwigerConstant.Paths.Systems

/-!
# Exterior neighbours of minimum path systems

This file follows the shortening proof of `path:geodesic` (ii). A possible
rerouting uses only the old path and one vertex outside the whole system.
The first and last neighbour positions are separated by at least three
edges if the path has four neighbours of that exterior vertex.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths

open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

namespace PathSystem
variable {A B : Set V} {q : ℕ}

/-- Replace one path by a path that may also use one exterior vertex. -/
def reroute (Q : PathSystem G A B q) (i : Fin q) (v : V) (hv : v ∉ Q.vertices)
    (p : GraphPath G) (hp : p.vertices ⊆ (Q.path i).vertices ∪ {v})
    (ha : p.start ∈ A) (hb : p.finish ∈ B) : PathSystem G A B q where
  path := Function.update Q.path i p
  start_mem := by
    intro j
    by_cases h : j = i
    · subst j; simpa using ha
    · simpa [Function.update_of_ne h] using Q.start_mem j
  finish_mem := by
    intro j
    by_cases h : j = i
    · subst j; simpa using hb
    · simpa [Function.update_of_ne h] using Q.finish_mem j
  disjoint := by
    have hd (j : Fin q) (hji : j ≠ i) : Disjoint p.vertices (Q.path j).vertices := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases hp hx with hxi | hxv
      · exact Set.disjoint_left.mp (Q.disjoint hji.symm) hxi hy
      · have heq : x = v := Set.mem_singleton_iff.mp hxv
        subst x
        exact hv ⟨j, hy⟩
    intro j k hjk
    by_cases hj : j = i
    · subst j
      simpa [Function.update_of_ne hjk.symm] using hd k hjk.symm
    · by_cases hk : k = i
      · subst k
        simpa [Function.update_of_ne hj] using (hd j hj).symm
      · simpa [Function.update_of_ne hj, Function.update_of_ne hk] using Q.disjoint hjk

/-- The sum of lengths strictly decreases if the rerouted member is shorter. -/
lemma length_reroute_lt (Q : PathSystem G A B q) (i : Fin q) (v : V) (hv : v ∉ Q.vertices)
    (p : GraphPath G) (hp : p.vertices ⊆ (Q.path i).vertices ∪ {v})
    (ha : p.start ∈ A) (hb : p.finish ∈ B) (hlen : p.length < (Q.path i).length) :
    (Q.reroute i v hv p hp ha hb).length < Q.length := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst j; simpa [reroute] using hlen.le
    · simp [reroute, Function.update_of_ne h]
  · exact ⟨i, Finset.mem_univ i, by simpa [reroute] using hlen⟩

/-- Any competing walk on the old path and one exterior vertex has sufficient length.
Mathlib erases repetitions without increasing length before forming a competing system. -/
lemma IsMinimum.length_le_external_walk (Q : PathSystem G A B q) (hQ : Q.IsMinimum)
    (i : Fin q) (v : V) (hv : v ∉ Q.vertices) {a b : V}
    (p : G.Walk a b) (ha : a ∈ A) (hb : b ∈ B)
    (hp : ∀ x ∈ p.support, x ∈ (Q.path i).vertices ∪ {v}) :
    (Q.path i).length ≤ p.length := by
  by_contra hlen
  let P := GraphPath.ofWalk p
  have hP : P.vertices ⊆ (Q.path i).vertices ∪ {v} := by
    intro x hx
    exact hp x (GraphPath.ofWalk_vertices_subset p hx)
  have hlt : P.length < (Q.path i).length :=
    lt_of_le_of_lt (GraphPath.ofWalk_length_le p) (Nat.lt_of_not_ge hlen)
  exact (not_lt_of_ge (hQ (Q.reroute i v hv P hP ha hb)))
    (Q.length_reroute_lt i v hv P hP ha hb hlt)

end PathSystem

namespace GraphPath

/-- Indices of neighbours of an exterior vertex along the recorded path. -/
noncomputable def neighborPositions (p : GraphPath G) (v : V) : Finset ℕ := by
  classical
  exact (Finset.range (p.length + 1)).filter fun n => G.Adj v (p.walk.getVert n)

/-- Actual neighbours on the path, counted as vertices. -/
noncomputable def neighborsOn (p : GraphPath G) (v : V) : Finset V := by
  classical
  exact p.walk.support.toFinset.filter (G.Adj v)

lemma neighborsOn_eq_image (p : GraphPath G) (v : V) :
    p.neighborsOn v = (p.neighborPositions v).image p.walk.getVert := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hxadj⟩ := Finset.mem_filter.mp hx
    obtain ⟨n, hn, hlen⟩ := p.walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hxs)
    exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by change n < p.walk.length + 1; omega), by simpa [hn] using hxadj⟩, hn⟩
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hnrange, hnedge⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr ?_, hnedge⟩
    apply p.walk.mem_support_iff_exists_getVert.mpr
    exact ⟨n, rfl, by simpa [GraphPath.length] using Nat.le_of_lt_succ (Finset.mem_range.mp hnrange)⟩

/-- Four different neighbour vertices force first and last neighbour indices to differ
by at least three, the numerical step in `path:geodesic` (ii). -/
lemma first_last_neighbors_gap (p : GraphPath G) (v : V) (hfour : 4 ≤ (p.neighborsOn v).card) :
    ∃ a b : ℕ, a ≤ p.length ∧ b ≤ p.length ∧ a + 3 ≤ b ∧
      G.Adj v (p.walk.getVert a) ∧ G.Adj v (p.walk.getVert b) := by
  classical
  have hcard : 4 ≤ (p.neighborPositions v).card := by
    rw [p.neighborsOn_eq_image v] at hfour
    exact hfour.trans Finset.card_image_le
  have hnon : (p.neighborPositions v).Nonempty := Finset.card_pos.mp (by omega)
  let a := (p.neighborPositions v).min' hnon
  let b := (p.neighborPositions v).max' hnon
  have ha : a ∈ p.neighborPositions v := Finset.min'_mem _ hnon
  have hb : b ∈ p.neighborPositions v := Finset.max'_mem _ hnon
  have hsub : p.neighborPositions v ⊆ Finset.Icc a b := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ x hx, Finset.le_max' _ x hx⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hle
  have hgap : a + 3 ≤ b := by omega
  obtain ⟨harange, haedge⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbrange, hbedge⟩ := Finset.mem_filter.mp hb
  refine ⟨a, b, ?_, ?_, hgap, haedge, hbedge⟩
  · have := Finset.mem_range.mp harange; omega
  · have := Finset.mem_range.mp hbrange; omega

end GraphPath
namespace PathSystem

variable {A B : Set V} {q : ℕ}

/-- Paper `path:geodesic` (ii), using exactly the three shortening cases. -/
theorem IsMinimum.neighborsOn_le_three (Q : PathSystem G A B q) (hQ : Q.IsMinimum)
    (v : V) (hv : v ∉ Q.vertices) (i : Fin q) :
    ((Q.path i).neighborsOn v).card ≤ 3 := by
  classical
  by_contra hmany
  let p := Q.path i
  change ¬ (p.neighborsOn v).card ≤ 3 at hmany
  obtain ⟨a, b, ha, hb, hgap, hax, hby⟩ :=
    p.first_last_neighbors_gap v (by omega)
  have htake : ∀ x ∈ (p.walk.take a).support, x ∈ p.vertices :=
    fun _ hx => (p.walk.isSubwalk_take a).support_subset hx
  have hdrop : ∀ x ∈ (p.walk.drop b).support, x ∈ p.vertices :=
    fun _ hx => (p.walk.isSubwalk_drop b).support_subset hx
  have ha' : a ≤ p.walk.length := ha
  have hb' : b ≤ p.walk.length := hb
  by_cases hvA : v ∈ A
  · let w : G.Walk v p.finish := .cons hby (p.walk.drop b)
    have hs : ∀ x ∈ w.support, x ∈ p.vertices ∪ {v} := by
      intro x hx
      simp only [w, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl (hdrop x hx)
    have hle := hQ.length_le_external_walk Q i v hv w hvA (Q.finish_mem i) hs
    have hlen : w.length = 1 + (p.walk.length - b) := by simp [w]; omega
    rw [hlen] at hle
    change p.walk.length ≤ _ at hle
    omega
  · by_cases hvB : v ∈ B
    · let w : G.Walk p.start v := (p.walk.take a).concat hax.symm
      have hs : ∀ x ∈ w.support, x ∈ p.vertices ∪ {v} := by
        intro x hx
        simp only [w, SimpleGraph.Walk.support_concat, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inl (htake x hx)
        · exact Or.inr rfl
      have hle := hQ.length_le_external_walk Q i v hv w (Q.start_mem i) hvB hs
      have hlen : w.length = a + 1 := by simp [w, Nat.min_eq_left ha']
      rw [hlen] at hle
      change p.walk.length ≤ _ at hle
      omega
    · let w : G.Walk p.start p.finish :=
        (p.walk.take a).append (.cons hax.symm (.cons hby (p.walk.drop b)))
      have hs : ∀ x ∈ w.support, x ∈ p.vertices ∪ {v} := by
        intro x hx
        simp only [w, SimpleGraph.Walk.mem_support_append_iff,
          SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with hx | hx | rfl | hx
        · exact Or.inl (htake x hx)
        · subst x
          exact Or.inl ((p.walk.take a).end_mem_support |> htake _)
        · exact Or.inr rfl
        · exact Or.inl (hdrop x hx)
      have hle := hQ.length_le_external_walk Q i v hv w (Q.start_mem i) (Q.finish_mem i) hs
      have hlen : w.length = a + 2 + (p.walk.length - b) := by
        simp [w, Nat.min_eq_left ha']
        omega
      rw [hlen] at hle
      change p.walk.length ≤ _ at hle
      omega

end PathSystem
end HadwigerConstant.Paths
