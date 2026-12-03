import HadwigerConstant.Paths.Geodesic

/-!
# The two-edge shortcut with two omitted internal vertices

Part(ii) of Lemma6.6 needs a vertex-count improvement, rather than just
a shorter path. These support lemmas ensure that two positive-cost
vertices strictly between the chosen neighbours really disappear.
-/

set_option autoImplicit false
namespace HadwigerConstant.Paths.GraphPath

open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A simple path's prefix cannot contain a later indexed vertex. -/
lemma getVert_not_mem_take (p : GraphPath G) {a b : ℕ} (hab : a < b) (hb : b ≤ p.length) :
    p.walk.getVert b ∉ (p.walk.take a).support := by
  intro h
  obtain ⟨n, heq, hn⟩ := (p.walk.take a).mem_support_iff_exists_getVert.mp h
  rw [SimpleGraph.Walk.take_getVert] at heq
  have hmin : min a n ≤ p.walk.length := by
    have hle := Nat.min_le_left a n
    change b ≤ p.walk.length at hb
    omega
  have hi := p.simple.getVert_injOn hmin hb heq
  have hle := Nat.min_le_left a n
  omega

/-- A simple path's suffix cannot contain an earlier indexed vertex. -/
lemma getVert_not_mem_drop (p : GraphPath G) {b d : ℕ} (hbd : b < d) (hd : d ≤ p.length) :
    p.walk.getVert b ∉ (p.walk.drop d).support := by
  intro h
  obtain ⟨n, heq, hn⟩ := (p.walk.drop d).mem_support_iff_exists_getVert.mp h
  rw [SimpleGraph.Walk.drop_getVert] at heq
  have hdn : d + n ≤ p.walk.length := by
    simp only [SimpleGraph.Walk.drop_length] at hn
    change d ≤ p.walk.length at hd
    omega
  have hb : b ≤ p.walk.length := by change d ≤ p.walk.length at hd; omega
  have hi := p.simple.getVert_injOn hdn hb heq
  omega

/-- A two-edge shortcut retains the original endpoints, adds at most its
exterior vertex, and omits every old vertex strictly between its joins. -/
theorem exists_shortcut (p : GraphPath G) (v : V) (hv : v ∉ p.vertices)
    (a d : ℕ) (ha : a ≤ p.length) (hd : d ≤ p.length)
    (hva : G.Adj v (p.walk.getVert a)) (hvd : G.Adj v (p.walk.getVert d)) :
    ∃ q : GraphPath G, q.start = p.start ∧ q.finish = p.finish ∧
      q.vertices ⊆ p.vertices ∪ {v} ∧
      ∀ b, a < b → b < d → p.walk.getVert b ∉ q.vertices := by
  let w : G.Walk p.start p.finish :=
    (p.walk.take a).append (.cons hva.symm (.cons hvd (p.walk.drop d)))
  have htake : ∀ x ∈ (p.walk.take a).support, x ∈ p.vertices :=
    fun _ hx => (p.walk.isSubwalk_take a).support_subset hx
  have hdrop : ∀ x ∈ (p.walk.drop d).support, x ∈ p.vertices :=
    fun _ hx => (p.walk.isSubwalk_drop d).support_subset hx
  have hsub : ∀ x ∈ w.support, x ∈ p.vertices ∪ {v} := by
    intro x hx
    simp only [w, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with hx | hx | rfl | hx
    · exact Or.inl (htake x hx)
    · subst x
      exact Or.inl (htake _ (p.walk.take a).end_mem_support)
    · exact Or.inr rfl
    · exact Or.inl (hdrop x hx)
  refine ⟨GraphPath.ofWalk w, rfl, rfl, ?_, ?_⟩
  · intro x hx
    exact hsub x (GraphPath.ofWalk_vertices_subset w hx)
  · intro b hab hbd hbq
    have hw := GraphPath.ofWalk_vertices_subset w hbq
    have hb : b ≤ p.length := by omega
    simp only [w, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with h | h | h | h
    · exact p.getVert_not_mem_take hab hb h
    · have heq := p.simple.getVert_injOn hb ha h
      omega
    · exact hv (h ▸ p.walk.getVert_mem_support b)
    · exact p.getVert_not_mem_drop hbd hd h

end HadwigerConstant.Paths.GraphPath
