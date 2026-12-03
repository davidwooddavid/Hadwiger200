import HadwigerConstant.Paths.MinCostPaths

/-!
# Source-preserving extraction with directed successor data

Relative augmentation must retain each compulsory initial source. The
earlier Menger interface recorded only endpoint-set membership. This file
also retains the actual first source image and every directed successor.
Injectivity rules out every cycle reachable from a source, so the walk
constructed along the assignment is already vertex-simple.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.DirectedExtraction

open Menger Menger.Extraction
open scoped Classical

universe u v
variable {V : Type u} {W : Type v} {q : ℕ}

/-- Backward cancellation propagates a reachable cycle back to a source, which has no predecessor. -/
theorem reachable_no_cycle {f : (V ⊕ Fin q) → (V ⊕ W)} (hf : Function.Injective f)
    {i : Fin q} {x : V ⊕ Fin q} (hx : Reach f (.inr i) x) :
    ¬ Relation.TransGen (Step f) x x := by
  induction hx with
  | refl =>
      intro hc
      obtain ⟨y, _, hedge⟩ := Relation.TransGen.tail'_iff.mp hc
      exact hedge.elim
  | @tail y x hy hedge ih =>
      intro hc
      obtain ⟨z, hpath, hlast⟩ := Relation.TransGen.tail'_iff.mp hc
      have heq := predecessor_unique hf hedge hlast
      subst z
      exact ih (Relation.TransGen.head' hedge hpath)

variable {G : SimpleGraph V} {A B : Finset V}

/-- The original-vertex successor relation retains orientations, including omitted graph arcs. -/
def Successor (f : (V ⊕ Fin q) → (V ⊕ ↥B)) (v w : V) : Prop := f (.inl v) = .inl w

theorem reachable_walk_with_successors {f : (V ⊕ Fin q) → (V ⊕ ↥B)}
    (hf : Function.Injective f) (hallow : ∀ x, Hall.Allowed G A B q x (f x)) (i : Fin q)
    {a : V} (hstart : f (.inr i) = .inl a) {x : V ⊕ Fin q} (hx : Reach f (.inr i) x) :
    x = .inr i ∨ ∃ v, x = .inl v ∧ ∃ p : G.Walk a v,
      p.support.IsChain (Successor f) ∧ ∀ z ∈ p.support, Reach f (.inr i) (.inl z) := by
  induction hx with
  | refl => exact Or.inl rfl
  | @tail y x hy hedge ih =>
      cases x with
      | inr k => exact hedge.elim
      | inl v =>
          have hv : Reach f (.inr i) (.inl v) := hy.tail hedge
          refine Or.inr ⟨v, rfl, ?_⟩
          rcases ih with heq | ⟨w, heq, p, hchain, hp⟩
          · subst y
            have hav : a = v := Sum.inl.inj (hstart.symm.trans hedge)
            subst v
            refine ⟨.nil, by simp, ?_⟩
            intro z hz
            have hza : z = a := by simpa using hz
            subst z
            exact hv
          · subst y
            have hadj : G.Adj w v := by
              have h := hallow (.inl w)
              rw [hedge] at h
              rcases h with hsame | hadj
              · subst v
                exact (MinCost.reachable_not_self hf hy hedge).elim
              · exact hadj
            refine ⟨p.concat hadj, ?_, ?_⟩
            · rw [SimpleGraph.Walk.support_concat]
              apply hchain.append (by simp)
              intro x hx y hy'
              have hlast : p.support.getLast? = some w := by
                rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]
              simp only [hlast, Option.mem_some_iff] at hx
              simp only [List.head?_cons, Option.mem_some_iff] at hy'
              subst x
              subst y
              exact hedge
            · intro z hz
              simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
              rcases hz with hz | rfl
              · exact hp z hz
              · exact hv

/-- The directed walk in one source orbit has no repeated vertex. -/
theorem successor_walk_isPath {f : (V ⊕ Fin q) → (V ⊕ ↥B)} (hf : Function.Injective f)
    {i : Fin q} {a b : V} (p : G.Walk a b) (hchain : p.support.IsChain (Successor f))
    (horbit : ∀ z ∈ p.support, Reach f (.inr i) (.inl z)) : p.IsPath := by
  have hc : p.support.IsChain (Relation.TransGen (Successor f)) :=
    hchain.imp (fun _ _ h => Relation.TransGen.single h)
  have hp := List.isChain_iff_pairwise.mp hc
  apply SimpleGraph.Walk.IsPath.mk'
  apply List.nodup_iff_pairwise_ne.mpr
  apply hp.imp_of_mem
  intro x y hx _ hxy heq
  subst y
  have hcycle : Relation.TransGen (Step f) (.inl x) (.inl x) :=
    hxy.lift (fun v : V => (Sum.inl v : V ⊕ Fin q)) (fun _ _ h => h)
  exact reachable_no_cycle hf (horbit x hx) hcycle

variable [Fintype V]

/-- An actual simple graph path retains the prescribed first vertex and every directed successor. -/
theorem exists_path_from_source {f : (V ⊕ Fin q) → (V ⊕ ↥B)}
    (hf : Function.Injective f) (hallow : ∀ x, Hall.Allowed G A B q x (f x)) (i : Fin q)
    {a : V} (hstart : f (.inr i) = .inl a) :
    ∃ p : GraphPath G, p.start = a ∧ p.finish ∈ B ∧
      p.walk.support.IsChain (Successor f) ∧ ∀ z ∈ p.vertices, Reach f (.inr i) (.inl z) := by
  obtain ⟨x, b, hx, hlast⟩ := exists_reachable_sink hf i
  have hxb : x = .inl b.val := by
    cases x with
    | inl v => have h := hallow (.inl v); rw [hlast] at h; exact congrArg Sum.inl h
    | inr k => have h := hallow (.inr k); simp [hlast, Hall.Allowed] at h
  rw [hxb] at hx
  rcases reachable_walk_with_successors hf hallow i hstart hx with heq | ⟨v, heq, p, hchain, hp⟩
  · cases heq
  · have hvb : b.val = v := Sum.inl.inj heq
    subst v
    exact ⟨⟨a, b.val, p, successor_walk_isPath hf p hchain hp⟩, rfl, b.property, hchain, hp⟩

omit [Fintype V] in
/-- Every nonfinal path vertex retains an outgoing original assignment transition. -/
theorem successor_of_not_finish {f : (V ⊕ Fin q) → (V ⊕ ↥B)} (p : GraphPath G)
    (hchain : p.walk.support.IsChain (Successor f)) {v : V}
    (hv : v ∈ p.vertices) (hne : v ≠ p.finish) : ∃ w ∈ p.vertices, Successor f v w := by
  obtain ⟨n, hn, hnle⟩ := p.walk.mem_support_iff_exists_getVert.mp hv
  have hnlt : n < p.walk.length := by
    by_contra hnot
    have heq : n = p.walk.length := by omega
    subst n
    exact hne (by simpa using hn.symm)
  have hstep := List.isChain_iff_getElem.mp hchain n (by simp; omega)
  rw [p.walk.support_getElem_eq_getVert, p.walk.support_getElem_eq_getVert] at hstep
  exact ⟨p.walk.getVert (n + 1), p.walk.getVert_mem_support _, by simpa [hn] using hstep⟩

omit [Fintype V] in
/-- Every noninitial path vertex retains an incoming original assignment transition. -/
theorem predecessor_of_not_start {f : (V ⊕ Fin q) → (V ⊕ ↥B)} (p : GraphPath G)
    (hchain : p.walk.support.IsChain (Successor f)) {v : V}
    (hv : v ∈ p.vertices) (hne : v ≠ p.start) : ∃ w ∈ p.vertices, Successor f w v := by
  obtain ⟨n, hn, hnle⟩ := p.walk.mem_support_iff_exists_getVert.mp hv
  have hnpos : 0 < n := by
    by_contra hnot
    have heq : n = 0 := by omega
    subst n
    exact hne (by simpa using hn.symm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
  have hstep := List.isChain_iff_getElem.mp hchain k (by simp; omega)
  rw [p.walk.support_getElem_eq_getVert, p.walk.support_getElem_eq_getVert] at hstep
  exact ⟨p.walk.getVert k, p.walk.getVert_mem_support _, by simpa [hn] using hstep⟩

assert_no_sorry exists_path_from_source
#print axioms exists_path_from_source
assert_no_sorry predecessor_of_not_start

end HadwigerConstant.Paths.DirectedExtraction
