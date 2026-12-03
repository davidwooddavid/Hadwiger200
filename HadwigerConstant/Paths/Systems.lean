import Mathlib

/-!
# Minimum-length path systems

These are the path-system definitions preceding paper Lemma `path:geodesic`.
The endpoints of a competing system may change, and internal vertices may
lie in either endpoint set. The first geodesic conclusion is proved by the
paper's truncation argument. One-vertex paths and the empty family are allowed.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A path with its endpoints recorded, in the paper's vertex-simple convention. -/
structure GraphPath (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish
  simple : walk.IsPath

namespace GraphPath

def vertices (p : GraphPath G) : Set V := {x | x ∈ p.walk.support}
def length (p : GraphPath G) : ℕ := p.walk.length

@[simp] lemma start_mem (p : GraphPath G) : p.start ∈ p.vertices := p.walk.start_mem_support
@[simp] lemma finish_mem (p : GraphPath G) : p.finish ∈ p.vertices := p.walk.end_mem_support

/-- Truncate the initial segment, as in `path:geodesic` (i). -/
noncomputable def dropUntil (p : GraphPath G) (x : V) (hx : x ∈ p.vertices) : GraphPath G := by
  classical
  exact ⟨x, p.finish, p.walk.dropUntil x hx, p.simple.dropUntil hx⟩

/-- Truncate the final segment, as in `path:geodesic` (i). -/
noncomputable def takeUntil (p : GraphPath G) (x : V) (hx : x ∈ p.vertices) : GraphPath G := by
  classical
  exact ⟨p.start, x, p.walk.takeUntil x hx, p.simple.takeUntil hx⟩

lemma vertices_dropUntil_subset (p : GraphPath G) (x : V) (hx : x ∈ p.vertices) :
    (p.dropUntil x hx).vertices ⊆ p.vertices := by
  classical
  exact p.walk.support_dropUntil_subset_support hx

lemma vertices_takeUntil_subset (p : GraphPath G) (x : V) (hx : x ∈ p.vertices) :
    (p.takeUntil x hx).vertices ⊆ p.vertices := by
  classical
  exact p.walk.support_takeUntil_subset_support hx

lemma length_dropUntil_lt (p : GraphPath G) (x : V) (hx : x ∈ p.vertices)
    (hne : x ≠ p.start) : (p.dropUntil x hx).length < p.length := by
  classical
  exact SimpleGraph.Walk.length_dropUntil_lt_length hx hne

lemma length_takeUntil_lt (p : GraphPath G) (x : V) (hx : x ∈ p.vertices)
    (hne : x ≠ p.finish) : (p.takeUntil x hx).length < p.length := by
  classical
  exact SimpleGraph.Walk.length_takeUntil_lt_length hx hne

/-- Connectedness of the path's vertex set, using mathlib's walk-support theorem. -/
lemma connected_vertices (p : GraphPath G) : (G.induce p.vertices).Connected :=
  p.walk.connected_induce_support

/-- Erasing repeated vertices gives a path on a subset of a walk's support. -/
noncomputable def ofWalk {a b : V} (p : G.Walk a b) : GraphPath G := by
  classical
  exact ⟨a, b, p.bypass, p.bypass_isPath⟩

lemma ofWalk_vertices_subset {a b : V} (p : G.Walk a b) :
    (ofWalk p).vertices ⊆ {x | x ∈ p.support} := by
  classical
  exact p.support_bypass_subset_support

lemma ofWalk_length_le {a b : V} (p : G.Walk a b) : (ofWalk p).length ≤ p.length := by
  classical
  have h := p.support_bypass_sublist_support.length_le
  simp only [SimpleGraph.Walk.length_support] at h
  exact Nat.le_of_succ_le_succ h

end GraphPath

/-- The systems in Section 6.2 have disjoint vertex sets, without prescribed pairing. -/
structure PathSystem (G : SimpleGraph V) (A B : Set V) (q : ℕ) where
  path : Fin q → GraphPath G
  start_mem : ∀ i, (path i).start ∈ A
  finish_mem : ∀ i, (path i).finish ∈ B
  disjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices

namespace PathSystem

variable {A B : Set V} {q : ℕ}

def length (Q : PathSystem G A B q) : ℕ := ∑ i, (Q.path i).length

def vertices (Q : PathSystem G A B q) : Set V := {x | ∃ i, x ∈ (Q.path i).vertices}

/-- The same number of paths is fixed. Starts, ends and pairing may change. -/
def IsMinimum (Q : PathSystem G A B q) : Prop := ∀ Q' : PathSystem G A B q, Q.length ≤ Q'.length

/-- A subpath can replace one member while preserving disjointness and the endpoint sets. -/
def replace (Q : PathSystem G A B q) (i : Fin q) (p : GraphPath G)
    (hp : p.vertices ⊆ (Q.path i).vertices) (ha : p.start ∈ A) (hb : p.finish ∈ B) :
    PathSystem G A B q where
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
    have hsub (j : Fin q) :
        (Function.update Q.path i p j).vertices ⊆ (Q.path j).vertices := by
      by_cases h : j = i
      · subst j; simpa using hp
      · simp [Function.update_of_ne h]
    intro j k hjk
    exact (Q.disjoint hjk).mono (hsub j) (hsub k)

/-- A strict shortening of one path strictly shortens the system. -/
lemma length_replace_lt (Q : PathSystem G A B q) (i : Fin q) (p : GraphPath G)
    (hp : p.vertices ⊆ (Q.path i).vertices) (ha : p.start ∈ A) (hb : p.finish ∈ B)
    (hlen : p.length < (Q.path i).length) : (Q.replace i p hp ha hb).length < Q.length := by
  apply Finset.sum_lt_sum
  · intro j _
    by_cases h : j = i
    · subst j; simpa [replace] using hlen.le
    · simp [replace, Function.update_of_ne h]
  · exact ⟨i, Finset.mem_univ i, by simpa [replace] using hlen⟩

/-- `path:geodesic` (i): a vertex in the start set can occur only as the start. -/
theorem IsMinimum.start_unique (Q : PathSystem G A B q) (hQ : Q.IsMinimum)
    (i : Fin q) (x : V) (hx : x ∈ (Q.path i).vertices) (ha : x ∈ A) :
    x = (Q.path i).start := by
  by_contra hne
  let p := (Q.path i).dropUntil x hx
  have hp := (Q.path i).vertices_dropUntil_subset x hx
  have hb : p.finish ∈ B := Q.finish_mem i
  have hlt := Q.length_replace_lt i p hp ha hb ((Q.path i).length_dropUntil_lt x hx hne)
  exact (not_lt_of_ge (hQ (Q.replace i p hp ha hb))) hlt

/-- `path:geodesic` (i): a vertex in the end set can occur only as the end. -/
theorem IsMinimum.finish_unique (Q : PathSystem G A B q) (hQ : Q.IsMinimum)
    (i : Fin q) (x : V) (hx : x ∈ (Q.path i).vertices) (hb : x ∈ B) :
    x = (Q.path i).finish := by
  by_contra hne
  let p := (Q.path i).takeUntil x hx
  have hp := (Q.path i).vertices_takeUntil_subset x hx
  have ha : p.start ∈ A := Q.start_mem i
  have hlt := Q.length_replace_lt i p hp ha hb ((Q.path i).length_takeUntil_lt x hx hne)
  exact (not_lt_of_ge (hQ (Q.replace i p hp ha hb))) hlt

/-- The exact internal-vertex conclusion in paper `path:geodesic` (i). -/
theorem IsMinimum.internal_not_mem_endsets (Q : PathSystem G A B q) (hQ : Q.IsMinimum)
    (i : Fin q) (x : V) (hx : x ∈ (Q.path i).vertices)
    (hstart : x ≠ (Q.path i).start) (hfinish : x ≠ (Q.path i).finish) : x ∉ A ∪ B := by
  intro h
  rcases h with ha | hb
  · exact hstart (hQ.start_unique Q i x hx ha)
  · exact hfinish (hQ.finish_unique Q i x hx hb)

/-- The empty path family is permitted by the paper's definitions. -/
def empty (G : SimpleGraph V) (A B : Set V) : PathSystem G A B 0 where
  path i := Fin.elim0 i
  start_mem i := Fin.elim0 i
  finish_mem i := Fin.elim0 i
  disjoint := by intro i; exact Fin.elim0 i

/-- If a system exists, a minimum-length system exists by well ordering of lengths. -/
theorem exists_minimum (h : Nonempty (PathSystem G A B q)) :
    ∃ Q : PathSystem G A B q, Q.IsMinimum := by
  classical
  have hex : ∃ n : ℕ, ∃ Q : PathSystem G A B q, Q.length = n := by
    obtain ⟨Q⟩ := h
    exact ⟨Q.length, Q, rfl⟩
  obtain ⟨Q, hQ⟩ := Nat.find_spec hex
  refine ⟨Q, ?_⟩
  intro Q'
  rw [hQ]
  exact Nat.find_min' hex ⟨Q', rfl⟩

end PathSystem
end HadwigerConstant.Paths
