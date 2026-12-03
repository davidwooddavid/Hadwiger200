import HadwigerConstant.Paths.MinCostPathEncoding
import HadwigerConstant.Paths.IntervalDensity

/-!
# The minimum-path-system density lemma

The exact graph/assignment objective correspondence supplies minimum-cost
potentials for the given system. Identity arcs give positive intervals,
matched successor arcs make consecutive endpoints equal, and graph arcs
force intersection. The separately proved interval count completes paper
`path:density` for every subset of the system's vertices.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.MinCost

open Graph
open scoped Classical

/-- Consecutive positive intervals in a sequence are ordered throughout the sequence. -/
theorem sequence_interval_order (left right : ℕ → ℝ) (length : ℕ)
    (hpositive : ∀ n, n ≤ length → left n < right n)
    (hnext : ∀ n, n < length → right n = left (n + 1))
    {m n : ℕ} (hmn : m < n) (hn : n ≤ length) : right m ≤ left n := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
      by_cases hmn' : m = n
      · subst m
        exact le_of_eq (hnext n (by omega))
      · calc
          right m ≤ left n := ih (by omega) (by omega)
          _ ≤ right n := (hpositive n (by omega)).le
          _ = left (n + 1) := hnext n (by omega)

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {q : ℕ}

/-- The interval representation is constructed for the given minimum system, not an alternative one. -/
theorem minimum_system_has_intervals (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hQ : Q.IsMinimum) : Nonempty (IntervalRepresentation (G.induce Q.vertices) q) := by
  classical
  let f := PathEncoding.assignment Q
  obtain ⟨pL, pR, hforward, htight⟩ :=
    Assignment.minimum_has_bipartite_potentials (vertexCost (fun _ => (1 : ℝ))) f
      (PathEncoding.minimum_assignment_of_minimum_system Q hQ)
  let left : V → ℝ := fun v => pR (.inl v)
  let right : V → ℝ := fun v => pL (.inl v) + 1
  have hpositive (v : V) : left v < right v := by
    have h := hforward (.inl v) (.inl v) (Or.inl rfl)
    simp [vertexCost] at h
    dsimp [left, right]
    linarith
  have hnext (i : Fin q) (n : ℕ) (hn : n < (Q.path i).length) :
      right ((Q.path i).walk.getVert n) = left ((Q.path i).walk.getVert (n + 1)) := by
    have h := htight (.inl ((Q.path i).walk.getVert n))
    have he := PathEncoding.assignment_successor Q i n hn
    change f.map (.inl ((Q.path i).walk.getVert n)) =
      .inl ((Q.path i).walk.getVert (n + 1)) at he
    rw [he] at h
    have hne := ((Q.path i).walk.adj_getVert_succ hn).ne
    simpa [left, right, vertexCost, hne] using h.symm
  let family : Q.vertices → Fin q := fun v => v.property.choose
  have hfamily (v : Q.vertices) : v.val ∈ (Q.path (family v)).vertices := v.property.choose_spec
  refine ⟨⟨fun v => left v.val, fun v => right v.val, family,
    fun v => hpositive v.val, ?_, ?_⟩⟩
  · intro v w hvw hsame
    let i := family v
    have hv : v.val ∈ (Q.path i).vertices := hfamily v
    have hw : w.val ∈ (Q.path i).vertices := by simpa [i, hsame] using hfamily w
    obtain ⟨m, hm, hmlen⟩ := (Q.path i).walk.mem_support_iff_exists_getVert.mp hv
    obtain ⟨n, hn, hnlen⟩ := (Q.path i).walk.mem_support_iff_exists_getVert.mp hw
    have hmn : m ≠ n := by
      intro heq
      apply hvw
      apply Subtype.ext
      exact hm.symm.trans (heq ▸ hn)
    rcases lt_or_gt_of_ne hmn with hmn | hnm
    · left
      have h := sequence_interval_order
        (fun k => left ((Q.path i).walk.getVert k))
        (fun k => right ((Q.path i).walk.getVert k)) (Q.path i).length
        (fun k _ => hpositive _) (hnext i) hmn hnlen
      simpa [hm, hn] using h
    · right
      have h := sequence_interval_order
        (fun k => left ((Q.path i).walk.getVert k))
        (fun k => right ((Q.path i).walk.getVert k)) (Q.path i).length
        (fun k _ => hpositive _) (hnext i) hnm hmlen
      simpa [hm, hn] using h
  · intro v w hvw
    have hne : v.val ≠ w.val := (show G.Adj v.val w.val from hvw).ne
    have h₁ := hforward (.inl v.val) (.inl w.val) (Or.inr hvw)
    have h₂ := hforward (.inl w.val) (.inl v.val) (Or.inr hvw.symm)
    constructor
    · simpa [left, right, vertexCost, hne.symm] using h₂
    · simpa [left, right, vertexCost, hne] using h₁

/-- Restrict interval data to an original-graph vertex set contained in the system. -/
def intervals_on_subset (Q : PathSystem G (A : Set V) (B : Set V) q)
    (I : IntervalRepresentation (G.induce Q.vertices) q) (S : Set V) (hS : S ⊆ Q.vertices) :
    IntervalRepresentation (G.induce S) q where
  left v := I.left ⟨v.val, hS v.property⟩
  right v := I.right ⟨v.val, hS v.property⟩
  family v := I.family ⟨v.val, hS v.property⟩
  positive _ := I.positive _
  ordered _ _ hvw hfamily := I.ordered _ _
    (fun heq => hvw (Subtype.ext (congrArg (fun z : Q.vertices => z.val) heq))) hfamily
  intersects _ _ hadj := I.intersects _ _ hadj

/-- Paper `path:density` (Lemma 6.4), with its exact coefficient and every induced subset. -/
theorem minimum_system_density (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hQ : Q.IsMinimum) (hq : 1 ≤ q) (S : Set V) (hS : S ⊆ Q.vertices) :
    (edgeCount (G.induce S) : ℝ) ≤ ((3 * (q : ℝ) - 1) / 2) * Fintype.card S := by
  obtain ⟨I⟩ := minimum_system_has_intervals Q hQ
  exact (intervals_on_subset Q I S hS).real_edge_count_bound hq

/-- Paper `path:density` for arbitrary vertex sets, with no finset representation in its interface. -/
theorem path_density {A B : Set V} (Q : PathSystem G A B q) (hQ : Q.IsMinimum)
    (hq : 1 ≤ q) (S : Set V) (hS : S ⊆ Q.vertices) :
    (edgeCount (G.induce S) : ℝ) ≤ ((3 * (q : ℝ) - 1) / 2) * Fintype.card S := by
  classical
  let A₀ := A.toFinset
  let B₀ := B.toFinset
  have hA : (A₀ : Set V) = A := by simp [A₀]
  have hB : (B₀ : Set V) = B := by simp [B₀]
  let Q₀ : PathSystem G (A₀ : Set V) (B₀ : Set V) q :=
    ⟨Q.path, (fun i => by simpa only [hA] using Q.start_mem i),
      (fun i => by simpa only [hB] using Q.finish_mem i), Q.disjoint⟩
  have hQ₀ : Q₀.IsMinimum := by
    intro P
    let P₀ : PathSystem G A B q :=
      ⟨P.path, (fun i => by simpa only [hA] using P.start_mem i),
        (fun i => by simpa only [hB] using P.finish_mem i), P.disjoint⟩
    exact hQ P₀
  exact minimum_system_density Q₀ hQ₀ hq S hS

assert_no_sorry minimum_system_has_intervals
assert_no_sorry minimum_system_density
#print axioms minimum_system_density
assert_no_sorry path_density
#print axioms path_density

end HadwigerConstant.Paths.MinCost
