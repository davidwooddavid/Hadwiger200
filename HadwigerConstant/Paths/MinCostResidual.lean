import HadwigerConstant.Paths.MinCostFreeEnds

/-!
# The common-source/common-sink residual certificate

The free-endpoint assignment potentials extend to every node of the
paper's vertex-split path network, including its single source and sink.
The residual arc predicate below lists exactly its forward unused vertex
arcs, reverse used vertex arcs, all forward graph/source/sink arcs, and
reverse used graph/source/sink arcs. Nonvertex capacities are q+1, so the
forward arcs remain available for a q-path system with unit vertex usage.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.MinCost.SplitResidual

open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {q : ℕ}

/-- The encoded successor of the last graph vertex is its actual sink copy. -/
theorem assignment_finish (Q : PathSystem G (A : Set V) (B : Set V) q) (i : Fin q) :
    (PathEncoding.assignment Q).map (.inl (Q.path i).finish) =
      .inr (⟨(Q.path i).finish, Q.finish_mem i⟩ : B) := by
  let b : B := ⟨(Q.path i).finish, Q.finish_mem i⟩
  have hform := List.formPerm_apply_lt_getElem (PathEncoding.nodes Q i)
    (PathEncoding.nodes_nodup Q i) ((Q.path i).length + 1)
    (by simp [PathEncoding.nodes, GraphPath.length])
  rw [PathEncoding.nodes_getVert Q i (Q.path i).length (le_refl _)] at hform
  have hget : (Q.path i).walk.getVert (Q.path i).length = (Q.path i).finish :=
    (Q.path i).walk.getVert_length
  rw [hget] at hform
  have hlast : (PathEncoding.nodes Q i)[(Q.path i).length + 1 + 1]'(by
      simp [PathEncoding.nodes, GraphPath.length]) = PathEncoding.sink b := by
    have hlen : (Q.path i).length + 1 =
        ((Q.path i).walk.support.map (PathEncoding.original (q := q) (B := B))).length := by
      simp [GraphPath.length]
    have hindex : (Q.path i).length + 1 <
        ((Q.path i).walk.support.map (PathEncoding.original (q := q) (B := B)) ++
          [PathEncoding.sink b]).length := by
      rw [List.length_append, List.length_singleton, ← hlen]
      omega
    change (((Q.path i).walk.support.map PathEncoding.original ++ [PathEncoding.sink b])[
      (Q.path i).length + 1]'hindex) = _
    have hoption : ((Q.path i).walk.support.map (PathEncoding.original (q := q) (B := B)) ++
        [PathEncoding.sink b])[(Q.path i).length + 1]? = some (PathEncoding.sink b) := by
      rw [hlen]
      simp
    exact (List.getElem?_eq_some_iff.mp hoption).choose_spec
  rw [hlast] at hform
  have hm : PathEncoding.original (Q.path i).finish ∈ PathEncoding.nodes Q i := by
    exact (PathEncoding.original_mem_nodes Q i _).mpr (Q.path i).finish_mem
  apply PathEncoding.rightNode_injective
  calc
    PathEncoding.rightNode ((PathEncoding.assignment Q).map (.inl (Q.path i).finish)) =
        PathEncoding.permutation Q (PathEncoding.original (Q.path i).finish) :=
      (PathEncoding.assignment_map Q _).symm
    _ = PathEncoding.cycle Q i (PathEncoding.original (Q.path i).finish) :=
      PathEncoding.permutation_on_nodes Q i hm
    _ = PathEncoding.sink b := hform

/-- Every inequality of the literal split residual network, including σ and τ. -/
structure Certificate (Q : PathSystem G (A : Set V) (B : Set V) q) where
  minus : V → ℝ
  plus : V → ℝ
  sigma : ℝ
  tau : ℝ
  vertex_reverse : ∀ v ∈ Q.vertices, minus v + 1 ≤ plus v
  vertex_forward : ∀ v ∉ Q.vertices, plus v ≤ minus v + 1
  graph_forward : ∀ u v, G.Adj u v → minus v ≤ plus u
  graph_reverse : ∀ i n, n < (Q.path i).length →
    plus ((Q.path i).walk.getVert n) = minus ((Q.path i).walk.getVert (n + 1))
  source_forward : ∀ a ∈ A, minus a ≤ sigma
  source_reverse : ∀ i, sigma ≤ minus (Q.path i).start
  sink_forward : ∀ b ∈ B, tau ≤ plus b
  sink_reverse : ∀ i, plus (Q.path i).finish ≤ tau

/-- Optimality supplies a common source and common sink potential, with no extra assumption. -/
theorem minimum_system_has_certificate (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hQ : Q.IsMinimum) (hq : 1 ≤ q) : Nonempty (Certificate Q) := by
  let f := FreeEnds.ofOwn (PathEncoding.assignment Q)
  obtain ⟨pL, pR, hforward, htight⟩ := Assignment.minimum_has_bipartite_potentials
    (vertexCost (fun _ => (1 : ℝ))) f (FreeEnds.minimum_of_minimum_system Q hQ)
  let minus : V → ℝ := fun v => pR (.inl v)
  let plus : V → ℝ := fun v => pL (.inl v) + 1
  let i₀ : Fin q := ⟨0, by omega⟩
  let b₀ : B := ⟨(Q.path i₀).finish, Q.finish_mem i₀⟩
  let sigma := pL (.inr i₀)
  let tau := pR (.inr b₀)
  have hstart (i : Fin q) : minus (Q.path i).start = pL (.inr i) := by
    have h := htight (.inr i)
    have he := PathEncoding.assignment_start Q i
    change f.map (.inr i) = .inl (Q.path i).start at he
    rw [he] at h
    simpa [minus, vertexCost] using h
  have hfinish (i : Fin q) : pR (.inr (⟨(Q.path i).finish, Q.finish_mem i⟩ : B)) =
      plus (Q.path i).finish := by
    have h := htight (.inl (Q.path i).finish)
    have he := assignment_finish Q i
    change f.map (.inl (Q.path i).finish) = .inr (⟨(Q.path i).finish, Q.finish_mem i⟩ : B) at he
    rw [he] at h
    simpa [plus, vertexCost] using h
  refine ⟨⟨minus, plus, sigma, tau, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v _
    have h := hforward (.inl v) (.inl v) (Or.inl rfl)
    simp [vertexCost] at h
    dsimp [minus, plus]
    linarith
  · intro v hv
    have he := (PathEncoding.assignment_fixed_iff Q v).mpr hv
    change f.map (.inl v) = .inl v at he
    have h := htight (.inl v)
    rw [he] at h
    simp [vertexCost] at h
    dsimp [minus, plus]
    linarith
  · intro u v huv
    have h := hforward (.inl u) (.inl v) (Or.inr huv)
    simpa [minus, plus, vertexCost, huv.ne] using h
  · intro i n hn
    have h := htight (.inl ((Q.path i).walk.getVert n))
    have he := PathEncoding.assignment_successor Q i n hn
    change f.map (.inl ((Q.path i).walk.getVert n)) =
      .inl ((Q.path i).walk.getVert (n + 1)) at he
    rw [he] at h
    have hne := ((Q.path i).walk.adj_getVert_succ hn).ne
    simpa [minus, plus, vertexCost, hne] using h.symm
  · intro a ha
    have h := hforward (.inr i₀) (.inl a) ha
    simpa [minus, sigma, vertexCost] using h
  · intro i
    have h := hforward (.inr i) (.inl (Q.path i₀).start) (Q.start_mem i₀)
    simp only [vertexCost, add_zero] at h
    dsimp [minus, sigma] at ⊢
    linarith [hstart i, hstart i₀]
  · intro b hb
    have h := hforward (.inl b) (.inr b₀) hb
    simpa [plus, tau, vertexCost] using h
  · intro i
    have h := hforward (.inl (Q.path i₀).finish)
      (.inr (⟨(Q.path i).finish, Q.finish_mem i⟩ : B)) (Q.finish_mem i₀)
    simp only [vertexCost] at h
    dsimp [plus, tau, b₀] at ⊢
    linarith [hfinish i, hfinish i₀]

inductive SplitNode (V : Type u)
  | sigma
  | tau
  | minus (v : V)
  | plus (v : V)

/-- Residual arcs of the paper's split network for the flow carried by Q. -/
inductive ResidualArc (Q : PathSystem G (A : Set V) (B : Set V) q) :
    SplitNode V → SplitNode V → ℝ → Prop
  | vertex_forward (v) (hv : v ∉ Q.vertices) : ResidualArc Q (.minus v) (.plus v) 1
  | vertex_reverse (v) (hv : v ∈ Q.vertices) : ResidualArc Q (.plus v) (.minus v) (-1)
  | graph_forward (u v) (huv : G.Adj u v) : ResidualArc Q (.plus u) (.minus v) 0
  | graph_reverse (i n) (hn : n < (Q.path i).length) :
      ResidualArc Q (.minus ((Q.path i).walk.getVert (n + 1))) (.plus ((Q.path i).walk.getVert n)) 0
  | source_forward (a) (ha : a ∈ A) : ResidualArc Q .sigma (.minus a) 0
  | source_reverse (i) : ResidualArc Q (.minus (Q.path i).start) .sigma 0
  | sink_forward (b) (hb : b ∈ B) : ResidualArc Q (.plus b) .tau 0
  | sink_reverse (i) : ResidualArc Q .tau (.plus (Q.path i).finish) 0

def Certificate.potential {Q : PathSystem G (A : Set V) (B : Set V) q} (C : Certificate Q) :
    SplitNode V → ℝ
  | .sigma => C.sigma
  | .tau => C.tau
  | .minus v => C.minus v
  | .plus v => C.plus v

omit [Fintype V] in
/-- The assignment certificate obeys every literal split-residual arc inequality. -/
theorem Certificate.residual_inequality {Q : PathSystem G (A : Set V) (B : Set V) q}
    (C : Certificate Q) {x y : SplitNode V} {cost : ℝ} (h : ResidualArc Q x y cost) :
    C.potential y ≤ C.potential x + cost := by
  cases h with
  | vertex_forward v hv => exact C.vertex_forward v hv
  | vertex_reverse v hv => have h := C.vertex_reverse v hv; change C.minus v ≤ C.plus v + (-1); linarith
  | graph_forward u v huv => simpa [Certificate.potential] using C.graph_forward u v huv
  | graph_reverse i n hn => simp only [Certificate.potential]; linarith [C.graph_reverse i n hn]
  | source_forward a ha => simpa [Certificate.potential] using C.source_forward a ha
  | source_reverse i => simpa [Certificate.potential] using C.source_reverse i
  | sink_forward b hb => simpa [Certificate.potential] using C.sink_forward b hb
  | sink_reverse i => simpa [Certificate.potential] using C.sink_reverse i

/-- The routed unit flow through a graph vertex counts the unique path containing it. -/
noncomputable def passingFamilies (Q : PathSystem G (A : Set V) (B : Set V) q) (v : V) :
    Finset (Fin q) := Finset.univ.filter fun i => v ∈ (Q.path i).vertices

omit [Fintype V] in
theorem passingFamilies_card_le_one (Q : PathSystem G (A : Set V) (B : Set V) q) (v : V) :
    (passingFamilies Q v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi k hk
  by_contra hik
  exact Set.disjoint_left.mp (Q.disjoint hik)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2

omit [Fintype V] in
/-- A nonvertex arc can carry at most one of the vertex-disjoint path units. -/
theorem family_subcount_lt_capacity (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hq : 1 ≤ q) (v : V) (units : Finset (Fin q)) (h : units ⊆ passingFamilies Q v) :
    units.card < q + 1 := by
  have hc := (Finset.card_le_card h).trans (passingFamilies_card_le_one Q v)
  omega

/-- The graph-arc use in the routed system, with its exact path orientation. -/
noncomputable def graphArcFamilies (Q : PathSystem G (A : Set V) (B : Set V) q) (u v : V) :
    Finset (Fin q) := Finset.univ.filter fun i => ∃ n, n < (Q.path i).length ∧
      (Q.path i).walk.getVert n = u ∧ (Q.path i).walk.getVert (n + 1) = v

omit [Fintype V] in
theorem graph_arc_forward_residual (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hq : 1 ≤ q) (u v : V) : (graphArcFamilies Q u v).card < q + 1 := by
  apply family_subcount_lt_capacity Q hq u
  intro i hi
  obtain ⟨n, _, hnu, _⟩ := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnu ▸ (Q.path i).walk.getVert_mem_support n⟩

omit [Fintype V] in
theorem source_arc_forward_residual (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hq : 1 ≤ q) (a : V) :
    (Finset.univ.filter fun i => (Q.path i).start = a).card < q + 1 := by
  apply family_subcount_lt_capacity Q hq a
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, he ▸ (Q.path i).start_mem⟩

omit [Fintype V] in
theorem sink_arc_forward_residual (Q : PathSystem G (A : Set V) (B : Set V) q)
    (hq : 1 ≤ q) (b : V) :
    (Finset.univ.filter fun i => (Q.path i).finish = b).card < q + 1 := by
  apply family_subcount_lt_capacity Q hq b
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, he ▸ (Q.path i).finish_mem⟩

inductive ResidualWalk (Q : PathSystem G (A : Set V) (B : Set V) q) :
    SplitNode V → SplitNode V → ℝ → Prop
  | nil (x) : ResidualWalk Q x x 0
  | cons {x y z c d} : ResidualArc Q x y c → ResidualWalk Q y z d → ResidualWalk Q x z (c + d)

omit [Fintype V] in
/-- Summing the literal residual inequalities along a directed walk telescopes. -/
theorem Certificate.walk_inequality {Q : PathSystem G (A : Set V) (B : Set V) q}
    (C : Certificate Q) {x y : SplitNode V} {cost : ℝ} (h : ResidualWalk Q x y cost) :
    C.potential y ≤ C.potential x + cost := by
  induction h with
  | nil => simp
  | cons harc hwalk ih =>
      have ha := C.residual_inequality harc
      linarith

omit [Fintype V] in
/-- In particular the literal split residual network has no negative directed closed walk. -/
theorem Certificate.closed_walk_nonnegative {Q : PathSystem G (A : Set V) (B : Set V) q}
    (C : Certificate Q) {x : SplitNode V} {cost : ℝ} (h : ResidualWalk Q x x cost) : 0 ≤ cost := by
  have hbound := C.walk_inequality h
  linarith

assert_no_sorry minimum_system_has_certificate
assert_no_sorry Certificate.residual_inequality
assert_no_sorry Certificate.closed_walk_nonnegative
#print axioms minimum_system_has_certificate

end HadwigerConstant.Paths.MinCost.SplitResidual
