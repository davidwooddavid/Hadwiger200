import HadwigerConstant.Paths.WeightedSplitCertificate
import HadwigerConstant.Flows.Walks
import HadwigerConstant.Flows.Levels
import HadwigerConstant.Flows.SupportedCirculation

/-!
# The literal network of the weighted augmentation

The arc labels below retain all four kinds of arcs used in paper
`path:weighted`. Inadmissible graph, gate and sink labels have capacity
zero. This permits a finite labelled-arc type without altering the
network. A graph walk is routed through precisely its vertex arcs,
successive graph arcs and final sink arc.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows

universe u

inductive Node (V : Type u)
  | minus (v : V)
  | plus (v : V)
  | gate
  | sink
  deriving DecidableEq, Fintype

inductive Arc (V : Type u)
  | vertex (v : V)
  | graph (u v : V)
  | gate (v : V)
  | sink (v : V)
  deriving DecidableEq, Fintype

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T : Finset V} {a : ℕ}

noncomputable abbrev network (G : SimpleGraph V) (W C T K : Finset V) (a : ℕ) :
    Network (Node V) (Arc V) where
  tail
    | .vertex v => .minus v
    | .graph u _ => .plus u
    | .gate _ => .gate
    | .sink v => .plus v
  head
    | .vertex v => .plus v
    | .graph _ v => .minus v
    | .gate v => .minus v
    | .sink _ => .sink
  capacity
    | .vertex _ => 1
    | .graph u v => if G.Adj u v ∧ u ∉ T ∧ v ∉ W ∪ C then 4 * a + 1 else 0
    | .gate v => if v ∈ C then 4 * a + 1 else 0
    | .sink v => if v ∈ T then 4 * a + 1 else 0
  cost
    | .vertex v => outsideWeight K v
    | _ => 0

variable (K : Finset V)

noncomputable def route {x y : V} (p : G.Walk x y) :
    (network G W C T K a).Walk (.minus x) .sink :=
  match p with
  | @SimpleGraph.Walk.nil _ _ x =>
      Network.Walk.cons (Arc.vertex x)
        (Network.Walk.cons (Arc.sink x) (Network.Walk.nil Node.sink))
  | @SimpleGraph.Walk.cons _ _ x z y _ p =>
      Network.Walk.cons (Arc.vertex x) (Network.Walk.cons (Arc.graph x z) (route p))

omit [Fintype V] in
theorem route_vertex {x y : V} (p : G.Walk x y) (v : V) :
    (route (W := W) (C := C) (T := T) (a := a) K p).flow (.vertex v) = p.support.count v := by
  induction p with
  | nil =>
      rename_i u
      by_cases hv : v = u
      · simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow,
          hv]
      · simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow,
          hv, Ne.symm hv]
  | @cons x z y h p ih =>
      by_cases hv : v = x
      · subst v
        simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow, ih, Nat.add_comm]
      · simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow, ih, hv, Ne.symm hv]

omit [Fintype V] in
theorem route_graph_le_vertex {x y : V} (p : G.Walk x y) (v w : V) :
    (route (W := W) (C := C) (T := T) (a := a) K p).flow (.graph v w) ≤
      (route (W := W) (C := C) (T := T) (a := a) K p).flow (.vertex v) := by
  induction p with
  | nil => simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow]
  | @cons x z y h p ih =>
      by_cases hv : v = x
      · subst v
        by_cases hw : w = z
        · subst w
          simpa [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow] using Nat.add_le_add_left ih 1
        · simpa [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow, hw] using ih.trans (Nat.le_add_left _ _)
      · simpa [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow, hv] using ih

omit [Fintype V] in
theorem route_gate {x y : V} (p : G.Walk x y) (v : V) :
    (route (W := W) (C := C) (T := T) (a := a) K p).flow (.gate v) = 0 := by
  induction p with
  | nil => simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow]
  | cons h p ih => simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow, ih]

omit [Fintype V] in
theorem route_sink {x y : V} (p : G.Walk x y) (v : V) :
    (route (W := W) (C := C) (T := T) (a := a) K p).flow (.sink v) =
      if v = y then 1 else 0 := by
  induction p with
  | nil => simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow]
  | cons h p ih => simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow, ih]

omit [Fintype V] in
theorem route_cost {x y : V} (p : G.Walk x y) :
    (route (W := W) (C := C) (T := T) (a := a) K p).cost =
      (p.support.map (outsideWeight K)).sum := by
  induction p with
  | nil => simp [route, Network.Walk.cost, network]
  | cons h p ih => simp [route, Network.Walk.cost, network, ih]

omit [Fintype V] in
/-- Every positive graph-arc flow is an actual successive step of the graph walk. -/
theorem route_graph_positive {x y : V} (p : G.Walk x y) (v w : V)
    (hpos : 0 < (route (W := W) (C := C) (T := T) (a := a) K p).flow (.graph v w)) :
    ∃ n, n < p.length ∧ p.getVert n = v ∧ p.getVert (n + 1) = w := by
  induction p with
  | nil => simp [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow] at hpos
  | @cons x z y h p ih =>
      by_cases he : v = x ∧ w = z
      · exact ⟨0, by simp, by simp [he.1], by simp [he.2]⟩
      · have hp : 0 < (route (W := W) (C := C) (T := T) (a := a) K p).flow (.graph v w) := by
          simpa [-Network.Walk.flow_eq_count, route, Network.Walk.flow, Network.unitFlow, he] using hpos
        obtain ⟨n, hn, hv, hw⟩ := ih hp
        exact ⟨n + 1, by simpa using Nat.succ_lt_succ hn, by simpa using hv, by simpa using hw⟩

assert_no_sorry route_vertex
assert_no_sorry route_cost
#print axioms route_vertex

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
