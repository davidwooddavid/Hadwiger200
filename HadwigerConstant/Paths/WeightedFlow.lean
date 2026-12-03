import HadwigerConstant.Paths.WeightedNetwork

/-!
# A mixed system as a literal feasible integral flow

Every graph path contributes its routed unit flow. The free C paths also
receive their gate arc. All fixed W supplies remain fixed, and all arc
values retain their original labels. Disjoint path supports imply unit
vertex usage and preserve the exact outside-K objective.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows

universe u
variable {V : Type u} {G : SimpleGraph V} {W C T : Finset V} {a : ℕ}

noncomputable def flow (K : Finset V) (P : MixedSystem G W C T a) (e : Arc V) : ℕ :=
  (∑ i : W ⊕ Fin a, (route (W := W) (C := C) (T := T) (a := a) K (P.path i).walk).flow e) +
    ∑ k : Fin a, Network.unitFlow (.gate (P.path (.inr k)).start) e

theorem path_vertex_flow (K : Finset V) (P : MixedSystem G W C T a) (i : W ⊕ Fin a) (v : V) :
    (route (W := W) (C := C) (T := T) (a := a) K (P.path i).walk).flow (.vertex v) =
      if v ∈ (P.path i).vertices then 1 else 0 := by
  rw [route_vertex]
  by_cases hv : v ∈ (P.path i).vertices
  · simpa [hv] using List.count_eq_one_of_mem (P.path i).simple.support_nodup hv
  · simpa [hv] using List.count_eq_zero_of_not_mem hv

/-- Disjointness makes vertex capacities exactly the used-vertex indicator. -/
theorem flow_vertex (K : Finset V) (P : MixedSystem G W C T a) (v : V) :
    flow K P (.vertex v) = if v ∈ P.vertices then 1 else 0 := by
  simp only [flow, path_vertex_flow, Network.unitFlow, reduceCtorEq, ↓reduceIte,
    Finset.sum_const_zero, add_zero]
  by_cases hv : v ∈ P.vertices
  · obtain ⟨i, hi⟩ := hv
    rw [if_pos ⟨i, hi⟩]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hj : v ∉ (P.path j).vertices := by
        intro hj
        exact Set.disjoint_left.mp (P.disjoint hji) hj hi
      simp [hj]
    · simp
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro i _
    have hi : v ∉ (P.path i).vertices := fun hi => hv ⟨i, hi⟩
    simp [hi]

theorem flow_vertex_le_one (K : Finset V) (P : MixedSystem G W C T a) (v : V) :
    flow K P (.vertex v) ≤ 1 := by rw [flow_vertex]; split_ifs <;> omega

theorem flow_graph_le_vertex (K : Finset V) (P : MixedSystem G W C T a) (v w : V) :
    flow K P (.graph v w) ≤ flow K P (.vertex v) := by
  simp only [flow, Network.unitFlow, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero]
  exact Finset.sum_le_sum (fun i _ => route_graph_le_vertex K (P.path i).walk v w)

theorem flow_graph_positive (K : Finset V) (P : MixedSystem G W C T a) (v w : V)
    (h : 0 < flow K P (.graph v w)) :
    ∃ i n, n < (P.path i).length ∧ (P.path i).walk.getVert n = v ∧
      (P.path i).walk.getVert (n + 1) = w := by
  have hsum : 0 < ∑ i : W ⊕ Fin a,
      (route (W := W) (C := C) (T := T) (a := a) K (P.path i).walk).flow (.graph v w) := by
    simpa [flow, Network.unitFlow] using h
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp hsum
  obtain ⟨n, hn, hv, hw⟩ := route_graph_positive K (P.path i).walk v w hi
  exact ⟨i, n, hn, hv, hw⟩

theorem flow_gate (K : Finset V) (P : MixedSystem G W C T a) (v : V) :
    flow K P (.gate v) = ∑ k : Fin a, if v = (P.path (.inr k)).start then 1 else 0 := by
  simp [-Network.Walk.flow_eq_count, flow, route_gate, Network.unitFlow]

theorem flow_sink (K : Finset V) (P : MixedSystem G W C T a) (v : V) :
    flow K P (.sink v) = ∑ i : W ⊕ Fin a, if v = (P.path i).finish then 1 else 0 := by
  simp [-Network.Walk.flow_eq_count, flow, route_sink, Network.unitFlow]

theorem flow_gate_le_vertex (K : Finset V) (P : MixedSystem G W C T a) (v : V) :
    flow K P (.gate v) ≤ flow K P (.vertex v) := by
  rw [flow_gate]
  have hle : (∑ k : Fin a, if v = (P.path (.inr k)).start then 1 else 0) ≤
      ∑ k : Fin a, if v ∈ (P.path (.inr k)).vertices then 1 else 0 := by
    apply Finset.sum_le_sum
    intro k _
    by_cases hv : v = (P.path (.inr k)).start
    · simp [hv, (P.path (.inr k)).start_mem]
    · simp [hv]
  apply hle.trans
  simp only [flow, path_vertex_flow, Network.unitFlow, reduceCtorEq, ↓reduceIte,
    Finset.sum_const_zero, add_zero, Fintype.sum_sum_type]
  omega

theorem flow_sink_le_vertex (K : Finset V) (P : MixedSystem G W C T a) (v : V) :
    flow K P (.sink v) ≤ flow K P (.vertex v) := by
  rw [flow_sink]
  simp only [flow, path_vertex_flow, Network.unitFlow, reduceCtorEq, ↓reduceIte,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_le_sum
  intro i _
  by_cases hv : v = (P.path i).finish
  · simp [hv, (P.path i).finish_mem]
  · simp [hv]

theorem flow_le_one (K : Finset V) (P : MixedSystem G W C T a) (e : Arc V) : flow K P e ≤ 1 := by
  cases e with
  | vertex v => exact flow_vertex_le_one K P v
  | graph v w => exact (flow_graph_le_vertex K P v w).trans (flow_vertex_le_one K P v)
  | gate v => exact (flow_gate_le_vertex K P v).trans (flow_vertex_le_one K P v)
  | sink v => exact (flow_sink_le_vertex K P v).trans (flow_vertex_le_one K P v)

theorem flow_capacity (K : Finset V) (P : MixedSystem G W C T a) :
    (network G W C T K a).InCapacity (flow K P) := by
  intro e
  have hunit := flow_le_one K P e
  cases e with
  | vertex v => exact hunit
  | graph v w =>
      by_cases hp : 0 < flow K P (.graph v w)
      · obtain ⟨i, n, hn, hv, hw⟩ := flow_graph_positive K P v w hp
        have hadj := (P.path i).walk.adj_getVert_succ hn
        have hT := P.nonfinal_not_target i n hn
        have hWC := P.successor_not_start_sets i n hn
        have hall : G.Adj v w ∧ v ∉ T ∧ w ∉ W ∪ C :=
          ⟨by simpa [hv, hw] using hadj, by simpa [hv] using hT, by simpa [hw] using hWC⟩
        simp only [if_pos hall]
        omega
      · have hz : flow K P (.graph v w) = 0 := by omega
        simp [hz]
  | gate v =>
      by_cases hv : v ∈ C
      · simp only [if_pos hv]; omega
      · have hz : flow K P (.gate v) = 0 := by
          rw [flow_gate]
          apply Finset.sum_eq_zero
          intro k _
          have he : v ≠ (P.path (.inr k)).start := fun he => hv (he ▸ P.start_C k)
          simp [he]
        simp [hz, hv]
  | sink v =>
      by_cases hv : v ∈ T
      · simp only [if_pos hv]; omega
      · have hz : flow K P (.sink v) = 0 := by
          rw [flow_sink]
          apply Finset.sum_eq_zero
          intro i _
          have he : v ≠ (P.path i).finish := fun he => hv (he ▸ P.finish_T i)
          simp [he]
        simp [hz, hv]

theorem flow_divergence [Fintype V] (K : Finset V) (P : MixedSystem G W C T a) (x : Node V) :
    (network G W C T K a).divergence (flow K P) x =
      (∑ w : W, if Node.minus w.val = x then (1 : ℤ) else 0) +
      (if Node.gate = x then a else 0) - (if Node.sink = x then (W.card + a : ℕ) else 0) := by
  change (network G W C T K a).divergence
    (fun e => (∑ i : W ⊕ Fin a, (route K (P.path i).walk).flow e) +
      ∑ k : Fin a, Network.unitFlow (.gate (P.path (.inr k)).start) e) x = _
  rw [Network.divergence_add, Network.divergence_finset_sum, Network.divergence_finset_sum]
  simp only [Network.Walk.divergence, Network.divergence_unitFlow, Fintype.sum_sum_type,
    P.start_Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
  by_cases hg : Node.gate = x <;> by_cases hs : Node.sink = x <;> simp [hg, hs] <;> ring

def arcEquiv : Arc V ≃ V ⊕ ((V × V) ⊕ (V ⊕ V)) where
  toFun
    | .vertex v => .inl v
    | .graph u v => .inr (.inl (u, v))
    | .gate v => .inr (.inr (.inl v))
    | .sink v => .inr (.inr (.inr v))
  invFun
    | .inl v => .vertex v
    | .inr (.inl (u, v)) => .graph u v
    | .inr (.inr (.inl v)) => .gate v
    | .inr (.inr (.inr v)) => .sink v
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with v | (⟨u, v⟩ | (v | v)) <;> rfl

theorem sum_arc [Fintype V] (F : Arc V → ℝ) :
    (∑ e, F e) = (∑ v, F (.vertex v)) + (∑ p : V × V, F (.graph p.1 p.2)) +
      (∑ v, F (.gate v)) + ∑ v, F (.sink v) := by
  have h := (arcEquiv (V := V)).symm.sum_comp F
  rw [← h]
  simp only [Fintype.sum_sum_type]
  simp [arcEquiv, add_assoc]

/-- The real flow objective is exactly the natural mixed-system weight. -/
theorem flow_cost [Fintype V] (K : Finset V) (P : MixedSystem G W C T a) :
    (network G W C T K a).totalCost (flow K P) = (P.weight K : ℝ) := by
  rw [Network.totalCost, sum_arc, mixed_weight_eq_sum]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, flow_vertex]
  rw [MixedSystem.vertexSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ P.vertices <;> simp [hv]

assert_no_sorry flow_capacity
assert_no_sorry flow_divergence
assert_no_sorry flow_cost
#print axioms flow_capacity

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
