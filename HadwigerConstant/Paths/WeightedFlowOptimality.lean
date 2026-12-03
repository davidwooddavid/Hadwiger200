import HadwigerConstant.Paths.WeightedFlow

/-!
# Literal-flow optimality from the proved mixed-system minimum

The matching potentials certify every residual arc of the actual routed
flow. Finite-sum weak duality therefore proves minimum cost among all
feasible integral flows with the prescribed fixed supplies, including
competitors that were not encoded as path systems.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T K : Finset V} {a : ℕ}

def Certificate.nodePotential {P : MixedSystem G W C T a} (C₀ : Certificate K P) : Node V → ℝ
  | .minus v => C₀.minus v
  | .plus v => C₀.plus v
  | .gate => C₀.gate
  | .sink => C₀.sink

/-- All arc labels, including inadmissible capacity-zero labels, are handled. -/
noncomputable def Certificate.flowCertificate {P : MixedSystem G W C T a} (C₀ : Certificate K P) :
    (network G W C T K a).ResidualPotential (flow K P) := by
  refine ⟨C₀.nodePotential, ?_, ?_⟩
  · intro e he
    cases e with
    | vertex v =>
        have hv : v ∉ P.vertices := by
          intro hv
          rw [flow_vertex, if_pos hv] at he
          exact Nat.lt_irrefl 1 he
        exact C₀.vertex_forward v hv
    | graph u v =>
        have hvalid : G.Adj u v ∧ u ∉ T ∧ v ∉ W ∪ C := by
          by_contra h
          simp only [if_neg h] at he
          omega
        simpa [Certificate.nodePotential] using C₀.graph_forward u v hvalid.1 hvalid.2.1
          (fun hv => hvalid.2.2 (Finset.mem_union_right W hv))
    | gate v =>
        have hv : v ∈ C := by
          by_contra h
          simp only [if_neg h] at he
          omega
        simpa [Certificate.nodePotential] using C₀.gate_forward v hv
    | sink v =>
        have hv : v ∈ T := by
          by_contra h
          simp only [if_neg h] at he
          omega
        simpa [Certificate.nodePotential] using C₀.sink_forward v hv
  · intro e he
    cases e with
    | vertex v =>
        have hv : v ∈ P.vertices := by
          by_contra hv
          rw [flow_vertex, if_neg hv] at he
          omega
        have h := C₀.vertex_reverse v hv
        change C₀.minus v ≤ C₀.plus v - outsideWeight K v
        linarith
    | graph u v =>
        obtain ⟨i, n, hn, hu, hv⟩ := flow_graph_positive K P u v he
        have h := C₀.graph_reverse i n hn
        change C₀.plus u ≤ C₀.minus v - 0
        simpa [hu, hv] using le_of_eq h
    | gate v =>
        rw [flow_gate] at he
        obtain ⟨k, _, hk⟩ := Finset.sum_pos_iff.mp he
        have hv : v = (P.path (.inr k)).start := by
          by_contra hv
          simp [hv] at hk
        change C₀.gate ≤ C₀.minus v - 0
        simpa [hv] using C₀.gate_reverse k
    | sink v =>
        rw [flow_sink] at he
        obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp he
        have hv : v = (P.path i).finish := by
          by_contra hv
          simp [hv] at hi
        change C₀.plus v ≤ C₀.sink - 0
        simpa [hv] using C₀.sink_reverse i

/-- The same actual minimum is minimum over every feasible literal final flow. -/
theorem minimum_system_flow_minimum (P : MixedSystem G W C T a) (hP : P.IsMinimumWeight K)
    (ha : 1 ≤ a) (f : Arc V → ℕ) (hf : (network G W C T K a).InCapacity f)
    (hb : ∀ x, (network G W C T K a).divergence (flow K P) x =
      (network G W C T K a).divergence f x) :
    (network G W C T K a).totalCost (flow K P) ≤ (network G W C T K a).totalCost f := by
  obtain ⟨C₀⟩ := minimum_has_certificate K P hP ha
  exact C₀.flowCertificate.minimum _ f hf hb

assert_no_sorry minimum_system_flow_minimum
#print axioms minimum_system_flow_minimum

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
