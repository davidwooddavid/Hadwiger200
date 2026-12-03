import HadwigerConstant.Paths.WeightedEncoding
import HadwigerConstant.Paths.WeightedFreeEnds

/-!
# The literal weighted split-network potentials

The exact minimum mixed-system objective supplies common gate and sink
potentials. Fixed W starts remain separate supplies. The inequalities
below are all forward and used-reverse inequalities of the paper's
weighted vertex-split network.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open MinCost
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T : Finset V} {a : ℕ}

structure Certificate (K : Finset V) (P : MixedSystem G W C T a) where
  minus : V → ℝ
  plus : V → ℝ
  gate : ℝ
  sink : ℝ
  vertex_reverse : ∀ v ∈ P.vertices, minus v + outsideWeight K v ≤ plus v
  vertex_forward : ∀ v ∉ P.vertices, plus v ≤ minus v + outsideWeight K v
  graph_forward : ∀ u v, G.Adj u v → u ∉ T → v ∉ C → minus v ≤ plus u
  graph_reverse : ∀ i n, n < (P.path i).length →
    plus ((P.path i).walk.getVert n) = minus ((P.path i).walk.getVert (n + 1))
  gate_forward : ∀ c ∈ C, minus c ≤ gate
  gate_reverse : ∀ k : Fin a, gate ≤ minus (P.path (.inr k)).start
  sink_forward : ∀ t ∈ T, sink ≤ plus t
  sink_reverse : ∀ i, plus (P.path i).finish ≤ sink

/-- These are proved potentials for the actual minimum, with no extra optimality premise. -/
theorem minimum_has_certificate (K : Finset V) (P : MixedSystem G W C T a)
    (hP : P.IsMinimumWeight K) (ha : 1 ≤ a) : Nonempty (Certificate K P) := by
  let f := FreeSinks.ofOwn (WeightedEncoding.assignment P)
  obtain ⟨pL, pR, hf, ht⟩ := Assignment.minimum_has_bipartite_potentials
    (sourceVertexCost (outsideWeight K)) f
    (FreeSinks.minimum_of_own _ _ (WeightedEncoding.minimum_assignment K P hP))
  let minus : V → ℝ := fun v => pR (.inl v)
  let plus : V → ℝ := fun v => pL (.inl v) + outsideWeight K v
  let k₀ : Fin a := ⟨0, by omega⟩
  let i₀ : W ⊕ Fin a := .inr k₀
  let b₀ : T := ⟨(P.path i₀).finish, P.finish_T i₀⟩
  let gamma := pL (.inr i₀)
  let tau := pR (.inr b₀)
  have hstart (i : W ⊕ Fin a) : minus (P.path i).start = pL (.inr i) := by
    have h := ht (.inr i)
    have he := WeightedEncoding.encoded_source P i
    change f.map (.inr i) = .inl (P.path i).start at he
    rw [he] at h
    simpa [minus, sourceVertexCost] using h
  have hfinish (i : W ⊕ Fin a) :
      pR (.inr (⟨(P.path i).finish, P.finish_T i⟩ : T)) = plus (P.path i).finish := by
    have h := ht (.inl (P.path i).finish)
    have he := SplitResidual.assignment_finish P.toPathSystem ((Fintype.equivFin (W ⊕ Fin a)) i)
    have hpi : P.toPathSystem.path ((Fintype.equivFin (W ⊕ Fin a)) i) = P.path i := by
      simp [MixedSystem.toPathSystem]
    simp only [hpi] at he
    change f.map (.inl (P.path i).finish) = .inr (⟨(P.path i).finish, P.finish_T i⟩ : T) at he
    rw [he] at h
    simpa [plus, sourceVertexCost] using h
  refine ⟨⟨minus, plus, gamma, tau, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v _
    have h := hf (.inl v) (.inl v) (Or.inl rfl)
    simp only [sourceVertexCost, ↓reduceIte, add_zero] at h
    dsimp [minus, plus]
    linarith
  · intro v hv
    have hv' : v ∉ P.toPathSystem.vertices := by
      intro h
      obtain ⟨j, hj⟩ := h
      exact hv ⟨(Fintype.equivFin (W ⊕ Fin a)).symm j, hj⟩
    have he := (PathEncoding.assignment_fixed_iff P.toPathSystem v).mpr hv'
    change f.map (.inl v) = .inl v at he
    have h := ht (.inl v)
    rw [he] at h
    simp only [sourceVertexCost, ↓reduceIte, add_zero] at h
    dsimp [minus, plus]
    linarith
  · intro u v huv hu hv
    have h := hf (.inl u) (.inl v) (Or.inr ⟨huv, hu, hv⟩)
    simpa [minus, plus, sourceVertexCost, huv.ne] using h
  · intro i n hn
    have h := ht (.inl ((P.path i).walk.getVert n))
    have hpi : P.toPathSystem.path ((Fintype.equivFin (W ⊕ Fin a)) i) = P.path i := by
      simp [MixedSystem.toPathSystem]
    have he := PathEncoding.assignment_successor P.toPathSystem
      ((Fintype.equivFin (W ⊕ Fin a)) i) n (by simpa [hpi] using hn)
    rw [hpi] at he
    change f.map (.inl ((P.path i).walk.getVert n)) =
      .inl ((P.path i).walk.getVert (n + 1)) at he
    rw [he] at h
    have hne := ((P.path i).walk.adj_getVert_succ hn).ne
    simpa [minus, plus, sourceVertexCost, hne] using h.symm
  · intro c hc
    have h := hf (.inr i₀) (.inl c) hc
    simpa [minus, gamma, sourceVertexCost] using h
  · intro k
    have h := hf (.inr (.inr k)) (.inl (P.path i₀).start) (P.start_C k₀)
    simp only [sourceVertexCost, add_zero] at h
    dsimp [gamma]
    linarith [hstart (.inr k), hstart i₀]
  · intro t htt
    have h := hf (.inl t) (.inr b₀) htt
    simpa [plus, tau, sourceVertexCost] using h
  · intro i
    have h := hf (.inl (P.path i₀).finish)
      (.inr (⟨(P.path i).finish, P.finish_T i⟩ : T)) (P.finish_T i₀)
    simp only [sourceVertexCost] at h
    dsimp [plus, tau, b₀]
    linarith [hfinish i, hfinish i₀]

assert_no_sorry minimum_has_certificate
#print axioms minimum_has_certificate

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
