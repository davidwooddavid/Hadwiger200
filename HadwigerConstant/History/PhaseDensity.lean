import HadwigerConstant.History.EdgeUnion

/-!
# Hereditary density from intraphase density and earlier neighbours

This is the history's actual edge-charging argument. Every edge joining
two phases is charged once to its later end. The proof uses an exact
edge partition and induction over the finite phase indices.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Deletion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem hereditary_density_from_phases (Y : Finset V) (phase : V → ℕ) (n : ℕ)
    (hphase : ∀ v ∈ Y, phase v < n) (earlier inside : ℝ)
    (hinside : ∀ i Q, Q ⊆ Y.filter (fun v => phase v = i) →
      (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ inside * Q.card)
    (hearlier : ∀ v ∈ Y,
      ((Y.filter (fun w => phase w < phase v ∧ G.Adj v w)).card : ℝ) ≤ earlier) :
    ∀ Q ⊆ Y, (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ (earlier + inside) * Q.card := by
  have haux : ∀ m (Q : Finset V), Q ⊆ Y → (∀ v ∈ Q, phase v < m) →
      (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ (earlier + inside) * Q.card := by
    intro m
    induction m with
    | zero =>
      intro Q hQ hbound
      have hQ0 : Q = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro v hv
        have := hbound v hv
        omega
      rw [hQ0]
      rw [← insideEdges_card]
      simp [insideEdges]
    | succ m ih =>
      intro Q hQ hbound
      let A := Q.filter (fun v => phase v < m)
      let B := Q.filter (fun v => phase v = m)
      have hAY : A ⊆ Y := (Finset.filter_subset _ _).trans hQ
      have hBY : B ⊆ Y := (Finset.filter_subset _ _).trans hQ
      have hAB : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro v hvA hvB
        have h₁ := (Finset.mem_filter.mp hvA).2
        have h₂ := (Finset.mem_filter.mp hvB).2
        omega
      have hcover : A ∪ B = Q := by
        ext v
        simp only [A, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · exact fun h => h.elim And.left And.left
        · intro hv
          have hph := hbound v hv
          by_cases hvlt : phase v < m
          · exact Or.inl ⟨hv, hvlt⟩
          · exact Or.inr ⟨hv, by omega⟩
      have hA := ih A hAY (fun v hv => (Finset.mem_filter.mp hv).2)
      have hB := hinside m B (fun v hv =>
        Finset.mem_filter.mpr ⟨hBY hv, (Finset.mem_filter.mp hv).2⟩)
      have hcross : (crossEdges G B A : ℝ) ≤ earlier * B.card := by
        rw [crossEdges_eq_sum G B A hAB.symm]
        push_cast
        have hsum := Finset.sum_le_sum (fun v (hv : v ∈ B) => show
            ((A.filter (fun w => G.Adj v w)).card : ℝ) ≤ earlier from by
          apply le_trans ?_ (hearlier v (hBY hv))
          apply Nat.cast_le.mpr
          apply Finset.card_le_card
          intro w hw
          obtain ⟨hwA, hvw⟩ := Finset.mem_filter.mp hw
          have hwQ := (Finset.mem_filter.mp hwA).1
          have hwphase := (Finset.mem_filter.mp hwA).2
          have hvphase := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨hQ hwQ, by simpa only [hvphase] using And.intro hwphase hvw⟩)
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
      have heq : (edgeCount (G.induce (Q : Set V)) : ℝ) =
          edgeCount (G.induce (A : Set V)) + edgeCount (G.induce (B : Set V)) + crossEdges G B A := by
        rw [← hcover, edgeCount_union G A B hAB, crossEdges_comm G A B]
        push_cast
        rfl
      have hcard : (A.card : ℝ) + B.card = Q.card := by
        exact_mod_cast (Finset.card_union_of_disjoint hAB |>.symm.trans (congrArg Finset.card hcover))
      rw [← hcard]
      linarith
  intro Q hQ
  exact haux n Q hQ (fun v hv => hphase v (hQ hv))

assert_no_sorry hereditary_density_from_phases
#print axioms hereditary_density_from_phases
end HadwigerConstant.History
