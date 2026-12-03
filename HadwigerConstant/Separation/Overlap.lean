import HadwigerConstant.Separation.Deletion

/-!
# Small intersection already gives the required disjoint outputs

The second output is the second actual region minus the first. Only
vertices in their intersection are deleted. Both its connectivity loss
and its colouring loss are bounded by the same integer a. Therefore,
when those outputs do not exist, successive regions overlap in at least
a vertices, as required by relative augmentation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

def HasDisjointRegions (kind : ColouringKind) (G : SimpleGraph V)
    (k₀ k₁ : ℕ) (b₀ b₁ : ℝ) : Prop :=
  ∃ A₀ A₁ : Finset V, Disjoint A₀ A₁ ∧
    VertexConnected (G.induce (A₀ : Set V)) k₀ ∧
    VertexConnected (G.induce (A₁ : Set V)) k₁ ∧
    b₀ ≤ (kind.value (G.induce (A₀ : Set V)) : ℝ) ∧
    b₁ ≤ (kind.value (G.induce (A₁ : Set V)) : ℝ)

theorem small_intersection_outputs (kind : ColouringKind) (A₀ A₁ : Finset V)
    {a k₀ k₁ : ℕ} {b₀ b₁ : ℝ} (ha : a ≤ k₁)
    (h₀ : VertexConnected (G.induce (A₀ : Set V)) k₀)
    (h₁ : VertexConnected (G.induce (A₁ : Set V)) k₁)
    (hχ₀ : b₀ ≤ (kind.value (G.induce (A₀ : Set V)) : ℝ))
    (hχ₁ : b₁ ≤ (kind.value (G.induce (A₁ : Set V)) : ℝ))
    (hcommon : (A₀ ∩ A₁).card < a) :
    HasDisjointRegions kind G k₀ (k₁ - a) b₀ (b₁ - a) := by
  let D := A₀ ∩ A₁
  let C := A₁ \ A₀
  have hDa : D.card ≤ a := by exact (Nat.le_of_lt hcommon)
  let e := inducedCongrIso (G := G) {v | v ∈ (A₁ : Set V) ∧ v ∉ D} (C : Set V)
    (by intro v; change (v ∈ A₁ ∧ v ∉ D) ↔ v ∈ C; simp only [D, C, Finset.mem_inter, Finset.mem_sdiff]; tauto)
  have hConnCut := induced_vertexConnected_delete (G := G) (A₁ : Set V) h₁.change_fintype D (hDa.trans ha)
  have hConnCut' : VertexConnected
      (G.induce {v | v ∈ (A₁ : Set V) ∧ v ∉ D}) (k₁ - D.card) :=
    hConnCut.change_fintype
  have hConnC : VertexConnected (G.induce (C : Set V)) (k₁ - D.card) :=
    hConnCut'.iso e
  have hC : VertexConnected (G.induce (C : Set V)) (k₁ - a) := hConnC.mono _ (by omega)
  have hLoss := induced_delete_loss (G := G) kind (A₁ : Set V) D
  rw [kind.value_iso e] at hLoss
  have hDaR : (D.card : ℝ) ≤ a := by exact_mod_cast hDa
  refine ⟨A₀, C, ?_, h₀, hC, hχ₀, ?_⟩
  · exact Finset.disjoint_left.mpr (fun v hv₀ hvC => (Finset.mem_sdiff.mp hvC).2 hv₀)
  · linarith

theorem intersection_large_of_no_outputs (kind : ColouringKind) (A₀ A₁ : Finset V)
    {a k₀ k₁ : ℕ} {b₀ b₁ : ℝ} (ha : a ≤ k₁)
    (h₀ : VertexConnected (G.induce (A₀ : Set V)) k₀)
    (h₁ : VertexConnected (G.induce (A₁ : Set V)) k₁)
    (hχ₀ : b₀ ≤ (kind.value (G.induce (A₀ : Set V)) : ℝ))
    (hχ₁ : b₁ ≤ (kind.value (G.induce (A₁ : Set V)) : ℝ))
    (hnot : ¬ HasDisjointRegions kind G k₀ (k₁ - a) b₀ (b₁ - a)) :
    a ≤ (A₀ ∩ A₁).card := by
  by_contra hn
  exact hnot (small_intersection_outputs kind A₀ A₁ ha h₀ h₁ hχ₀ hχ₁ (by omega))

assert_no_sorry small_intersection_outputs
assert_no_sorry intersection_large_of_no_outputs
#print axioms intersection_large_of_no_outputs
end HadwigerConstant.Separation
