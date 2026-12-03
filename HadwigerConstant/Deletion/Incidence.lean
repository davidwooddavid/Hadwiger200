import HadwigerConstant.Graph.IncidentEdges
import HadwigerConstant.Graph.MinorTransport
import HadwigerConstant.Arithmetic.HistoryEstimates

/-!
# The incidence consequence of the bipartite minor theorem

This proves paper Lemma `del:incidence` (6.1) from the exact cited
Norin--Postle bipartite density statement. That external statement is an
explicit input proposition here, not an axiom or a proved result. The
bipartite restriction, minor transport and real inequality are checked.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph
open scoped Classical
universe u

/-- The exact cited input `pre:np`, with isolated vertices outside the
two parts allowed. Mathlib's bipartite predicate permits those vertices. -/
def NorinPostleStatement : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ),
    3 ≤ t → ¬ HasCliqueMinor G t → ∀ A B : Finset V,
    G.IsBipartiteWith (A : Set V) (B : Set V) →
    (edgeCount G : ℝ) ≤ 6400 * (t : ℝ) * Real.sqrt (Real.log t) *
      Real.sqrt ((A.card : ℝ) * B.card) + ((t : ℝ) - 2) * (A.card + B.card)

noncomputable def crossEdges {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  edgeCount (G.between (A : Set V) (B : Set V))

noncomputable def incidenceCoefficient (t η : ℝ) : ℝ :=
  6400 ^ 2 * Real.log t / η ^ 2 + 2 / η

theorem incidence_arithmetic {a b t η e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 3 ≤ t) (hη : 0 < η)
    (hlower : (1 + η) * t * b ≤ e)
    (hupper : e ≤ 6400 * t * Real.sqrt (Real.log t) * Real.sqrt (a * b) +
      (t - 2) * (a + b)) : b ≤ incidenceCoefficient t η * a := by
  let q := 6400 * Real.sqrt (Real.log t) * Real.sqrt (a * b)
  have htpos : 0 < t := by linarith
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hquad : q ^ 2 = 6400 ^ 2 * Real.log t * (a * b) := by
    dsimp [q]
    rw [mul_pow, mul_pow, Real.sq_sqrt hlog, Real.sq_sqrt (mul_nonneg ha hb)]
  have hfirst : η * b ≤ q + a := by
    apply le_of_mul_le_mul_left (a := t) _ htpos
    dsimp [q]
    nlinarith
  let z := 6400 ^ 2 * Real.log t * a / η
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hqz : q ^ 2 = (η * b) * z := by
    dsimp [z]
    field_simp [ne_of_gt hη]
    nlinarith only [hquad]
  have hyoung : q ≤ (η * b + z) / 2 := by
    have hsum : 0 ≤ (η * b + z) / 2 := by positivity
    apply (sq_le_sq₀ hq hsum).mp
    nlinarith only [hqz, sq_nonneg (η * b - z)]
  have hb' : η * b ≤ z + 2 * a := by linarith
  apply le_of_mul_le_mul_right (a := η) _ hη
  have hid : incidenceCoefficient t η * a * η = z + 2 * a := by
    dsimp [incidenceCoefficient, z]
    field_simp
  rw [mul_comm b η, hid]
  exact hb'

theorem incidence_bound (hNP : NorinPostleStatement.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : ℕ)
    (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t) (η : ℝ) (hη : 0 < η)
    (A T : Finset V) (hAT : Disjoint A T)
    (hmany : (1 + η) * (t : ℝ) * T.card ≤ crossEdges G A T) :
    (T.card : ℝ) ≤ incidenceCoefficient t η * A.card := by
  let H := G.between (A : Set V) (T : Set V)
  have hle : H ≤ G := G.between_le
  have hnoH : ¬ HasCliqueMinor H t := by
    intro hm
    apply hno
    exact (MinorModel.ofInjectiveHom
      ({ toFun := id, map_rel' := fun h => hle h } : H →g G) Function.injective_id).hasCliqueMinor hm
  have hdisj : Disjoint (A : Set V) (T : Set V) := by simpa using hAT
  have hupper := hNP V H t ht hnoH A T (G.between_isBipartiteWith hdisj)
  exact incidence_arithmetic (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast ht) hη hmany hupper

theorem incidenceCoefficient_star (t : ℝ) :
    incidenceCoefficient t (1 / 1000) = Arithmetic.HistoryEstimates.incidenceFactor (Real.log t) := by
  unfold incidenceCoefficient Arithmetic.HistoryEstimates.incidenceFactor
  norm_num
  ring

assert_no_sorry incidence_arithmetic
assert_no_sorry incidence_bound
assert_no_sorry incidenceCoefficient_star
#print axioms incidence_bound
end HadwigerConstant.Deletion
