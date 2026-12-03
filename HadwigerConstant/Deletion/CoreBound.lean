import HadwigerConstant.Deletion.CrossCounts

/-!
# Moving the entire largest core into the small deleted set

The hereditary edge bound and the exact degree sum give the incidence
threshold for the actual largest core. The conditional Norin--Postle
application then proves the paper's enlarged-set bound. Only that named
external density theorem remains an input to this core-size argument.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem largestCore_card_bound (hNP : NorinPostleStatement.{u})
    (G : SimpleGraph V) (t : ℕ) (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t)
    (X Y : Finset V) (hXY : Disjoint X Y) (dY lam : ℝ)
    (hthreshold : 2 * dY + 1 + 1 / 1000 + 1 / 10000 ≤ lam)
    (hdensity : ∀ Q ⊆ Y,
      (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card) :
    ((largestCore G X Y ((lam - 1 / 10000) * t)).card : ℝ) ≤
      incidenceCoefficient t (1 / 1000) * X.card := by
  let Q := largestCore G X Y ((lam - 1 / 10000) * t)
  have hQ : IsCore G X Y ((lam - 1 / 10000) * t) Q := largestCore_isCore G X Y _
  have hXQ : Disjoint X Q := hXY.mono_right hQ.1
  have hinc := core_incidence G X Y Q t dY (lam - 1 / 10000) hXQ hQ
    (Nat.cast_nonneg _) (by linarith) (hdensity Q hQ.1)
  exact incidence_bound hNP G t ht hno (1 / 1000) (by norm_num) X Q hXQ hinc

theorem largestCore_enlarged_bound (hNP : NorinPostleStatement.{u})
    (G : SimpleGraph V) (t : ℕ) (ht : 3 ≤ t) (hno : ¬ HasCliqueMinor G t)
    (X Y : Finset V) (hXY : Disjoint X Y) (dY lam bound : ℝ)
    (hthreshold : 2 * dY + 1 + 1 / 1000 + 1 / 10000 ≤ lam)
    (hdensity : ∀ Q ⊆ Y,
      (edgeCount (G.induce (Q : Set V)) : ℝ) ≤ dY * (t : ℝ) * Q.card)
    (hsize : (1 + incidenceCoefficient t (1 / 1000)) * X.card ≤ bound) :
    ((X ∪ largestCore G X Y ((lam - 1 / 10000) * t)).card : ℝ) ≤ bound := by
  have hQ := largestCore_isCore G X Y ((lam - 1 / 10000) * t)
  have hXQ := hXY.mono_right hQ.1
  rw [Finset.card_union_of_disjoint hXQ, Nat.cast_add]
  have hcard := largestCore_card_bound hNP G t ht hno X Y hXY dY lam hthreshold hdensity
  nlinarith

assert_no_sorry largestCore_card_bound
assert_no_sorry largestCore_enlarged_bound
#print axioms largestCore_enlarged_bound
end HadwigerConstant.Deletion
