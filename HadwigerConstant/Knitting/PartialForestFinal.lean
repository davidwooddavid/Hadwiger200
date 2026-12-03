import HadwigerConstant.Knitting.PartialForestOrder

/-!
# The final LRY application to the remaining graph

The proved forest order lower bound makes the remaining graph small
enough for LRY, while the first degree exchange keeps its degrees high.
The exact doubled degree inequality has the paper's additive reserve ten.
The conclusion uses the explicitly named LRY input and introduces no
additional combinatorial assumption.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical
open DenseForest

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {I : Type v} [Fintype I]
variable {G : SimpleGraph V} {groups : I → Finset V} {m a s : ℕ}

theorem remaining_knitted (hLRY : LRYDegreeInput.{u} m)
    (F : PartialForest G groups) (hF : F.IsMinimum G.minDegree)
    (hadm : AdmissibleFamily groups a s) (hcount : ∑ i, (groups i).card ≤ m)
    (hne : ∀ i, (groups i).Nonempty) (hnot : ¬ Nonempty (TerminalRealisation G groups))
    (hconn : (G.induce (F.remaining : Set V)).Connected)
    (horder : Fintype.card V ≤ 2 * massCoefficient m a s + 1)
    (hdelta : massCoefficient m a s - s + 1 ≤ G.minDegree) :
    Knitted (G.induce (F.remaining : Set V)) m := by
  have hforest := F.order_near_minDegree hF hadm hcount hne hnot hconn horder hdelta
  let d := G.minDegree - m - a
  have hd : 2 * m + a + 2 * s + 11 ≤ d := by
    dsimp [massCoefficient] at hdelta
    dsimp [d]
    omega
  letI : Nonempty (F.remaining : Set V) := hconn.nonempty
  have hmin := F.remaining_minDegree hF hadm hcount
  have hnstrict := (G.induce (F.remaining : Set V)).minDegree_lt_card
  have hn : 2 * m + 3 ≤ Fintype.card (F.remaining : Set V) := by
    change d ≤ (G.induce (F.remaining : Set V)).minDegree at hmin
    omega
  apply hLRY (F.remaining : Set V) (G.induce (F.remaining : Set V)) hn
  intro x
  have hx := F.remaining_degree hF hadm hcount x
  have hcard := F.remaining_order
  have hremaining : Fintype.card (F.remaining : Set V) = F.remaining.card := by simp
  rw [hremaining]
  simp only [Graph.degree_eq_nat_card_neighborSet] at hx ⊢
  dsimp [massCoefficient] at hdelta horder
  omega

assert_no_sorry remaining_knitted
#print axioms remaining_knitted

end HadwigerConstant.Knitting.PartialForest
