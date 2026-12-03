import HadwigerConstant.Knitting.PartialForestResidual
import HadwigerConstant.Knitting.DenseLRYInput
import HadwigerConstant.Knitting.UniversalRestriction
import HadwigerConstant.Knitting.MassAssembly

/-!
# Connectedness of the remaining graph in the dense-neighbourhood proof

Two remaining components would each be too large, by the exact named
LRY input and the absence of any universal induced piece. Their orders,
plus the terminals already in the forest, exceed the original dense
graph's order bound. All degree/order inequalities come from the actual
partial forest constructed earlier.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical
open DenseForest

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {I : Type v} [Fintype I]
variable {G : SimpleGraph V} {groups : I → Finset V} {m a s : ℕ}

theorem remaining_connected (hLRY : LRYDegreeInput.{u} m)
    (F : PartialForest G groups) (hF : F.IsMinimum G.minDegree)
    (hadm : AdmissibleFamily groups a s) (hcount : ∑ i, (groups i).card ≤ m)
    (hroot : m ≤ F.order) (hs : 1 ≤ s)
    (horder : Fintype.card V ≤ 2 * massCoefficient m a s + 1)
    (hdelta : massCoefficient m a s - s + 1 ≤ G.minDegree)
    (hnone : ∀ K : Set V, ¬ Universal (G.induce K) m a s) :
    (G.induce (F.remaining : Set V)).Connected := by
  let d := G.minDegree - m - a
  have hd : 2 * m + a + 2 * s + 11 ≤ d := by
    dsimp [massCoefficient] at hdelta
    dsimp [d]
    omega
  obtain ⟨v, hv⟩ := F.remaining_nonempty hF.1
  letI : Nonempty (F.remaining : Set V) := ⟨⟨v, hv⟩⟩
  apply hLRY.connected_of_nonknitted_components (d := d) (by omega)
  · exact F.remaining_degree hF hadm hcount
  · have hcard := F.remaining_order
    have hlimit : F.remaining.card + m ≤ 2 * massCoefficient m a s + 1 := by
      calc
        F.remaining.card + m ≤ F.remaining.card + F.order := Nat.add_le_add_left hroot _
        _ = Fintype.card V := hcard
        _ ≤ 2 * massCoefficient m a s + 1 := horder
    have hremaining : Fintype.card (F.remaining : Set V) = F.remaining.card := by simp
    rw [hremaining]
    dsimp [massCoefficient] at hlimit
    omega
  · intro C hC
    have hU := Knitted.universal (a := a) (s := s) hC hs
    have hflat := hU.map_iso (flattenInducedIso (G := G) (F.remaining : Set V) C.supp)
    exact hnone (Subtype.val '' C.supp) hflat.change_fintype

assert_no_sorry remaining_connected
#print axioms remaining_connected

end HadwigerConstant.Knitting.PartialForest
