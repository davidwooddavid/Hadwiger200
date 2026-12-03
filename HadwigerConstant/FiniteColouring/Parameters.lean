import HadwigerConstant.Recursion.Statement
import HadwigerConstant.Recursion.BinaryConstruction

/-! # The actual thirteen-leaf tree and exact final colouring charges -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace HadwigerConstant.FiniteColouring
open Arithmetic.Assembly Arithmetic.EntryMargins Recursion
open scoped Classical
noncomputable section

def tree : BinaryShape :=
  .fork
    (.fork (.fork (.fork .leaf .leaf) (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf)))
    (.fork (.fork .leaf (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf)))

lemma tree_words : tree.leafWords [] = finalWords := by decide

def internalWord (i : Fin 12) : List Bool :=
  [[],[false],[true],[false,false],[false,true],[true,false],[true,true],
    [false,false,false],[false,false,true],[false,true,true],[true,false,true],[true,true,true]][i.val]!

def childIndex (i : Fin 12) (b : Bool) : Fin 24 := ⟨2*i.val+(if b then 1 else 0),by split_ifs <;> omega⟩

-- The explicit finite search avoids imposing an ordering on proof-recursion nodes.
lemma internal_words_enumerated (w : List Bool) :
    w ∈ tree.internalWords [] ↔ ∃ i, internalWord i=w := by
  constructor
  · intro hw
    have hList : tree.internalWords [] =
      [[],[false],[false,false],[false,false,false],[false,false,true],[false,true],[false,true,true],
       [true],[true,false],[true,false,true],[true,true],[true,true,true]] := by decide
    rw [hList] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw|hw
    all_goals subst w
    all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩ | exact ⟨6,rfl⟩ | exact ⟨7,rfl⟩ | exact ⟨8,rfl⟩ | exact ⟨9,rfl⟩ | exact ⟨10,rfl⟩ | exact ⟨11,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide

lemma child_word_eq (i : Fin 12) (b : Bool) : finalNode (childIndex i b)=internalWord i++[b] := by
  fin_cases i <;> cases b <;> rfl
lemma child_parent_eq (i : Fin 12) (b : Bool) : (finalNode (childIndex i b)).dropLast=internalWord i := by
  fin_cases i <;> cases b <;> rfl
lemma child_last_eq (i : Fin 12) (b : Bool) : (finalNode (childIndex i b)).getLast! = b := by
  rw [child_word_eq]
  simp

def requested (w : List Bool) : ℕ := if w ∈ finalWords then (if w.getLast! then 5 else 4) else 2
noncomputable def charge (listCase : Bool) (w : List Bool) : ℝ :=
  extractionCharge finalWords finalReservation listCase 1 w
noncomputable def threshold (listCase : Bool) (w : List Bool) : ℝ :=
  inputThresholdCoefficient finalWords finalReservation listCase w
noncomputable def cost (listCase : Bool) (w : List Bool) : ℝ :=
  pathCost finalWords finalReservation listCase 1 w

lemma requested_cast (w : List Bool) : (requested w : ℝ)=requestedConnectivity finalWords w := by
  unfold requested requestedConnectivity
  split_ifs <;> norm_num
lemma requested_node_bounds (i : Fin 24) : 2 ≤ requested (finalNode i) ∧ requested (finalNode i) ≤ 5 := by
  fin_cases i <;> norm_num [requested,finalNode,finalNodes,finalWords,List.cons_ne_nil]
lemma internal_not_leaf (i : Fin 12) : internalWord i ∉ finalWords := by fin_cases i <;> decide
lemma child_connectivity (t : ℕ) (i : Fin 12) (b : Bool) :
    (if finalNode (childIndex i b) ∈ finalWords then 4*t else t) ≤
      requested (finalNode (childIndex i b))*t-(if b then t else 0) := by
  fin_cases i <;> cases b <;> simp [childIndex,finalNode,finalNodes,finalWords,requested,List.cons_ne_nil] <;> omega

lemma cost_edge (listCase : Bool) (i : Fin 24) :
    cost listCase (finalNode i)=cost listCase (finalNode i).dropLast+historyCoefficient+
      charge listCase (finalNode i)+(if (finalNode i).getLast! then 1 else 0) := by
  cases listCase <;> fin_cases i <;> norm_num [cost,charge,finalNode,finalNodes,pathCost,
    finalWords,finalReservation,extractionCharge,normalizedLoss,prefixA,prefixD,requestedConnectivity,List.cons_ne_nil] <;> ring

/-- Exactly the manuscript domain for every final recursive invocation. -/
lemma child_domain {t a : ℕ} (ht : 1 ≤ t)
    (hLow : (2781/10000 : ℝ)*t<a) (hHigh : (a : ℝ)<(3739/10000 : ℝ)*t) :
    Recursion.Domain a (4*t-a) t ∧ a<t := by
  have hL : 2781*t<10000*a := by exact_mod_cast (show (2781 : ℝ)*t<10000*a by nlinarith)
  have hU : 10000*a<3739*t := by exact_mod_cast (show (10000 : ℝ)*a<3739*t by nlinarith)
  constructor
  · unfold Recursion.Domain
    omega
  · omega

end
end HadwigerConstant.FiniteColouring
