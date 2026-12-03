import HadwigerConstant.Recursion.Statement
import HadwigerConstant.Graph.AttachmentPartition

/-! # Exact junction order and colouring-entry arithmetic of11.1 -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]

noncomputable def junctionOrder (T : TerminalGroups V I) (A : Finset I) : ℕ :=
  junctionBudget T.terminalCount A.card (Fintype.card I)
    (undesignatedSingletons (fun i => (T.terminals i).card) A).card

lemma junction_order_bounds (T : TerminalGroups V I) (A : Finset I)
    {a m h : ℕ} (hA : A.card=a) (hM : T.terminalCount ≤ m) (hD : Domain a m h) :
    T.terminalCount+a ≤ 2*junctionOrder T A ∧
      junctionOrder T A ≤ 4*h ∧ h ≤ max h (junctionOrder T A) ∧
      max h (junctionOrder T A) ≤ 4*h := by
  have hb := AttachmentPartition.junction_bounds T A
  change T.terminalCount+A.card ≤ 2*junctionOrder T A ∧
    junctionOrder T A ≤ (3*T.terminalCount+3)/4+A.card at hb
  rw [hA] at hb
  rcases hD with ⟨ha,hah,hha,ham,hmh,hm⟩
  omega

/-- Deleting the M terminals still leaves more than30j colours.
Both exact cases j=h and j=k are checked using the paper's inequalities. -/
lemma junction_entry (listCase : Bool) {a m h M k : ℕ} {z z' : ℝ}
    (hD : Domain a m h) (ha : (10 : ℝ)^10 ≤ a)
    (hM : M ≤ m) (hk : k ≤ (3*M+3)/4+a)
    (hχ : historyCoefficient*h+recursiveCoefficient listCase*a ≤ z)
    (hDelete : z-M ≤ z') :
    30*(max h k : ℕ)<z' := by
  rcases hD with ⟨ha1,hah,hha,ham,hmh,hm⟩
  have hMR : (M : ℝ) ≤ m := by exact_mod_cast hM
  have hma : (m : ℝ) ≤ (27/2 : ℝ)*a := by
    have hh : (2 : ℝ)*m ≤ 27*a := by exact_mod_cast hm
    linarith
  have hmhR : (m : ℝ) ≤ 4*h := by exact_mod_cast hmh
  have hhaR : (h : ℝ) ≤ 6*a := by exact_mod_cast hha
  have hkNat : 4*k ≤ 3*M+4*a+3 := by omega
  have hkR : (k : ℝ) ≤ (3/4 : ℝ)*M+a+1 := by
    have hh : (4 : ℝ)*k ≤ 3*M+4*a+3 := by exact_mod_cast hkNat
    linarith
  have hC : (288 : ℝ)<recursiveCoefficient listCase := by
    cases listCase <;> norm_num [recursiveCoefficient,ordinaryRecursiveCoefficient,listRecursiveCoefficient]
  have hx : historyCoefficient=(18628/1000 : ℝ) := by norm_num [historyCoefficient]
  by_cases hkh : k ≤ h
  · rw [max_eq_left hkh]
    have hm4 : (M : ℝ) ≤ 4*h := hMR.trans hmhR
    have hCa := mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg a)
    nlinarith
  · rw [max_eq_right (by omega : h ≤ k)]
    have hcoeff : (30 : ℝ)+(27/2)*(47/2-historyCoefficient/4)=(568761/2000 : ℝ) := by norm_num [historyCoefficient]
    have hPos : (0 : ℝ) ≤ 47/2-historyCoefficient/4 := by norm_num [historyCoefficient]
    have hMterm := mul_le_mul_of_nonneg_left (hMR.trans hma) hPos
    have hCterm := mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg a)
    norm_num only [historyCoefficient] at hχ hMterm hcoeff hPos ⊢
    nlinarith

end HadwigerConstant.Recursion
