import HadwigerConstant.FiniteColouring.ThirteenPieces
import HadwigerConstant.FiniteColouring.LabelAllocation
import HadwigerConstant.FiniteColouring.IndexedLeaves
import HadwigerConstant.FiniteColouring.Capacity
import HadwigerConstant.Graph.KnittingGroupAssembly

/-! # The actual thirteen-piece model contradicts the excluded minor in the final host -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HadwigerConstant.FiniteColouring
open Graph Recursion Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {listCase : Bool} {t : ℕ}

theorem no_large_final_host (hHost : VertexConnected G (4*t))
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hχ : (historyCoefficient+finalCoefficient listCase)*t+10000*(paperReserveThreshold : ℝ)+2000 ≤
      (colourKind listCase).value G) : False := by
  have htLarge : (10 : ℝ)^10 ≤ t := exp_740_gt_arithmetic_threshold.le.trans ht
  have htN : (10 : ℕ)^10 ≤ t := by exact_mod_cast htLarge
  have ht2 : 2 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  obtain ⟨L,hWords,hProps,hLD⟩ := thirteen_piece_list hHost ht1
    (by positivity : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ)+2000) (by linarith [hχ]) ht hno
  obtain ⟨F,hFP,hFD⟩ := index_thirteen_leaves L hWords
    (pieceProperty G listCase t (10000*(paperReserveThreshold : ℝ)+2000)) hProps hLD
  obtain ⟨A,hRound,_hTotal,hCount,hPair,hBounds⟩ := exists_final_labels listCase t htLarge
  have hLeaf (i : Fin 13) : finalWord i ∈ finalWords := by
    fin_cases i <;> norm_num [finalWord,finalWords]
  have hFC (i : Fin 13) : VertexConnected (G.induce (F i : Set V)) (4*t) := by
    have h := (hFP i).1
    simpa only [hLeaf i,if_true] using h
  have hDomain (i : Fin 13) : Domain (A i).card (4*t-(A i).card) t ∧ (A i).card<t :=
    child_domain ht1 (hBounds i).1 (hBounds i).2
  have hW (i : Fin 13) : GroupWoven (G.induce (F i : Set V)) (A i).card (4*t-(A i).card) := by
    apply recursive_weaving_unconditional listCase (A i).card (4*t-(A i).card) t (hDomain i).1
      (F i : Set V) (G.induce (F i : Set V))
    · rw [Nat.sub_add_cancel (show (A i).card ≤ 4*t by have h := (hDomain i).2;omega)]
      exact hFC i
    · exact noCliqueMinor_induce G (F i : Set V) hno
    · exact (leaf_threshold listCase i (hRound i)).trans (by linarith [(hFP i).2])
  have hA (i : Fin 13) : (A i).Nonempty := Finset.card_pos.mp (by have h := (hDomain i).1.1;omega)
  have hCover (x : Fin t) : ∃ i,x ∈ A i := by obtain ⟨i,hx,_⟩ := hPair x x;exact ⟨i,hx⟩
  have hSize (i : Fin 13) : t+(A i).card<(F i).card := by
    have ho : 4*t<(F i).card := by
      simpa only [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq,Set.ncard_coe_finset] using (hFC i).1
    have hc := (hDomain i).2
    omega
  have hChiList : 112*t+176 ≤ listChromaticNumber G := by
    have hv := (colourKind listCase).value_le_list G
    have hvR : ((colourKind listCase).value G : ℝ) ≤ listChromaticNumber G := by exact_mod_cast hv
    have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have hCoef : (199 : ℝ)<historyCoefficient+finalCoefficient listCase := by
      cases listCase <;> norm_num [historyCoefficient,finalCoefficient,ordinaryFinalCoefficient,listFinalCoefficient]
    have hm := mul_le_mul_of_nonneg_right hCoef.le (Nat.cast_nonneg t)
    have hReserve : (0 : ℝ) ≤ 10000*(paperReserveThreshold : ℝ) := by positivity
    exact_mod_cast (show (112 : ℝ)*t+176 ≤ listChromaticNumber G by nlinarith)
  have hOccurrence (x : Fin t) : (GroupGlue.occurrenceIndices A x).card ≤ 4 := by
    have h := hCount x
    convert h.le using 1 <;> congr 1 <;> ext i <;> simp only [GroupGlue.occurrenceIndices,Finset.mem_filter]
  exact hno (unrooted_group_assembly ht2 (by norm_num : 1 ≤ 13) hHost hChiList F
    (fun i j hij => by simpa only [Finset.disjoint_coe] using hFD hij) A hA hCover
    (fun x y _ => hPair x y) hW hSize hOccurrence)

assert_no_sorry no_large_final_host
#print axioms no_large_final_host
end HadwigerConstant.FiniteColouring
